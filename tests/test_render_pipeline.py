import base64
import io
import json
import math
import tempfile
import unittest
import zipfile
from pathlib import Path
from unittest.mock import patch
from xml.etree import ElementTree as ET

from PIL import Image

import engine_circuit as circuit
import word_engine
from circuit_logic import simulate_logic
from circuit_ladder import simulate_ladder
from circuit_pid import parse_pid
from circuit_waveforms import Waveform, waveform_svg
from engine_math import MathEngine, M_NS


SVG_NS = {"s": "http://www.w3.org/2000/svg"}
WORD_NS = "http://schemas.openxmlformats.org/wordprocessingml/2006/main"


class RenderingPipelineTests(unittest.TestCase):
    def test_raw_svg_css_cascade_and_css_pixel_density(self):
        source = ('<svg xmlns="http://www.w3.org/2000/svg" width="96px" height="96px">'
                  '<style>rect{fill:blue}.trace{fill:red}</style>'
                  '<rect class="trace" width="96" height="96"/></svg>')
        result = circuit.render_circuit(source, "svg", strict=True, dpi=150)
        with Image.open(io.BytesIO(result.png)) as img:
            self.assertEqual(img.size, (150, 150))
            self.assertEqual(img.convert("RGB").getpixel((135, 135)), (255, 0, 0))
        self.assertIn("fill:red", result.svg)
        self.assertNotIn("<style", result.svg)

    def test_tikz_path_transform_and_arc(self):
        arc = circuit.parse_circuitikz(r"\draw[scale=2,->] (0,0) arc(0:180:1);")
        wire = arc.wires[0]
        self.assertAlmostEqual(wire.pts[-1][0], -300.0)
        self.assertAlmostEqual(min(y for _, y in wire.pts), -150.0)
        self.assertTrue(wire.arrow_end)
        self.assertFalse(arc.notes)

    def test_blockdiag_autoplaces_and_pid_pipe_touches_pump(self):
        boxes = circuit.parse_blockdiag('{"boxes":[{"id":"A"},{"id":"B"}]}').blocks
        self.assertLess(boxes[0].bbox[2], boxes[1].bbox[0])
        pipe = parse_pid("equipment P pump at (0,0)\nequipment B tank at (2,0)\npipe P.out:0.45 -> B.in").wires[0]
        self.assertLessEqual(math.hypot(*pipe.pts[0]), 22)

    def test_phasor_angle_stays_on_canvas(self):
        result = circuit.build_phasor_svg(
            '{"vectors":[{"mag":1,"deg":0}],"angles":[{"from":0,"to":360,"radius":80}]}',
        )
        svg = ET.fromstring(result)
        circle = svg.find("s:circle", SVG_NS)
        r, x, y = [float(circle.get(key)) for key in ("r", "cx", "cy")]
        self.assertGreater(x, r)
        self.assertGreater(y, r)
        self.assertLess(x + r, float(svg.get("width")))
        self.assertLess(y + r, float(svg.get("height")))

    def test_gate_output_bus_can_be_sliced_in_forward_references(self):
        base = "IN DATA[7:4]\nY=BUF(B)\nB=BUF(DATA)\nOUT Y[2]"
        tap = next(part for part in circuit.parse_logic(base).comps if part.cid == "Y[2]")
        self.assertEqual(len(tap.pins), 2)
        sim = simulate_logic(base + "\nAT 0 DATA=0b1010\nRUN 10\nWATCH Y[2]")
        self.assertEqual(sim.signals["Y[2]"][-1][1], "0")
        svg = ET.fromstring(waveform_svg([Waveform("BUS", [0, .1, .2, 20], ["00", "01", "10", "10"])],
                                        "bus", "ns", digital=True))
        transitions = [e for e in svg.findall("s:line", SVG_NS)
                       if e.get("stroke") == "#0072b2" and e.get("x1") == e.get("x2")
                       and e.get("y1") != e.get("y2")]
        self.assertEqual(len(transitions), 2)

    def test_plc_down_counter_and_partial_last_period(self):
        code = ("L1 -- NO(Pulse) -- CTD(C,2) -- N\nSCAN 10\nRUN 35\n"
                "AT 0 Pulse=1\nAT 10 Pulse=0\nAT 20 Pulse=1\nWATCH C")
        result = simulate_ladder(code)
        self.assertEqual(result.scans, (0, 10, 20, 30, 35))
        self.assertEqual(result.signals["C"], (False, False, True, True, True))
        self.assertTrue(circuit.render_circuit(code.split("\nSCAN")[0], "ladder", strict=True).svg)

    @unittest.skipUnless(circuit.CircuitEngine.has_spice_simulator(), "ngspice unavailable")
    def test_ac_differential_and_transient_measurements(self):
        source = "V1 in 0 DC 3 AC 1\nR1 in out 1k\nC1 out 0 1u"
        hold = circuit.CircuitEngine.simulate_spice(
            source + "\n.tran 1u 20u\n.save v(in,out)\n.meas tran mean avg v(out)",
        )
        self.assertAlmostEqual(hold.signals["v(in,out)"][-1], 0)
        self.assertAlmostEqual(hold.measurements["mean"], 3)
        result = circuit.render_circuit(source + "\n.ac lin 3 100 300\n.save v(out)", "spice-sim", strict=True)
        sweep = result.meta["simulation"]
        self.assertEqual(sweep.frequency, (100, 200, 300))
        self.assertAlmostEqual(abs(sweep.signals["v(out)"][1]), 1 / math.hypot(1, 2 * math.pi * 0.001 * 200))
        self.assertIn("Hz", result.svg)

    def test_composite_accepts_plot_alias_as_vector(self):
        code = json.dumps({"items": [{"tag": "plot2d", "code": "x^2"},
                                     {"tag": "graphviz", "code": "digraph G { A -> B; }"}]})
        result = circuit.render_circuit(code, "composite", strict=True, dpi=72)
        self.assertEqual(result.svg.count("<svg"), 3)

    def test_math_color_and_number_survive_word_conversion(self):
        engine = MathEngine()
        math = ET.fromstring(engine.latex_to_omml(r"\textcolor{red}{x}\tag{101}"))
        self.assertIn("(101)", [e.text for e in math.findall(f".//{{{M_NS}}}t")])
        self.assertEqual(math.find(f".//{{{WORD_NS}}}color").get(f"{{{WORD_NS}}}val"), "FF0000")
        preview = word_engine.render_preview_html(r"$$\frac{1}{2}$$")
        self.assertIn("<mfrac>", preview["html"])

    def test_word_counts_inserted_figures_and_loads_markdown_images(self):
        tick = chr(96) * 3
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            path = root / "image.png"
            Image.new("RGB", (10, 10), (40, 100, 90)).save(path)
            data = base64.b64encode(path.read_bytes()).decode()
            source = (f"| شکل |\n|---|\n| [[fig:r]] |\n\n{tick}plot2d id=r defer\nx^2\n{tick}\n\n"
                      f"![local](image.png)\n\n![embedded](data:image/png;base64,{data})")
            output = root / "report.docx"
            result = word_engine.build_word_document(source, str(output))
            self.assertEqual(result["status"], "complete")
            self.assertEqual(result["stats"]["images"], 3)
            with zipfile.ZipFile(output) as package:
                body = package.read("word/document.xml")
                self.assertIn(b'descr="local"', body)
                self.assertIn(b'descr="embedded"', body)
                self.assertTrue(any(name.endswith(".svg") for name in package.namelist()))

    def test_missing_rasterizer_and_partial_document_report(self):
        with patch.object(circuit.CircuitEngine, "has_rasterizer", return_value=False):
            self.assertFalse(word_engine.get_capabilities()["renderers"]["plot2d"]["supported"])
        with tempfile.TemporaryDirectory() as folder:
            result = word_engine.build_word_document("![missing](missing.png)", str(Path(folder) / "report.docx"))
            self.assertTrue(result["success"])
            self.assertEqual(result["status"], "partial")
