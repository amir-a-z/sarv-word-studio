"""Regression cases for circuit topology, render formats and the DOCX entry point."""
import importlib.util
import json
import re
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
from xml.etree import ElementTree as ET
from zipfile import ZipFile

import engine_circuit as circuit
import word_engine


class GeometryTests(unittest.TestCase):
    def test_t_junction_and_bend_are_electrically_connected(self):
        diagram = circuit.Schematic()
        diagram.add_wire([(0, 0), (100, 0)])
        diagram.add_wire([(30, -30), (30, 0), (40, 20)])
        self.assertEqual(len(set(circuit.wire_nets(diagram))), 1)
        self.assertEqual(circuit.compute_junctions(diagram), [(30, 0)])
        self.assertFalse(diagram.dots)
        self.assertEqual(circuit.schematic_to_svg(diagram), circuit.schematic_to_svg(diagram))

    def test_crossing_requires_an_explicit_dot_to_join(self):
        diagram = circuit.Schematic()
        diagram.add_wire([(0, 0), (100, 0)])
        diagram.add_wire([(50, -30), (50, 30)])
        nets = circuit.wire_nets(diagram)
        self.assertNotEqual(*nets)
        self.assertEqual(len(circuit.find_hops(diagram, nets)), 1)
        diagram.dots.append((50, 0))
        nets = circuit.wire_nets(diagram)
        self.assertEqual(*nets)
        self.assertEqual(circuit.find_hops(diagram, nets), [])

    def test_named_nets_and_non_electrical_paths_do_not_merge(self):
        diagram = circuit.Schematic()
        diagram.add_wire([(0, 0), (100, 0)], net=1)
        diagram.add_wire([(50, 0), (50, 30)], net=2)
        diagram.add_wire([(0, 0), (0, 30)], no_junction=True)
        self.assertEqual(len(set(circuit.wire_nets(diagram))), 3)
        self.assertFalse(circuit.compute_junctions(diagram))

    def test_no_junction_beyond_the_end_of_a_long_segment(self):
        diagram = circuit.Schematic()
        diagram.add_wire([(0, 0), (1000, 0)])
        diagram.add_wire([(1010, 0), (1010, 20)])
        self.assertNotEqual(*circuit.wire_nets(diagram))
        self.assertFalse(circuit.compute_junctions(diagram))


class TikzTests(unittest.TestCase):
    def test_short_is_a_wire_and_retains_the_arrow_and_label(self):
        diagram = circuit.parse_circuitikz(r"\draw[->] (0,0) to[short,l={$I$}] (2,0);")
        self.assertTrue(diagram.wires[0].arrow_end)
        self.assertEqual(diagram.labels[0].text, "I")

    def test_relative_path_uses_last_point_and_separate_relative_reference(self):
        diagram = circuit.parse_circuitikz(r"\draw (0,0) -- +(1,0) -- +(1,1) -- ++(2,1) -- ++(1,0);")
        points = [wire.pts[-1] for wire in diagram.wires]
        self.assertEqual(points, [(75, 0), (75, -75), (150, -75), (225, -75)])
        self.assertEqual([w.pts[0] for w in diagram.wires[1:]], points[:-1])

    def test_local_wire_style_is_applied(self):
        diagram = circuit.parse_circuitikz(r"\draw (0,0) to[short,->,red] (2,0);")
        wire = diagram.wires[0]
        self.assertTrue(wire.arrow_end)
        self.assertEqual(wire.color, circuit._STROKE_COLORS["red"])

    def test_bad_coordinate_cannot_create_a_bridge(self):
        diagram = circuit.parse_circuitikz(r"\draw (0,0) -- (1,0) -- (missing) -- (3,0) -- (4,0);")
        self.assertEqual([w.pts for w in diagram.wires], [[(0, 0), (75, 0)], [(225, 0), (300, 0)]])
        self.assertIn("missing", diagram.notes[0])

    def test_named_components_and_forward_coordinates(self):
        diagram = circuit.parse_circuitikz(
            r"\coordinate (a) at (b); \coordinate (b) at (0,0);"
            r"\draw (a) to[R,name=R1,l={$R_1$},a=1k] (2,0); \draw (R1.b) -- (3,1);"
        )
        self.assertEqual(diagram.comps[0].value, "1k")
        self.assertEqual(diagram.wires[0].pts[0], diagram.comps[0].pins["b"])

    def test_balanced_options_allow_punctuation_in_labels(self):
        diagram = circuit.parse_circuitikz(
            r"\node at (0,0) {باز ( ; متن}; \draw (0,0) to[R,l={x (t), y [ ]}] (2,0);"
        )
        self.assertEqual(len(diagram.comps), 1)
        self.assertIn("باز ( ; متن", [label.text for label in diagram.labels])

    def test_unsupported_part_is_not_replaced_by_a_short(self):
        with self.assertRaisesRegex(circuit.CircuitError, "mystery"):
            circuit.parse_circuitikz(r"\draw (0,0) to[mystery] (3,0);")

    def test_circle_bounds_and_invisible_path(self):
        diagram = circuit.parse_circuitikz(
            r"\path (0,0) -- (1,1); \draw (-4,0) circle[radius=2cm];"
        )
        self.assertEqual(diagram.wires, [])
        self.assertEqual(diagram.extra_bounds, [(-450, -150, -150, 150)])
        self.assertIn('r="150.00"', circuit.schematic_to_svg(diagram))


class LogicTests(unittest.TestCase):
    def test_named_and_positional_bindings_use_distinct_inputs(self):
        diagram = circuit.parse_logic("IN A, B\nU = DFF(clk=A, B)\nOUT U.q")
        component = diagram.comps[0]
        ends = {wire.pts[-1] for wire in diagram.wires}
        self.assertTrue({component.pins["CLK"], component.pins["D"]} <= ends)
        self.assertTrue(any(wire.arrow_end and wire.pts[0] == component.pins["Q"]
                            for wire in diagram.wires))

    def test_tristate_enable_is_connected(self):
        diagram = circuit.parse_logic("IN A, E\nT = TRI(A, E)\nOUT T")
        self.assertTrue(any(w.pts[-1] == diagram.comps[0].pins["EN"] for w in diagram.wires))

    def test_invalid_or_duplicate_pin_connection_is_reported(self):
        cases = (
            "IN A\nZ = NOT(A)\nOUT Typo",
            "IN A\nZ = NOT(A)\nOUT Z.missing",
            "IN A, B\nZ = DFF(D=A, d=B)",
            "IN A, B\nZ = DFF(WRONG=A, B)",
            "IN A, B\nZ = NOT(A, B)",
            "IN A\nZ, Q = NOT(A)",
            "IN A\nZ = NOT(A)\nZ = BUF(A)",
        )
        for code in cases:
            with self.subTest(code=code), self.assertRaises(circuit.CircuitError):
                circuit.parse_logic(code)

    def test_feedback_and_bus_remain_drawable(self):
        diagram = circuit.parse_logic("IN S/8, R\nQ = NAND(S, QN)\nQN = NAND(R, Q)\nOUT Q")
        self.assertEqual(len(diagram.comps), 2)
        self.assertTrue(any(wire.arrow_mid for wire in diagram.wires))
        self.assertTrue(any(wire.bus_width == "8" for wire in diagram.wires))

    def test_reverse_declared_dependencies_are_ranked_correctly(self):
        diagram = circuit.parse_logic("OUT Z\nZ = NOT(Y)\nY = BUF(A)\nIN A")
        locations = {comp.cid: comp.pins["out"][0] for comp in diagram.comps}
        self.assertLess(locations["Y"], locations["Z"])


class SpiceTests(unittest.TestCase):
    def test_case_insensitive_nets_and_single_ground(self):
        diagram = circuit.parse_spice("R1 Sig 0 1k\nR2 sig GND 1k")
        self.assertEqual(len(diagram.grounds), 1)
        self.assertEqual(len(set(circuit.wire_nets(diagram))), 2)

    def test_mosfet_uses_late_model_and_draws_body_pin(self):
        diagram = circuit.parse_spice(
            "M1 D G S 0 PMODEL W=1u\n.model PMODEL PMOS\nV1 S 0 4\n"
            "D1 D 0 1N4733"
        )
        parts = {comp.cid: comp for comp in diagram.comps}
        mos = parts["M1"]
        self.assertEqual(mos.kind, "PMOS")
        self.assertEqual(set(mos.pins), {"D", "G", "S", "B"})
        self.assertTrue(any(w.pts[0] == mos.pins["B"] or w.pts[-1] == mos.pins["B"]
                            for w in diagram.wires))
        self.assertEqual(parts["D1"].kind, "ZENER")

    def test_subcircuits_are_expanded_only_when_instantiated(self):
        diagram = circuit.parse_spice(
            ".subckt amp a b\nRsub a b 10k\n.ends\nRmain 1 0 1k\nX1 1 0 amp"
        )
        self.assertEqual([p.cid for p in diagram.comps], ["Rmain", "X1.Rsub"])
        self.assertEqual(diagram.notes, [])

    def test_incomplete_parts_and_invalid_couplings_are_reported(self):
        for code in ("R1 a 0", "R1 a 0 1k\nr1 a 0 2k", "L1 a 0 1m\nK1 L1 missing 0.9",
                     "L1 a 0 1m\nR1 a 0 1k\nK1 L1 R1 0.9", "+ SIN(0 1 1k)"):
            with self.subTest(code=code), self.assertRaises(circuit.CircuitError):
                circuit.parse_spice(code)

    def test_coupling_with_more_than_two_coils_draws_each_coefficient(self):
        diagram = circuit.parse_spice(
            "L1 a 0 1m\nL2 b 0 2m\nL3 c 0 3m\nK1 L1 L2 0.9\nK2 L2 L3 0.9"
        )
        self.assertEqual(len(diagram.comps), 3)
        self.assertEqual([l.text for l in diagram.labels if l.text.startswith("k =")], ["k = 0.9", "k = 0.9"])
        self.assertEqual(diagram.notes, [])


class DiagramTests(unittest.TestCase):
    def test_tolerant_json_preserves_quoted_slashes_and_commas(self):
        code = '{"title":"کنترل // دستی","boxes":[{"id":"a","text":"کمیت,}",},], // comment\n}'
        diagram = circuit.parse_blockdiag(code)
        self.assertEqual(diagram.title, "کنترل // دستی")
        self.assertEqual(diagram.blocks[0].text, "کمیت,}")

    def test_blockdiag_routes_around_an_obstacle_and_keeps_destination_offset(self):
        diagram = circuit.parse_blockdiag(
            "connect a.east -> c.west:0.25 : خط\n"
            "box a at (0,0) : A\nbox b at (1,0) : B\nbox c at (2,0) : C"
        )
        wire = diagram.wires[0]
        self.assertEqual(wire.pts[-1], diagram.blocks[-1].anchor("west", 0.25))
        self.assertFalse(circuit._crosses_block(wire.pts, diagram.blocks))
        self.assertEqual(diagram.labels[0].text, "خط")

    def test_blockdiag_rejects_bad_ports_and_schema(self):
        for code in ('{"boxes":"bad"}', "box a at (bad,2) : A\nbox b : B",
                     "box a : A\nbox a : B", "box a : A\nbox b : B\na -> b.invalid"):
            with self.subTest(code=code), self.assertRaises(circuit.CircuitError):
                circuit.parse_blockdiag(code)

    def test_ladder_branches_preserve_labels_and_neutral_rail(self):
        diagram = circuit.parse_ladder("L1 -- [NO(A+B) + NC(B -- 2) // NO(C)] -- COIL(Q) -- N")
        self.assertEqual([part.label for part in diagram.comps], ["A+B", "B -- 2", "C", "Q"])
        self.assertIn("N", [label.text for label in diagram.labels])

    def test_ladder_does_not_substitute_a_symbol_or_branch(self):
        for code in ("L1 -- TYPO(X) -- L2", "L1 -- NO(A) -- N\nBRANCH(B): NO(C)"):
            with self.subTest(code=code), self.assertRaises(circuit.CircuitError):
                circuit.parse_ladder(code)

    def test_large_phasor_endpoints_fit_the_canvas(self):
        svg = ET.fromstring(circuit.build_phasor_svg("V = 2e3 @ 0"))
        line = next(el for el in svg if el.attrib.get("stroke") == "#0072b2")
        self.assertTrue(0 < float(line.attrib["x1"]) < float(line.attrib["x2"]) < float(svg.attrib["width"]))
        self.assertEqual(circuit.classify_circuit("V = 2e3 @ 0"), "phasor")

    def test_json_panels_are_detected_and_bad_vectors_are_reported(self):
        valid = '{"panels":[{"vectors":[{"mag":500,"deg":0}]}]}'
        self.assertEqual(circuit.classify_circuit(valid), "phasor")
        self.assertIn("<polygon", circuit.build_phasor_svg(valid))
        for code in ('{"vectors":[{"mag":"NaN"}]}', '{"vectors":[{"from":[1]}]}', '{"vectors":42}'):
            with self.subTest(code=code), self.assertRaises(circuit.CircuitError):
                circuit.build_phasor_svg(code)

    def test_wiring_does_not_drop_unknown_terminals(self):
        declarations = "block A left: 1\nblock B right: 2\n"
        self.assertIn("<path", circuit.build_wiring_svg(declarations + "wire A.1 -> B.2"))
        with self.assertRaisesRegex(circuit.CircuitError, r"A\.3"):
            circuit.build_wiring_svg(declarations + "wire A.3 -> B.2")

    def test_opposite_wiring_terminals_do_not_share_same_y_tracks(self):
        svg = ET.fromstring(circuit.build_wiring_svg(
            "block A left: 1, 2\nblock B right: 1, 2\n"
            "wire A.1 -> B.2\nwire A.2 -> B.1"
        ))
        paths = [el.attrib["d"] for el in svg if el.tag.endswith("}path")]
        horizontal_channels = []
        for path in paths:
            values = [float(v) for v in re.findall(r"-?\d+(?:\.\d+)?", path)]
            horizontal_channels.extend([values[7], values[9]])
        self.assertEqual(len(horizontal_channels), 4)
        self.assertEqual(len(set(horizontal_channels)), 4)

    def test_generated_svg_preserves_logical_persian_text(self):
        diagram = circuit.parse_ladder("title: مدار راه‌انداز\nL1 -- NC(توقف) -- N")
        with patch.object(circuit, "shape_text", return_value="VISUAL"):
            svg = circuit.schematic_to_svg(diagram)
        self.assertIn("مدار راه‌انداز", svg)
        self.assertIn("توقف", svg)
        self.assertNotIn("VISUAL", svg)

    def test_svg_preserves_local_paint_and_discards_active_elements(self):
        raw = (
            '<svg xmlns="http://www.w3.org/2000/svg" width="72" height="72">'
            '<defs><linearGradient id="color"><stop offset="0" stop-color="red"/></linearGradient></defs>'
            '<script>ignored</script><rect style="fill:url(#color);stroke:blue" onload="unused"/>'
            '<image href="https://example.invalid/example.png"/></svg>'
        )
        clean = circuit.sanitize_svg(raw)
        self.assertIn("fill:url(#color)", clean)
        self.assertNotIn("script", clean)
        self.assertNotIn("onload", clean)
        self.assertNotIn("example.invalid", clean)
        ET.fromstring(clean)

    def test_svg_rejects_invalid_document_and_oversized_canvas(self):
        with self.assertRaises(circuit.CircuitError):
            circuit.sanitize_svg("<g><svg/></g>")
        with self.assertRaises(circuit.RasterizationError):
            circuit.render_raw_svg('<svg width="100000" height="100000"/>')

    def test_original_error_survives_without_a_rasterizer(self):
        with (patch.object(circuit, "pymupdf", None), patch.object(circuit, "resvg_py", None),
              patch.object(circuit, "cairosvg", None), patch.object(circuit.shutil, "which", return_value=None)):
            result = circuit.render_circuit("", "unknown-format")
            self.assertFalse(result.ok)
            self.assertEqual(result.png, b"")
            self.assertIn("unknown-format", result.warnings[0])
            self.assertFalse(word_engine.get_capabilities()["renderers"]["circuit"]["supported"])


@unittest.skipUnless(circuit.CircuitEngine.has_rasterizer(), "Circuit PNG backend is unavailable")
class RenderTests(unittest.TestCase):
    def test_builtin_formats_produce_pngs(self):
        formats = {
            "circuitikz": r"\draw (0,0) to[R] (2,0);",
            "blockdiag": "box A : نخست\nbox B : دوم\nA -> B",
            "spice": "V1 in 0 10\nR1 in 0 1k",
            "logic": "IN A\nZ = NOT(A)\nOUT Z",
            "ladder": "L1 -- NO(Start) -- COIL(M1) -- N",
            "phasor": "V = 1 @ 30",
            "wiring": "block A left: 1\nblock B right: 2\nwire A.1 -> B.2",
            "svg": '<svg width="40" height="32"><circle cx="20" cy="16" r="8" fill="blue"/></svg>',
        }
        for kind, code in formats.items():
            with self.subTest(kind=kind):
                result = circuit.render_circuit(code, kind, strict=True)
                self.assertEqual(result.kind, kind)
                self.assertGreater(min(circuit._png_size(result.png)), 0)

    def test_svg_dimensions_follow_dpi_with_physical_units(self):
        code = '<svg width="2.54cm" height="1in" viewBox="0 0 20 20"><rect width="20" height="20"/></svg>'
        self.assertEqual(circuit._png_size(circuit.render_raw_svg(code, dpi=144)), (144, 144))

    def test_tex_fallback_uses_native_parser_and_reports_missing_compiler(self):
        with patch.object(circuit.shutil, "which", return_value=None):
            # In this environment the Python rasterizer is available even without CLI tools.
            if not any((circuit.pymupdf, circuit.resvg_py, circuit.cairosvg)):
                self.skipTest("Python SVG rasterizer is unavailable")
            result = circuit.render_circuit(r"\draw (0,0) circle (1);", "tikz-latex", strict=True)
            self.assertTrue(result.warnings)
            self.assertTrue(result.png)

    @unittest.skipUnless(circuit.CircuitEngine.has_composite_backend(), "Composite needs Pillow")
    def test_one_item_grid_and_panel_warning(self):
        source = json.dumps({
            "layout": "grid",
            "items": [{
                "tag": "spice",
                "code": "V1 a 0 1\n.include models.lib\nR1 a 0 1k",
                "caption": r"مقدار آزمایش \\ حالت دوم",
            }],
        }, ensure_ascii=False)
        result = circuit.render_circuit(source, "composite", strict=True)
        self.assertTrue(result.png)
        self.assertIn("پنل 1", result.warnings[0])
        self.assertIn(".include", result.warnings[0])

    def test_schemdraw_requires_opt_in_even_if_installed(self):
        with patch.dict("os.environ", {"SARV_ALLOW_UNSAFE_PYTHON": "0"}):
            with self.assertRaises(circuit.SecurityError):
                circuit.run_schemdraw('d = schemdraw.Drawing(show=False)')

    @unittest.skipUnless(importlib.util.find_spec("schemdraw"), "Optional SchemDraw is unavailable")
    def test_schemdraw_worker_renders_a_real_component(self):
        image = circuit.run_schemdraw(
            'd = schemdraw.Drawing(show=False)\nd.add(elm.Resistor().label("1k"))',
            allow_unsafe_python=True,
        )
        self.assertGreater(min(circuit._png_size(image)), 0)

    def test_word_emits_blockdiag_png_and_reports_partial_circuit(self):
        fence = chr(96) * 3
        text = (
            f"{fence}blockdiag\nbox a : ورودی\nbox b : خروجی\na -> b\n{fence}\n"
            f"{fence}circuitikz\n"
            r"\draw (0,0) to[R] (2,0) to[unknownpart] (3,0);"
            f"\n{fence}"
        )
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / "circuits.docx"
            result = word_engine.build_word_document(text, str(output))
            self.assertTrue(result["success"], result)
            self.assertEqual(result["errors"], [])
            self.assertEqual(result["stats"]["images"], 2)
            self.assertTrue(any("unknownpart" in warning["error"] for warning in result["warnings"]))
            with ZipFile(output) as package:
                self.assertIsNone(package.testzip())
                media = [name for name in package.namelist() if name.startswith("word/media/")]
                document_xml = package.read("word/document.xml")
            self.assertEqual(sum(name.endswith(".png") for name in media), 2)
            self.assertEqual(sum(name.endswith(".svg") for name in media), 2)
            self.assertEqual(document_xml.count(b"svgBlip"), 2)


if __name__ == "__main__":
    unittest.main()
