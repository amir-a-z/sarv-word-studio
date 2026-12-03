"""Vector Word relationships, Persian outlines and full TeX output."""

import importlib.util
import json
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
from xml.etree import ElementTree as ET
from zipfile import ZipFile

import engine_circuit as circuit
import word_engine


class OutputTests(unittest.TestCase):
    def test_composite_renders_and_keeps_distinct_svg_ids_without_pymupdf(self):
        svg = ('<svg width="48" height="48"><defs><linearGradient id="paint">'
               '<stop stop-color="red" offset="0"/></linearGradient></defs>'
               '<rect width="48" height="48" fill="url(#paint)"/></svg>')
        source = json.dumps({"items": [{"tag": "svg", "code": svg, "caption": "آزمایش RC"}, {"tag": "svg", "code": svg}]})
        with patch.object(circuit, "pymupdf", None):
            if not circuit.CircuitEngine.has_rasterizer():
                self.skipTest("Independent SVG rasterizer unavailable")
            result = circuit.render_circuit(source, "composite", strict=True)
        self.assertIn("url(#panel0_paint)", result.svg)
        self.assertIn("url(#panel1_paint)", result.svg)
        self.assertTrue(circuit._png_size(result.png))

    @unittest.skipUnless(all(importlib.util.find_spec(m) for m in ("fontTools", "uharfbuzz", "bidi")),
                         "HarfBuzz outline dependencies unavailable")
    def test_persian_labels_are_outlined_and_preserve_bidi_controls(self):
        from circuit_text import _visual_runs

        text = "زمان R1 (50 Hz) میلی‌ثانیه"
        runs = list(_visual_runs(text, [0] * len(text), True))
        self.assertIn(("R1 (50 Hz)", 0, "ltr"), runs)
        self.assertTrue(any("میلی‌ثانیه" in t for t, _, _ in runs))
        result = circuit.render_circuit("title: " + text + "\nL1 -- NO(توقف) -- COIL(Q) -- N", "ladder", strict=True)
        vector = ET.fromstring(result.svg)
        self.assertNotIn("توقف", "".join(vector.itertext()))
        self.assertTrue(any(child.tag.endswith("}path") for child in vector.iter()))

    def test_docx_figure_reference_contains_svg_relationship_and_png_fallback(self):
        source = ("| مدار |\n|---|\n| [[fig:logic]] |\n\n"
                  "```logic id=logic defer\nIN A\nY = NOT(A)\nOUT Y\n```")
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "sample.docx"
            result = word_engine.build_word_document(source, str(path))
            self.assertTrue(result["success"])
            self.assertFalse(result["errors"])
            with ZipFile(path) as archive:
                files = archive.namelist()
                svg = next(n for n in files if n.endswith(".svg"))
                png = next(n for n in files if n.endswith(".png"))
                rel = ET.fromstring(archive.read("word/_rels/document.xml.rels"))
                svg_rel = next(r.get("Id") for r in rel if r.get("Target") == svg.removeprefix("word/"))
                png_rel = next(r.get("Id") for r in rel if r.get("Target") == png.removeprefix("word/"))
                xml = ET.fromstring(archive.read("word/document.xml"))
                ns = {"asvg": word_engine._WORD_SVG_NS, "a": "http://schemas.openxmlformats.org/drawingml/2006/main"}
                embed = "{http://schemas.openxmlformats.org/officeDocument/2006/relationships}embed"
                self.assertEqual(xml.find(".//asvg:svgBlip", ns).get(embed), svg_rel)
                self.assertEqual(xml.find(".//a:blip", ns).get(embed), png_rel)
                self.assertIn(b"image/svg+xml", archive.read("[Content_Types].xml"))

    def test_selected_circuit_preview_uses_same_document_parser(self):
        source = "# مثال\n\n```pid\nequipment P1 pump\n```"
        preview = word_engine.render_circuit_preview(source, 3)
        self.assertTrue(preview["success"])
        self.assertTrue(preview["png"].startswith("iVBOR"))
        with self.assertRaises(ValueError):
            word_engine.render_circuit_preview(source, 1)

    @unittest.skipUnless(shutil.which("xelatex") and shutil.which("kpsewhich"), "XeLaTeX unavailable")
    def test_advanced_persian_tikz_compiles_without_internal_fallback(self):
        packages = ("xepersian.sty", "circuitikz.sty", "standalone.cls", "pgfplots.sty")
        if any(subprocess.run(["kpsewhich", name], capture_output=True).returncode for name in packages):
            self.skipTest("TeX packages unavailable")
        code = (r"\begin{tikzpicture}\foreach \i in {0,1,2} {\fill (\i,0) circle (0.08);}"
                r"\node at (1,1) {\RL{میلی‌ثانیه \lr{RC}}};\end{tikzpicture}")
        pdf = circuit.CircuitEngine.compile_tikz_pdf(code)
        self.assertTrue(pdf.startswith(b"%PDF-"))
        result = circuit.render_circuit(code, "circuitikz", strict=True)
        self.assertFalse(result.warnings)
        self.assertTrue(result.svg)
