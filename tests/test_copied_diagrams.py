"""Regression cases for diagrams copied with missing or mismatched Markdown fences."""

from pathlib import Path
from types import SimpleNamespace
import tempfile
import unittest
from unittest.mock import patch
from xml.etree import ElementTree
from zipfile import ZipFile

import engine_circuit as circuit
import engine_plots_3d as plots
import word_engine


FENCE = chr(96) * 3
FLOWCHART = """flowchart LR
    A([ورودی‌ها x]) --> B[مدار ترکیبی]
    B --> C[حافظه]
    C -->|حالت فعلی Q(t)| B
"""
CIRCUIT = r"""\begin{circuitikz}
\draw (0,0) to[R] (2,0);
\end{circuitikz}"""
TIKZ = r"""\begin{tikzpicture}
\draw[->] (0,0) -- (2,0);
\node at (1,1) {f(x)};
\end{tikzpicture}"""


def _fenced(tag: str, code: str) -> str:
    return f"{FENCE}{tag}\n{code.strip()}\n{FENCE}\n"


class CopiedDiagramTests(unittest.TestCase):
    def test_detects_mislabeled_figures_and_preserves_a_plain_code_example(self):
        source = (_fenced("lua id=seq width=4.2", FLOWCHART) + _fenced("scss", CIRCUIT)
                  + _fenced("rust", TIKZ) + _fenced("text", FLOWCHART)
                  + _fenced("lua", "local x = 1"))
        blocks = [block for block in word_engine.parse_document_blocks(source) if block.kind == "fenced"]
        self.assertEqual([block.tag for block in blocks], ["mermaid", "circuitikz", "tikz", "text", "lua"])
        self.assertEqual((blocks[0].line_start, blocks[0].fig_id, blocks[0].width_in), (1, "seq", 4.2))

    def test_copied_mermaid_ends_before_following_markdown_and_can_preview(self):
        source = "# مدار\n\n" + FLOWCHART + "\n## یادداشت\n\nحالت بعدی \\(Q(t+1)\\)\n"
        blocks = word_engine.parse_document_blocks(source)
        self.assertEqual([(block.kind, block.tag) for block in blocks],
                         [("text", ""), ("fenced", "mermaid"), ("text", "")])
        self.assertEqual(blocks[1].line_start, 3)
        self.assertNotIn("یادداشت", blocks[1].body)
        self.assertEqual(word_engine.validate_document(source)["stats"]["counts"]["mermaid"], 1)
        self.assertIn("vc-render", word_engine.render_preview_html(source)["html"])
        self.assertTrue(word_engine.render_circuit_preview(source, 3)["png"].startswith("iVBOR"))

    def test_nested_parentheses_in_edge_label_do_not_create_nodes(self):
        nodes, edges, _ = plots.parse_flowchart(FLOWCHART)
        self.assertEqual({node.nid for node in nodes}, {"A", "B", "C"})
        self.assertEqual([(edge.u, edge.v, edge.label) for edge in edges if edge.label],
                         [("C", "B", "حالت فعلی Q(t)")])

    def test_compile_ignores_only_the_unpaired_character_after_the_fragment(self):
        def fake_latex(command, *, cwd, **kwargs):
            directory = Path(cwd)
            tex = (directory / "diagram.tex").read_text()
            self.assertIn(r"{f(x)}", tex)
            self.assertIn("\\end{tikzpicture}\n\\end{document}", tex)
            (directory / "diagram.pdf").write_bytes(b"%PDF-1.4")
            return SimpleNamespace(returncode=0)

        with patch.object(circuit.shutil, "which", return_value="/tools/xelatex"), patch.object(
            circuit.subprocess, "run", side_effect=fake_latex
        ):
            self.assertTrue(circuit.compile_tikz_pdf(TIKZ + "\n\n)").startswith(b"%PDF"))

    def test_word_embeds_the_three_pictures_from_mislabeled_input(self):
        source = ("# مدار\n\nحالت بعدی \\(Q(t+1)\\)\n\n"
                  + _fenced("lua", FLOWCHART) + _fenced("scss", CIRCUIT) + _fenced("rust", TIKZ + "\n\n)"))
        with tempfile.TemporaryDirectory() as folder:
            out = Path(folder) / "sequential.docx"
            result = word_engine.build_word_document(source, str(out))
            self.assertTrue(result["success"], result)
            self.assertFalse(result["errors"], result)
            self.assertFalse(result["unsupported_blocks"], result)
            self.assertEqual((result["stats"]["images"], result["stats"]["code_blocks"]), (3, 0))
            with ZipFile(out) as doc:
                self.assertIsNone(doc.testzip())
                xml = doc.read("word/document.xml")
                self.assertGreaterEqual(xml.count(b"svgBlip"), 2)
                root = ElementTree.fromstring(xml)
                self.assertIsNotNone(root.find(".//{http://schemas.openxmlformats.org/wordprocessingml/2006/main}keepNext"))
                self.assertIsNotNone(root.find(
                    ".//{http://schemas.openxmlformats.org/officeDocument/2006/math}oMath"
                ))
                self.assertNotIn(b"flowchart LR", xml)
