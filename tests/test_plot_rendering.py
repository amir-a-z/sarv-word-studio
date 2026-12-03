import math
import re
import unittest
from xml.etree import ElementTree as ET

import engine_plots_3d as plots


SVG_NS = {"s": "http://www.w3.org/2000/svg"}


class PlotRenderingTest(unittest.TestCase):
    def test_pgf_angle_modes_and_native_radians(self):
        axes = r"\begin{axis}[%s]\addplot {sin(x)};\end{axis}"
        _, degrees = plots.parse_pgfplots(axes % "domain=0:360")
        _, radians = plots.parse_pgfplots(axes % "trig format plots=rad")
        _, native = plots.parse_pgfplots("sin(x)")
        self.assertAlmostEqual(degrees[0].expr.evaluate({"x": 180}), 0.0)
        for series in (radians, native):
            self.assertAlmostEqual(series[0].expr.evaluate({"x": math.pi / 2}), 1.0)

    def test_pgf_table_columns_and_logarithmic_positions(self):
        code = (r"\begin{axis}[xmode=log, xmin=1, xmax=100]"
                r"\addplot table[x=seconds,y=volts,col sep=comma] {"
                "\nindex,seconds,volts\n0,1,7\n1,10,9\n2,100,11\n"
                r"};\end{axis}")
        _, series = plots.parse_pgfplots(code)
        self.assertEqual(series[0].points, [(1., 7.), (10., 9.), (100., 11.)])
        xml = ET.fromstring(plots.build_plot2d_svg(code).finish())
        ticks = {el.text: float(el.attrib["x"]) for el in xml.findall("s:text", SVG_NS)
                 if el.get("text-anchor") == "middle" and el.text in {"1", "10", "100"}}
        self.assertAlmostEqual(ticks["10"] - ticks["1"], ticks["100"] - ticks["10"])

    def test_invalid_series_reports_its_index(self):
        code = (r"\addplot {unknown(x)};\addlegendentry{Bad}"
                r"\addplot {x^2};\addlegendentry{Good}")
        with self.assertRaisesRegex(plots.RenderError, "سری 1"):
            plots.build_plot2d_svg(code)

    def test_polar_uses_both_bounds_and_multi_clips_each_panel(self):
        a = plots.build_polar_svg("domain=1:2\nr=theta").finish()
        b = plots.build_polar_svg("domain=0:2\nr=theta").finish()
        self.assertNotEqual(a, b)
        svg = ET.fromstring(plots.build_multi_panel_svg(
            '{"domain":[0,10],"panels":[{"points":[[-5,0],[15,5]]},{"expr":"x^2"}]}', height=200,
        ).finish())
        self.assertEqual(len(svg.findall("s:defs/s:clipPath", SVG_NS)), 2)
        self.assertEqual(len(svg.findall("s:g/s:path", SVG_NS)), 2)

    def test_oblique_fits_polygons_and_rejects_collinear_axes(self):
        svg = ET.fromstring(plots.build_oblique_svg('{"polygons":[[[10,10],[11,10],[11,11]]]}').finish())
        poly = svg.findall("s:polygon", SVG_NS)[-1]
        for pair in poly.get("points").split():
            x, y = map(float, pair.split(","))
            self.assertTrue(0 < x < 680 and 0 < y < 600)
        with self.assertRaises(plots.RenderError):
            plots.build_oblique_svg('{"angle_deg":0}')

    def test_each_three_dimensional_series_draws_on_shared_axes(self):
        surf = r"\addplot3[surf, domain=-1:1, samples=8] {x+y};"
        line = r"\addplot3 coordinates {(0,0,9) (1,1,11)};"
        first = plots.build_3d_svg(surf).finish()
        mixed = plots.build_3d_svg(surf + "\n" + line).finish()
        self.assertEqual(len(re.findall("<polygon ", mixed)), len(re.findall("<polygon ", first)))
        self.assertIn("<path ", mixed)
        doubles = plots.build_3d_svg(surf + "\n" + surf.replace("x+y", "x-y+10")).finish()
        self.assertEqual(len(re.findall("<polygon ", doubles)), 2 * len(re.findall("<polygon ", first)))
        with self.assertRaises(plots.RenderError):
            plots.build_3d_svg("")

    def test_implicit_plane_and_small_sphere(self):
        for expr in ("x^2", "x^2+y^2+z^2-0.01^2"):
            with self.subTest(expr=expr):
                svg = plots.build_3d_svg("[domain=-1:1,samples=12] "+expr, force_implicit=True)
                self.assertIn("<polygon ", svg.finish())

    def test_dot_edges_and_attributes(self):
        nodes, edges, direction = plots.parse_flowchart(
            'digraph G { graph [rankdir=RL]; A -> B -> C [label="edge"]; B [label="node"]; }',
        )
        self.assertEqual(direction, "RL")
        self.assertEqual({n.nid: n.label for n in nodes}, {"A": "A", "B": "node", "C": "C"})
        self.assertEqual([(e.u, e.v, e.label) for e in edges], [("A", "B", "edge"), ("B", "C", "edge")])
        _, edges, _ = plots.parse_flowchart("graph G { A -- B; }")
        self.assertFalse(edges[0].directed)
        self.assertNotIn("<polygon ", plots.build_flowchart_svg("graph G { A -- B; }").finish())

    def test_mermaid_directions_and_fsm_end_marker(self):
        for direction, coordinate in [("RL", "x"), ("BT", "y")]:
            with self.subTest(direction=direction):
                svg = ET.fromstring(plots.build_flowchart_svg(f"flowchart {direction}\nA --> B").finish())
                nodes = {e.text: float(e.get(coordinate)) for e in svg.findall("s:text", SVG_NS)}
                self.assertGreater(nodes["A"], nodes["B"])
        nodes, edges, _ = plots.parse_flowchart("stateDiagram-v2\n[*] --> Idle\nIdle --> [*]", True)
        self.assertIn(("Idle", "[*]"), [(e.u, e.v) for e in edges])
        self.assertIn("end", [n.shape for n in nodes])

    def test_plot_exports_png_and_svg(self):
        out = plots.render("x^2", "plot2d", dpi=72, strict=True)
        self.assertTrue(out.png.startswith(b"\x89PNG"))
        self.assertIn("<svg", out.svg)
