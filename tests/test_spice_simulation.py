"""SPICE model resolution and waveform integration regressions."""

import json
import math
import unittest

from engine_circuit import CircuitEngine, CircuitError, SecurityError, parse_spice, render_circuit


NETLIST = """V1 in 0 1
X1 in out lowpass r=1k
B1 scaled 0 V=2*V(out)
.lib "models.lib" typical
.tran 10u 5m uic
.save v(out) v(scaled)
"""
LIBRARY = """.lib slow
.subckt lowpass a b
R1 a b 100k
.ends
.endl slow
.lib typical
.include "filter.inc"
.endl typical
"""
FILTER = """.subckt lowpass a b params: r=2k
R1 a b {r}
Xcap b 0 cap
.ends lowpass
.subckt cap a b
C1 a b 1u IC=0
.ends cap
"""


class AdvancedSpiceTests(unittest.TestCase):
    def setUp(self):
        self.code = json.dumps({"netlist": NETLIST, "files": {"models.lib": LIBRARY, "filter.inc": FILTER}})

    def test_library_selection_nested_parameters_and_behavioral_symbol(self):
        diagram = parse_spice(self.code)
        parts = {c.cid: c for c in diagram.comps}
        self.assertEqual(set(parts), {"V1", "X1.R1", "X1.Xcap.C1", "B1"})
        self.assertEqual(parts["X1.R1"].value, "1k")
        self.assertEqual(parts["B1"].kind, "BV")
        self.assertEqual(diagram.notes, [])

    def test_external_model_type_and_local_nets_are_scoped(self):
        diagram = parse_spice('X1 in 0 cell\nX2 in 0 cell\n.include part.lib', model_files={
            'part.lib': '.subckt cell a b\nM1 a gate b b device\nR1 a gate 1k\n.model device PMOS\n.ends',
        })
        self.assertEqual([c.kind for c in diagram.comps], ["PMOS", "R", "PMOS", "R"])
        mos_pins = [c.pins["G"] for c in diagram.comps if c.kind == "PMOS"]
        gate_nets = [[w.net for w in diagram.wires if pin in (w.pts[0], w.pts[-1])] for pin in mos_pins]
        self.assertNotEqual(*gate_nets)

    def test_model_cycle_missing_file_and_undefined_subcircuit(self):
        with self.assertRaisesRegex(CircuitError, "حلقوی"):
            parse_spice(".include file.lib", model_files={"file.lib": ".include file.lib"})
        with self.assertRaisesRegex(SecurityError, "نسبی"):
            parse_spice(".include ../file.lib")
        with self.assertRaisesRegex(CircuitError, "files"):
            parse_spice(".include file.lib")
        with self.assertRaisesRegex(CircuitError, "تعریف نشده"):
            parse_spice("X1 a b missing")

    def test_control_voltage_has_distinct_electrical_pins(self):
        diagram = parse_spice("V1 ctrl 0 5\nE1 out 0 ctrl ref 2\nR1 out ref 1k\nR2 ref 0 1k")
        pins = next(c.pins for c in diagram.comps if c.cid == "E1")
        self.assertEqual(set(pins), {"+", "-", "C+", "C-"})
        connections = [set(w.net for w in diagram.wires if p in (w.pts[0], w.pts[-1])) for p in pins.values()]
        self.assertEqual(len(set(map(frozenset, connections))), 4)
        self.assertTrue(all(connections))

    def test_current_control_is_drawn_as_a_non_electrical_dependency(self):
        diagram = parse_spice("V1 in 0 1\nVsen in load 0\nR1 load 0 1k\nF1 out 0 Vsen 2\nR2 out 0 1k")
        self.assertTrue(any(w.no_junction and w.dashed and w.arrow_end for w in diagram.wires))

    def test_transient_validates_before_launch(self):
        with self.assertRaisesRegex(CircuitError, "گام"):
            CircuitEngine.simulate_spice("V1 a 0 1\n.tran 1n 1")
        with self.assertRaisesRegex(SecurityError, "دستور"):
            CircuitEngine.simulate_spice("V1 a 0 1\n.control\n.endc\n.tran 1u 1m")

    @unittest.skipUnless(CircuitEngine.has_spice_simulator(), "ngspice unavailable")
    def test_ngspice_transient_matches_analytic_rc_and_behavioral_source(self):
        result = CircuitEngine.simulate_spice(self.code)
        self.assertAlmostEqual(result.time[-1], 0.005)
        self.assertAlmostEqual(result.signals["v(out)"][-1], 1 - math.exp(-5), places=5)
        self.assertAlmostEqual(result.signals["v(scaled)"][-1], 2 * (1 - math.exp(-5)), places=5)
        diagram = render_circuit(self.code, "spice-sim", strict=True)
        self.assertEqual(diagram.kind, "spice-sim")
        self.assertEqual(diagram.meta["simulation"].signals, result.signals)
