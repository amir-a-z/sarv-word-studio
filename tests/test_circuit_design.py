"""Numerical, scan-order and routing regressions for the added circuit formats."""

import json
import unittest

from circuit_routing import crosses_rect, orthogonal_route
from engine_circuit import CircuitEngine, CircuitError, classify_circuit, parse_logic, render_circuit


class DigitalTimingTests(unittest.TestCase):
    def test_bus_select_uses_declared_index_and_propagation_delay(self):
        code = ("IN DATA[4:7], CLK\nP = AND(DATA[4], DATA[6])\nQ = DFF(P, CLK)\nOUT Q\n"
                "AT 0 DATA=0b1010, CLK=0\nAT 10 CLK=1\nDELAY P=3\nDELAY Q=2\n"
                "WATCH DATA, DATA[4], P, CLK, Q\nRUN 20")
        result = CircuitEngine.simulate_logic(code)
        self.assertEqual(result.signals["DATA[4]"][0], (0, "1"))
        self.assertIn((3, "1"), result.signals["P"])
        self.assertIn((12, "1"), result.signals["Q"])
        self.assertEqual(render_circuit(code, "logic-sim", strict=True).kind, "logic-sim")

    def test_schematic_bit_tap_is_drawn_as_a_distinct_connection(self):
        diagram = parse_logic("IN DATA/4\nY = BUF(DATA[2])\nOUT Y")
        tap = next(part for part in diagram.comps if part.cid == "DATA[2]")
        input_nets = {wire.net for wire in diagram.wires if tap.pins["I1"] in wire.pts}
        output_nets = {wire.net for wire in diagram.wires if tap.pins["DATA[2]"] in wire.pts}
        self.assertTrue(input_nets and output_nets)
        self.assertFalse(input_nets.intersection(output_nets))
        with self.assertRaisesRegex(CircuitError, "بیت"):
            parse_logic("IN DATA/4\nY = BUF(DATA[4])\nOUT Y")

    def test_packed_bus_can_be_split_by_the_schematic_and_simulator(self):
        code = ("IN A, B\nD = PACK(A, B)\nQ = BUF(D[1])\nOUT Q\n"
                "AT 0 A=1, B=0\nWATCH D, Q\nRUN 10")
        self.assertIn("D[1]", [part.cid for part in parse_logic(code.split("AT 0")[0]).comps])
        signal = CircuitEngine.simulate_logic(code).signals
        self.assertIn((1, "10"), signal["D"])
        self.assertIn((2, "1"), signal["Q"])

    def test_short_pulse_is_cancelled_by_inertial_delay(self):
        code = ("IN A, E\nY = TRI(A, E)\nOUT Y\nDELAY 4\nRUN 20\n"
                "AT 0 A=0, E=1\nAT 6 A=1\nAT 7 A=0\nAT 13 E=0")
        y = CircuitEngine.simulate_logic(code).signals["Y"]
        self.assertEqual(y, ((0, "X"), (4, "0"), (17, "Z"), (20, "Z")))

    def test_declared_vector_width_mismatch_is_reported(self):
        with self.assertRaisesRegex(CircuitError, "عرض"):
            CircuitEngine.simulate_logic("IN DATA/4\nY/2=BUF(DATA)\nOUT Y\nAT 0 DATA=6\nRUN 10")


class LadderScanTests(unittest.TestCase):
    def test_timer_and_seal_in_follow_scan_order(self):
        code = ("L1 -- NC(Stop) -- [NO(Start) // NO(Motor)] -- COIL(Motor) -- N\n"
                "L1 -- NO(Motor) -- TON(T1, 20) -- N\nL1 -- NO(T1) -- COIL(Q) -- N\n"
                "SCAN 10\nRUN 70\nAT 5 Start=1\nAT 15 Start=0\nAT 45 Stop=1\nWATCH Motor, T1, Q")
        signal = CircuitEngine.simulate_ladder(code).signals
        self.assertEqual(signal["Motor"], (False, True, True, True, True, False, False, False))
        self.assertEqual(signal["Q"], (False, False, False, True, True, False, False, False))
        self.assertEqual(render_circuit(code, "ladder-sim", strict=True).kind, "ladder-sim")

    def test_counter_counts_edges_and_reset_is_applied(self):
        code = ("L1 -- NO(In) -- CTU(C1, 2) -- N\nL1 -- NO(Clear) -- RESET(C1) -- N\n"
                "L1 -- NO(C1) -- COIL(Q) -- N\nSCAN 10\nRUN 70\n"
                "AT 10 In=1\nAT 30 In=0\nAT 40 In=1\nAT 60 Clear=1\nWATCH Q")
        signal = CircuitEngine.simulate_ladder(code).signals
        self.assertEqual(signal["Q"], (False, False, False, False, True, True, False, False))


class RoutingTests(unittest.TestCase):
    def test_visibility_path_avoids_several_staggered_obstacles(self):
        boxes = [(4, -6, 8, 2), (10, -2, 14, 6), (7, 5, 12, 8), (-1, 4, 4, 9)]
        route = orthogonal_route((0, 0), (16, 0), boxes, clearance=1)
        self.assertTrue(route)
        for a, b in zip(route, route[1:]):
            self.assertTrue(a[0] == b[0] or a[1] == b[1])
            self.assertFalse(any(crosses_rect(a, b, rect) for rect in boxes))

    def test_two_layer_pcb_routes_crossing_nets_and_exports_kicad(self):
        source = json.dumps({
            "board": {"width": 20, "height": 14},
            "pads": [
                {"id": "A", "at": [2, 7], "layer": "F.Cu"}, {"id": "B", "at": [18, 7], "layer": "B.Cu"},
                {"id": "C", "at": [10, 2], "layer": "F.Cu"}, {"id": "D", "at": [10, 12], "layer": "F.Cu"},
            ],
            "nets": {"SIGNAL": ["A", "B"], "GND": ["C", "D"]},
        })
        result = CircuitEngine.route_pcb(source)
        self.assertFalse(result.unrouted)
        self.assertIn("(via ", result.kicad())
        self.assertIn('(layer "B.Cu") (net 1)', result.kicad())
        self.assertEqual(render_circuit(source, "pcb", strict=True).warnings, [])

    def test_unrouted_pcb_is_reported_at_the_render_entry_point(self):
        source = json.dumps({
            "board": {"width": 20, "height": 14},
            "pads": [{"id": "A", "at": [2, 7]}, {"id": "B", "at": [18, 7]}],
            "keepouts": [{"from": [9, 0], "to": [11, 14]}],
            "nets": {"N": ["A", "B"]},
        })
        result = render_circuit(source, "pcb", strict=True)
        self.assertEqual(result.meta["board"].unrouted, (("N", "B"),))
        self.assertIn("B", result.warnings[0])

    def test_pid_language_validates_ports_and_retains_existing_svg_input(self):
        code = ("equipment TK1 tank : خوراک\nequipment P1 pump\n"
                "instrument LT1 LT-101\npipe TK1.out -> P1.in : آب\nsignal LT1.bottom -- TK1.top")
        self.assertEqual(classify_circuit(code), "pid")
        self.assertEqual(render_circuit(code, "pid", strict=True).kind, "pid")
        with self.assertRaisesRegex(CircuitError, "invalid"):
            render_circuit(code.replace("P1.in", "P1.invalid"), "pid", strict=True)
        self.assertEqual(classify_circuit('<svg width="20" height="20"/>', "pid"), "svg")
