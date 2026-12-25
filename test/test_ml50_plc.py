import unittest
from tools.ml50_plc import ROOT, check, evaluate, parse


class LadderTest(unittest.TestCase):
    def setUp(self):
        self.data = (ROOT/"test/fixtures/ml50/plc156/permit.xml").read_text().encode()
        self.nodes = parse(self.data)
        self.trace = list(evaluate(self.nodes))

    def test_timer(self):
        self.assertEqual(len(self.trace), 5120)
        # Start, hold twice, cancel despite start, idle.
        idx = 2*256 + 3*4
        self.assertEqual(self.trace[5*idx:5*idx+5], [
            f"{idx} 0 1 0 0", f"{idx} 1 1 10 0", f"{idx} 2 1 20 1",
            f"{idx} 3 0 0 0", f"{idx} 4 0 0 0"])

    def test_reject_and_detect(self):
        for before, after in [(b'T#20ms', b'T#10ms'), (b'negated="true"', b'negated="false"'),
                              (b'Latched', b'Other'), (b'refLocalId="7"', b'refLocalId="99"')]:
            with self.assertRaises(ValueError):
                parse(self.data.replace(before, after))
        for key, field, replacement in [(4, 4, False), (4, 2, (2,)), (8, 5, "T#10ms"),
                                         (10, 2, (7,))]:
            mutant = [list(node) for node in self.nodes]
            mutant[key-1][field] = replacement
            actual = list(evaluate(mutant))
            self.assertEqual(len(actual), len(self.trace))
            with self.assertRaisesRegex(ValueError, "row "):
                check(actual, self.trace)
        with self.assertRaises(ValueError):
            check([], self.trace)


if __name__ == "__main__":
    unittest.main()
