import unittest
from tools.ml50_fox import DOMAIN, decode, encode, observations, reference


class FreeTableTest(unittest.TestCase):
    def test_nullable(self):
        for row in DOMAIN:
            raw = encode([row])
            self.assertEqual(406, len(raw))
            self.assertEqual(int(row[1] is None), raw[404])
            self.assertEqual([row], decode(raw))

    def test_invalid(self):
        for row in [("A", -10000000), ("A", 100000000), ("A", 0.1),
                    ("A", True), ("AAA", 1), ("a", 1)]:
            with self.assertRaises(ValueError):
                encode([row])
        raw = encode([("A", 101)])
        for i, byte in [(0, 3), (4, 2), (8, 0), (81, 3), (128, 0),
                        (392, 42), (393, 0), (401, 44), (404, 1), (404, 2), (405, 0)]:
            with self.assertRaises(ValueError):
                decode(raw[:i] + bytes([byte]) + raw[i+1:])
        for bad in [raw[:-1], raw + b" ", b""]:
            with self.assertRaises(ValueError):
                decode(bad)

    def test_modes(self):
        rows = [("A", None), ("", 1), ("A", -3), ("AB", 100)]
        self.assertEqual(-3, reference(rows, True))
        self.assertEqual(97, reference(rows, False))
        self.assertEqual(4096, len(list(observations())))
