"""Synthetic regression for the whole-process adapter. No timing runs."""
import os
import unittest
from order_trial import screen


class CostScreen(unittest.TestCase):
    def run_case(self, n=11, aa=101, b=90, **mutant):
        rows = [{key: dict(ns=t, output='orders 42\n', stderr='', n=10, rounds=2)
                 for key, t in [('a', 100), ('aa', aa), ('b', b)]} for _ in range(n)]
        rows[-1]['b'].update(mutant)
        return screen(rows, os.environ['LEAN_PATH'])

    def test_controls(self):
        good = self.run_case()
        self.assertEqual(good, dict(passed=True, reason='ok', aaSpreadPermille=10,
                                    abGainPermille=100, medianNs=[100, 101, 90], productionInstalled=False))
        for change in [dict(n=10), dict(aa=106), dict(b=100), dict(b=110),
                       dict(rounds=3), dict(output='orders 43\n'), dict(stderr='warning')]:
            with self.subTest(change=change):
                self.assertFalse(self.run_case(**change)['passed'])
        with self.assertRaises(RuntimeError):
            self.run_case(ns=0)


if __name__ == '__main__':
    unittest.main()
