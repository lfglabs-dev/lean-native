"""Regression controls for the two-sided compiler evidence adapter."""
import unittest
from pair_screen import enrich, pairs, shadow_decision


def fixture(mode, blocked=False):
    row = dict(visibility=mode, diagnosticOnly=True, equation='f.trialFold.equation', axioms=[],
               stockMatched=True, outsideQuiet=[], localIndirectBodies=[], toolchainMono=[],
               impureSignature=dict(types=['obj'], borrow=[False], result='obj'))
    a = dict(row, root='f', stockMatched=not blocked)
    b = dict(row, root='f.trialFold')
    a['shadowDecision'] = shadow_decision(dict(a, sourceRanking={}), b)
    return [a, b]


class PairScreen(unittest.TestCase):
    def test_visibility(self):
        a, b = fixture('a')
        c, d = fixture('b', True)
        ds = enrich([d, a, c, b])
        self.assertEqual([(r['visibility'], r['admission']['screen']['executable']) for r in ds],
                         [('a', 'unknown'), ('b', 'fail')])

    def test_refusals(self):
        a, b = fixture('a')
        c, d = fixture('b')
        for rows in ([], [a, b, b], [a, d], [c, b], [d], [a]):
            with self.assertRaises(ValueError):
                pairs(rows)
        for change in (dict(stockMatched=False), dict(localIndirectBodies=['x']),
                       dict(outsideQuiet=['x']), dict(axioms=['Classical.choice']),
                       dict(impureSignature=dict(b['impureSignature'], borrow=[True]))):
            with self.assertRaises(ValueError):
                pairs([a, dict(b, **change)])
        a['shadowDecision']['installed'] = True
        with self.assertRaises(ValueError):
            pairs([a, b])


if __name__ == '__main__':
    unittest.main()
