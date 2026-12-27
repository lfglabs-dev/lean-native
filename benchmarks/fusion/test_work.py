"""Run from repo root; synthetic cardinalities, not timing observations."""
from pathlib import Path
import tempfile
import unittest
from work import describe, run


class Work(unittest.TestCase):
    def test_source_offers(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            result = run(root, 10, None)
            self.assertFalse(result['installed'])
            self.assertEqual(len(result['rankings']), 3)
            for row in result['rankings']:
                rank, = row['siteRanks']
                path, = row['proofPaths']
                self.assertEqual(rank['alternatives'][0], [path, None])
                self.assertEqual(rank['alternatives'][1][0][-1], 'LeanNative.Rewrite.OrderedOffers.lowerFold')
                self.assertIsNone(rank['selected'])
                m = 10 if path == ['Array.foldl_map'] else None
                self.assertEqual(rank['conditionalVisits'], [dict(originalVisits=[10 + (m or 0), 20],
                                 fusedVisits=10, intermediateElements=m), None])

            def req(rule, m, n=10):
                return dict(path=[rule], elements=n, filterOutput=m)

            requests = [req(f'{kind}.foldl_{op}', m) for kind in ('List', 'Array')
                        for op in ('filter', 'filterMap') for m in (0, 3, 10)]
            for r, counts in zip(requests, describe(root, requests), strict=True):
                m = r['filterOutput']
                self.assertEqual(counts, dict(originalVisits=[10+m]*2, fusedVisits=10, intermediateElements=m))
            unknown = req('Other', None)
            chain = dict(unknown, path=['Array.foldl_map', 'Array.foldl_map'])
            self.assertEqual(describe(root, [unknown, chain]), [None, None])
            self.assertEqual(describe(root, [req('List.foldl_map', 0, 0)])[0]['originalVisits'], [0, 0])
            with self.assertRaisesRegex(ValueError, 'inconsistent cardinality'):
                describe(root, [req('Array.foldl_filter', 11)])


if __name__ == '__main__':
    unittest.main()
