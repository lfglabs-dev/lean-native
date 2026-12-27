"""Run from repo root; synthetic cardinalities, not timing observations."""
from pathlib import Path
import tempfile
import unittest
from work import describe, run


class Work(unittest.TestCase):
    def test_prefixes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            result = run(root, 10, None, chains=True)
            by_name = {r['rankEquation']: r for r in result['rankings']}
            self.assertEqual(len(result['rankings']), 3)
            for name, rules, sizes, visits in [
                    ('pipeline', ['Array.foldl_map'] * 2 + ['Array.foldl_filter'], [3, 3, 3], [16, 13, 10]),
                    ('compact', ['List.foldl_map', 'List.foldl_filterMap', 'List.foldl_map'], [10, 3, 3], [23, 20, 10]),
                    ('shared', ['Array.foldl_map'], [10], [10])]:
                row = by_name[name + '.trialFold.equation']
                self.assertEqual(row['proofPaths'], [rules])
                rank, = row['siteRanks']
                self.assertIsNone(rank['selected'])
                counts = rank['conditionalVisits']
                self.assertEqual(len(counts), len(visits) + int(name != 'compact'))
                if name != 'compact':
                    self.assertIsNone(counts[-1])
                reqs = []
                for i in range(len(visits)):
                    path, cost = rank['alternatives'][i]
                    self.assertEqual(path, rules[:i+1])
                    self.assertIsNone(cost)
                    reqs.append(dict(path=path, elements=10, filterOutput=None,
                                     region=dict(rules=rules, outputs=sizes)))
                for i, exact in enumerate(describe(root, reqs)):
                    self.assertEqual(exact['originalVisits'], [10 + sum(sizes)] * 2)
                    self.assertEqual(exact['candidateVisits'], [visits[i]] * 2)
                    self.assertEqual(exact['removedVisits'], [10 + sum(sizes) - visits[i]] * 2)
                    for key in ('candidateVisits', 'originalVisits', 'removedVisits'):
                        self.assertLessEqual(counts[i][key][0], exact[key][0])
                        self.assertGreaterEqual(counts[i][key][1], exact[key][1])
                if name == 'compact':
                    self.assertEqual(counts[0]['stageOutputBounds'], [[10, 10], [0, 10], [0, 10]])
                    self.assertEqual(counts[1]['candidateVisits'], [20, 20])
                    self.assertEqual(counts[2]['removedVisits'], [10, 30])
            bad = dict(path=['Array.foldl_filter'], elements=10, filterOutput=None,
                       region=dict(rules=['Array.foldl_filter', 'List.foldl_map'], outputs=None))
            chain = ['Array.foldl_map', 'Array.foldl_filter']
            wrong = dict(bad, region=dict(rules=chain, outputs=None))
            self.assertEqual(describe(root, [bad, wrong]), [None, None])
            for invalid in ([], [3, 2], [3, 4], [11, 11]):
                with self.assertRaisesRegex(ValueError, 'stage output'):
                    describe(root, [dict(bad, path=chain, region=dict(rules=chain, outputs=invalid))])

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
