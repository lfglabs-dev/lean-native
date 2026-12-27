"""Check real offer association, conditional push replay, and fallback."""
from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

from resources import attach, stage_table, summaries
from work import run


class Resources(unittest.TestCase):
    def profiles(self, n, m=None, chains=False):
        with tempfile.TemporaryDirectory() as work:
            report = run(Path(work), n, m, chains)
            enriched = attach(deepcopy(report))
        tables = {row['rankEquation']: row['siteRanks'][0].pop('conditionalStorage')
                  for row in enriched['rankings']}
        self.assertEqual(report, enriched)
        return tables

    def test_filter(self):
        for m in (None, 278):
            tables = self.profiles(65536, m)
            for name in ('sparseHash', 'thresholdHash'):
                table = tables[name + '.trialFold.equation']
                self.assertEqual(table['candidateStages'], [[], None])
                stage, = table['stages']
                self.assertEqual(stage['pushes'], m)
                self.assertEqual(stage['totals'], None if m is None else dict(
                    capacity=510, priorSlots=494, changed=8, grew=8, full=8, nonexclusive=1))
            self.assertIsNone(tables['sumNext.trialFold.equation']['stages'][0]['totals'])

    def test_prefixes(self):
        tables = self.profiles(10, chains=True)
        table = tables['pipeline.trialFold.equation']
        self.assertEqual(table['originalStages'], [0, 1, 2])
        self.assertEqual(table['candidateStages'], [[0, 1], [0], [], None])
        self.assertEqual([s['rule'] for s in table['stages']],
                         ['Array.foldl_filter', 'Array.foldl_map', 'Array.foldl_map'])
        self.assertIsNone(table['stages'][0]['totals'])
        for name in ('compact', 'shared'):
            stages = tables[name + '.trialFold.equation']['stages']
            self.assertTrue(all(s['scenario'] is None for s in stages))
        self.assertEqual(len(tables['shared.trialFold.equation']['stages']), 1)

    def test_controls(self):
        self.assertEqual(summaries({0})[0]['capacity'], 0)
        with self.assertRaisesRegex(ValueError, 'replay limit'):
            summaries({1_000_001})
        path = ['Array.foldl_map', 'Array.foldl_filter']
        rank = dict(alternatives=[[path[:1], None], [path, None]], conditionalVisits=[
            dict(stageOutputBounds=[[0, 10], [0, 10]]), dict(stageOutputBounds=[[0, 9], [0, 9]])])
        with self.assertRaisesRegex(ValueError, 'inconsistent stage bounds'):
            stage_table(path, rank)
        rank['alternatives'][0][0] = path[1:]
        with self.assertRaisesRegex(ValueError, 'not a region prefix'):
            stage_table(path, rank)


if __name__ == '__main__':
    unittest.main()
