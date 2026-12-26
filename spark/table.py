"""table.py times.csv : one Markdown table for each number of elements: median ns per element (and lowest), cycles, instructions."""
import csv, sys
rows = list(csv.DictReader(open(sys.argv[1])))
for n in dict.fromkeys(r['elements'] for r in rows):
    print(f'\n## {n} elements\n\n| program | variant | ns per element, median | lowest | cycles per element | instructions per 16 | time against plan step 7 |\n|---|---|---|---|---|---|---|')
    here = [r for r in rows if r['elements'] == n]
    base = {r['program']: float(r['ns_median']) for r in here if r['variant'] == 'plan step 7'}
    for r in here:
        print(f"| {r['program']} | {r['variant']} | {r['ns_median']} | {r['ns_min']} | {r['cycles_median']} | {r['instructions_per_16']} | {float(r['ns_median']) / base[r['program']]:.2f} |")
