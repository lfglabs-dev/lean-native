"""Size of the trusted code in files and lines: checks TRUSTED_SIZE.md and prints the change against a base commit.

`--write` writes the page. `--base REF` compares with REF; it is an error if git does not know REF.
"""

import argparse
import subprocess
import sys

import report

PAGE = report.ROOT / 'verification/continuity/TRUSTED_SIZE.md'

# Trusted, but no file of this repository or of its patched upstreams: name, version, what is known about it.
NO_SIZE = (
    ('Lean kernel, elaborator, compiler frontend, runtime and standard library', None, 'fixed by `lean-toolchain`'),
    ('clang and LLVM: optimizer, code generator, assembler, `objcopy`, `nm`', 'not fixed',
     'the clang of the Lean toolchain (23.1.3 in Lean 4.37.1) if it is there, else `clang`, `clang-18` or `clang-19` of the host'),
    ('Linker: lld or the linker that clang calls', 'not fixed', 'LLD 23.1.3 in the toolchain of Lean 4.37.1, else that of the host'),
    ('C library with its loader and threads', 'not fixed', 'that of the host; glibc on Linux'),
    ('`/usr/bin/sha256sum`, called by the replacement gate', 'not fixed', 'that of the host'),
    ('Operating system', 'not fixed', 'that of the host; CI uses the image `ubuntu-24.04`'),
    ('CPU and memory', 'not fixed', 'that of the host; the manifests of the CPU models name the processors that were tested'),
)


def rows(sizes):
    named = [('named', path, 1, lines) for path, lines in sizes['named_without_entry'].items()]
    return [(use, path, size['files'], size['lines']) for use in ('product', 'experimental')
            for path, size in sizes[use].items()] + named


def total(sizes, *uses):
    """Files and lines. No file is in two of the lists."""
    found = [(f, n) for use, _, f, n in rows(sizes) if use in uses]
    return sum(f for f, _ in found), sum(n for _, n in found)


def without_option(sizes):
    """Files and lines of the product that matter without an option of `report.ONLY_WITH_OPTION`."""
    found = [(f, n) for use, path, f, n in rows(sizes) if use != 'experimental' and path not in report.ONLY_WITH_OPTION]
    return sum(f for f, _ in found), sum(n for _, n in found)


def page(sizes):
    out = ['# Size of the trusted code', '',
           'Written by `trusted_size.py --write`; CI compares it with the files. The number of entries has its own limit',
           f'({report.TRUST_RATCHET["max_trusted_file_entries"]}, in `report.py`); this page has the size behind them, so an entry cannot hide what it holds.', '',
           '**The product trusts {:,} files with {:,} lines of this repository:** its entries and the files that `TRUSTED.md` names'
           .format(*total(sizes, 'product', 'named')), 'without an entry. What is outside this repository comes on top; see the end.', '',
           '**Without any option {:,} files with {:,} lines of these matter.** The others act only with an option, which stands beside them'
           .format(*without_option(sizes)), 'in the table below. `--backend`, which chooses the route, does not count as an option here.', '']
    titles = {'product': '## In use by the product\nThe entries of `TRUSTED.md`.',
              'experimental': '## Experimental, not relied on yet\nModels of processors for the machine code backend. No claim '
                              'about the product uses them, and `TRUSTED.md` does not\nlist them. When it does, they move to '
                              'the table above.'}
    for use, title in titles.items():
        files, lines = total(sizes, use)
        out += [title, '', '| Entry | Files | Lines |', '|---|---:|---:|']
        out += [f'| `{path}` | {f:,} | {n:,} |' for u, path, f, n in rows(sizes) if u == use]
        out += [f'| **Total** | **{files:,}** | **{lines:,}** |', '']
    out += ['A manifest counts all files of the model, with our patch, that our theorems import, directly or not. Many of these lines are',
            'proofs that the kernel checks, so the number is an upper bound for what a reader has to trust. It leaves out our own',
            'definitions in the statements of the theorems, such as the meaning of the loop language: read those with the theorem.', '',
            '## Named in `TRUSTED.md` without an entry',
            'Its text relies on these files, but they do not count for the limit of entries. They count for the size of the product.',
            '', '| File | Files | Lines | Only with |', '|---|---:|---:|---|']
    only = {path: f'`{option}`' for path, option in report.ONLY_WITH_OPTION.items()}
    out += [f'| `{path}` | {f:,} | {n:,} | {only.get(path, "")} |' for use, path, f, n in rows(sizes) if use == 'named']
    for title, size in (('Total', total(sizes, 'named')), ('Entries and named files', total(sizes, 'product', 'named')),
                        ('The same without any option', without_option(sizes))):
        out.append('| **{}** | **{:,}** | **{:,}** | |'.format(title, *size))
    out += ['', 'Not counted, although `TRUSTED.md` names them:', '']
    out += [f'- `{path}`: {why}.' for path, why in report.NAMED_BUT_NOT_TRUSTED.items()]
    lean = (report.ROOT / 'lean-toolchain').read_text(encoding='utf-8').strip().rpartition(':')[2]
    out += ['', '## Trusted without a size here', 'These are not in this repository. They are far larger than everything above.', '',
            '| What | Version | |', '|---|---|---|']
    out += [f'| {what} | {version or lean} | {note} |' for what, version, note in NO_SIZE]
    return '\n'.join(out) + '\n'


def at_commit(ref):
    """`read` for `trusted_size` that gives the files of a commit."""
    commit = subprocess.run(['git', 'rev-parse', '--verify', '--quiet', '--end-of-options', ref + '^{commit}'],
                            cwd=report.ROOT, capture_output=True, text=True)
    if commit.returncode:
        raise ValueError(f'TRUSTED_SIZE: git does not know the base {ref}')
    commit = commit.stdout.strip()

    def read(path):
        if not report.git('ls-tree', commit, '--', path):
            return None
        return report.git('show', f'{commit}:{path}')
    return commit, read


def change(old, new):
    """The change as text, with a line for everything that is in one of the two."""
    was, now = ({(use, path): (f, n) for use, path, f, n in rows(s)} for s in (old, new))
    out = [f'{"":14}{"files":>7}{"lines":>9}{"change":>9}  entry']
    for use, path in sorted(was.keys() | now.keys(), key=lambda k: (['product', 'named', 'experimental'].index(k[0]), k[1])):
        before, after = was.get((use, path)), now.get((use, path), (0, 0))
        note = '' if before and (use, path) in now else '  (new)' if not before else '  (gone)'
        out.append(f'{use:14}{after[0]:7}{after[1]:9}{after[1] - (before or (0, 0))[1]:+9}  {path}{note}')
    for uses in (['product'], ['named'], ['product', 'named'], ['experimental']):
        (f0, n0), (f1, n1) = total(old, *uses), total(new, *uses)
        out.append(f'{"+".join(uses):14}{f1:7}{n1:9}{n1 - n0:+9}  TOTAL, {f1 - f0:+} files')
    return '\n'.join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--base', metavar='REF')
    args = parser.parse_args()
    try:
        report.check_manifests()
        sizes = report.trusted_size()
        if args.write:
            PAGE.write_text(page(sizes), encoding='utf-8')
        if args.base:
            commit, read = at_commit(args.base)
            print(f'Trusted code, change against {commit[:12]}:')
            print(change(report.trusted_size(read), sizes))
        if not PAGE.is_file() or PAGE.read_text(encoding='utf-8') != page(sizes):
            raise ValueError('TRUSTED_SIZE: TRUSTED_SIZE.md is not what the files give; run trusted_size.py --write')
    except ValueError as e:
        sys.exit(str(e))


if __name__ == '__main__':
    main()
