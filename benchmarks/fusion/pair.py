"""Manual linked regression on the trusted PairCases fixture; see Runtime.md."""
import os
from pathlib import Path
import subprocess
import tempfile

from order_trial import tools


def main():
    if (os.uname().sysname, os.uname().machine) != ('Linux', 'x86_64'):
        raise SystemExit('linked fixtures require x86-64 Linux')
    os.environ['ELAN_TOOLCHAIN'] = Path('lean-toolchain').read_text().strip()
    driver = os.environ.get('LEAN_PATH')
    if not driver:
        raise SystemExit('Set LEAN_PATH to the olean roots for LeanNative.Driver.BuildExe and its dependencies')
    with tempfile.TemporaryDirectory() as work:
        try:
            tools(Path(work))
            # Compile the same trusted fixture through stock EmitC as a separate
            # executable. Do not satisfy any LNIR references with stock C.
            source = Path(work) / 'stock.c'
            binary = Path(work) / 'stock'
            subprocess.run(['lean', '-c', source, 'benchmarks/fusion/PairCases.lean'],
                           check=True, timeout=120)
            for flags in (['-O0'], ['-O3', '-flto=thin']):
                subprocess.run(['leanc', *flags, '-DSTOCK_PAIR', 'benchmarks/fusion/LinkedPair.c',
                                source, '-o', binary], check=True, timeout=120)
                subprocess.run([binary], check=True, timeout=30)
        finally:
            os.environ['LEAN_PATH'] = driver
        subprocess.run(['lean', '--run', 'benchmarks/fusion/Caller.lean', '--pair', work],
                       check=True, timeout=300)


if __name__ == '__main__':
    main()
