"""Manual linked regression on the trusted PairCases fixture; see Runtime.md."""
import os
from pathlib import Path
import subprocess
import tempfile

from order_trial import tools


def main():
    os.environ['ELAN_TOOLCHAIN'] = Path('lean-toolchain').read_text().strip()
    driver = os.environ.get('LEAN_PATH')
    if not driver:
        raise SystemExit('Set LEAN_PATH to the olean roots for LeanNative.Driver.BuildExe and its dependencies')
    with tempfile.TemporaryDirectory() as work:
        try:
            tools(Path(work))
        finally:
            os.environ['LEAN_PATH'] = driver
        subprocess.run(['lean', '--run', 'benchmarks/fusion/Caller.lean', '--pair', work],
                       check=True, timeout=300)


if __name__ == '__main__':
    main()
