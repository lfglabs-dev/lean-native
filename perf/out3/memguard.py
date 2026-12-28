#!/usr/bin/env python3
"""memguard.py LIMIT_GB cmd...: runs cmd in its own session and kills it if the session's resident memory passes the limit."""
import os, signal, subprocess, sys, time

limit = float(sys.argv[1]) * 2**30
p = subprocess.Popen(sys.argv[2:], start_new_session=True)
page, peak = os.sysconf("SC_PAGE_SIZE"), 0
while p.poll() is None:
    total = 0
    for d in os.listdir("/proc"):
        if not d.isdigit():
            continue
        try:
            if os.getsid(int(d)) == p.pid:
                with open(f"/proc/{d}/statm") as f:
                    total += int(f.read().split()[1]) * page
        except (OSError, ProcessLookupError):
            pass
    peak = max(peak, total)
    if total > limit:
        os.killpg(p.pid, signal.SIGKILL)
        sys.exit(f"memguard: killed at {total / 2**30:.1f} GiB")
    time.sleep(1)
print(f"memguard: peak {peak / 2**30:.1f} GiB", file=sys.stderr)
sys.exit(p.returncode)
