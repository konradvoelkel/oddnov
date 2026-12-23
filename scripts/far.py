"""The largest range at a prime within a limit of time and memory: small runs first, then a fit, then the long run.

far.py P FIRST_T [--minutes 60] [--gigabytes 32] [--threads 16] [--start-after HH:MM] [--out out]

Time and memory are fitted as powers of T through the last two runs. Every run has the limits itself (systemd-run, timeout);
a last run that breaks one is repeated with a smaller T. The table of the runs goes to OUT/far-P.json.
"""
import argparse
import datetime
import json
import math
import re
import subprocess
import time
from pathlib import Path

a = argparse.ArgumentParser()
a.add_argument("p", type=int)
a.add_argument("first", type=int)
a.add_argument("--minutes", type=float, default=60)
a.add_argument("--gigabytes", type=float, default=32)
a.add_argument("--threads", type=int, default=16)
a.add_argument("--start-after")
a.add_argument("--out", default="out")
a = a.parse_args()
root = Path(__file__).resolve().parent.parent
out = root / a.out
q, limit = 2 * a.p - 2, a.minutes * 60
runs, words = [], 0


def available():
    text = Path("/proc/meminfo").read_text()
    return int(re.search(r"MemAvailable:\s+(\d+)", text)[1]) / 1e6


def digits(words):
    return int((64 * words - 16) / math.log2(a.p))


def run(top):
    """One run; repeated with longer numbers if R was too small. None if it broke a limit."""
    global words
    while True:
        r = digits(words)
        name = f"far-{a.p}-{top}"
        began = time.time()
        with open(out / f"{name}.txt", "w") as o, open(out / f"{name}.err", "w") as e:
            code = subprocess.run(
                ["systemd-run", "--user", "--scope", "--quiet", "-p", f"MemoryMax={int(a.gigabytes * 1e9)}", "-p", "MemorySwapMax=0",
                 "nice", "timeout", str(int(limit)), "env", f"ODDNOV_THREADS={a.threads}", str(root / "target/release/oddnov"),
                 str(a.p), str(top), str(r)], stdout=o, stderr=e).returncode
        seconds = time.time() - began
        err = (out / f"{name}.err").read_text()
        peak = max([int(x) for x in re.findall(r"s +(\d+) MB ", err)] or [0]) / 1000
        row = {"T": top, "stem": q * top, "R": r, "words": words, "seconds": round(seconds, 1), "gigabytes": round(peak, 2), "exit": code}
        runs.append(row)
        print(row, flush=True)
        (out / f"far-{a.p}.json").write_text(json.dumps({"p": a.p, "threads": a.threads, "runs": runs}, indent=1))
        if code and "R is too small" in err and words < 8:
            words += 1
            continue
        if code and not re.search("memory|No space", err) and code not in (124, 137, 143, -9):
            raise SystemExit(f"p = {a.p}, T = {top}: failed with {code}: {err[-400:]}")
        return row if code == 0 else None


def reach(one, two, seconds, gigabytes):
    """The largest T for these limits by the power laws through two runs, with the exponents at least 4."""
    step = math.log(two["T"] / one["T"])
    best = math.inf
    for key, most in (("seconds", seconds), ("gigabytes", gigabytes)):
        power = max(4, math.log(max(two[key], 0.01) / max(one[key], 0.01)) / step)
        best = min(best, two["T"] * (most / max(two[key], 0.01)) ** (1 / power))
    return int(best)


while a.start_after and datetime.datetime.now().strftime("%H:%M") < a.start_after:
    time.sleep(60)
while available() < a.gigabytes + 2:
    time.sleep(60)
words = next(w for w in range(1, 9) if digits(w) >= 2 * a.p + 2)
one = run(a.first)
two = run(int(a.first * 1.2))
assert one and two, "the first range is too large"
for share in (0.03, 0.15):
    top = reach(one, two, limit * share, a.gigabytes * 0.6)
    if top > two["T"] * 1.03 and (new := run(top)):
        one, two = two, new
top = reach(one, two, limit * 0.85, a.gigabytes * 0.88)
while top > two["T"] * 1.02:
    if run(top):
        break
    top = int(top * 0.94)
print(f"p = {a.p} done", flush=True)
