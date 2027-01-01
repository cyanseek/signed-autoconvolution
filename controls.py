#!/usr/bin/env python3
"""Small exact examples and corruption tests for both compiled programs."""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path
import struct
import subprocess
import tempfile


def run(cmd, want, reason=""):
    p = subprocess.run(cmd, text=True, capture_output=True)
    if (p.returncode == 0) != want or reason not in p.stderr:
        raise RuntimeError((p.returncode, p.stdout, p.stderr))
    return p.stdout


def require(cond):
    if not cond:
        raise ValueError("control failed")


def check(a, c, case):
    n = len(a)
    direct = [sum(x*y for i, x in enumerate(a) for j, y in enumerate(a)
                  if i+j == k) for k in range(2*n-1)]
    require(c == direct)
    peak = max(map(abs, c))
    require(case["absmax"] == peak and abs(c[case["index"]]) == peak)
    require(case["sum"] == sum(a) and sum(c) == sum(a)**2)
    require(case["min"] == min(c) and case["max"] == max(c))
    # Direct interval overlaps in units of one cell, including both tails.
    ext = [0]+c+[0]
    for k in range(2*n):
        t = F(k)+F(4, 7)
        overlap = sum(x*y*max(0, min(i+1, t-j)-max(i, t-j-1))
                      for i,x in enumerate(a) for j,y in enumerate(a))
        require(overlap == (1+k-t)*ext[k]+(t-k)*ext[k+1])
        require(abs(overlap) <= peak)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--checker", type=Path, default=Path("./signed_square"))
    ap.add_argument("--ntt", type=Path, default=Path("./check_ntt"))
    args = ap.parse_args()
    with tempfile.TemporaryDirectory() as td:
        raw, knots = Path(td) / "a", Path(td) / "c"
        cmd = [args.checker.resolve(), raw, knots]
        ntt = [args.ntt.resolve(), raw, knots]
        examples = [[3, -2], [-1], [0, -4, 0, 3, 0], [-6, 2, 11, -10, 0],
                    [1, 2, 0, -14, 1, -3, 0, 0], [10**15, -2**51, 7, 1],
                    [0, 0, 5, 0, 0, 0, -7, -8, 4, 5, 2]]
        for a in examples:
            raw.write_bytes(struct.pack("<%dq" % len(a), *a))
            out = json.loads(run(cmd, True))
            b = knots.read_bytes()
            c = [int.from_bytes(b[i:i+16], "little", signed=True)
                 for i in range(0, len(b), 16)]
            check(a, c, out)
            run(ntt, True)
            if a == [3, -2]:
                require(out["absmax"] == 12 and out["max"] == 9)
            knots.write_bytes(bytes([b[0]^1])+b[1:])
            run(ntt, False, "NTT mismatch")
        raw.write_bytes(struct.pack("<qq", 2, -2))
        run(cmd, False, "zero mass")
        raw.write_bytes(b"broken")
        run(cmd, False, "invalid input size")
        raw.write_bytes(struct.pack("<qq", -2**63, -2**63))
        run(cmd, False, "energy too large")
        print("Passed", len(examples), "full comparisons, off-knot overlaps,"
              " one-sided peak control, seven tamper tests and three bad inputs.")


if __name__ == "__main__":
    main()
