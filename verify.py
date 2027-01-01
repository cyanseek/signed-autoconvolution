#!/usr/bin/env python3
"""Rebuild and verify the signed step witness using exact integer arithmetic."""
import argparse
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile
import urllib.request

HERE = Path(__file__).resolve().parent
COMMIT = "ecea4f5bcae6ea2e6465f82987ab4fb96da6aaef"
URL = ("https://raw.githubusercontent.com/Jallocates/autoconvolution-lean-records/"
       + COMMIT + "/1d/c1d_live_dec26_13107200.i64le.gz")
SOURCE_GZ = "c9ba090e855289bf03124c679bd1a215ec5516919f8061381e26bcd1366b644f"
SOURCE_RAW = "158041e13bcf83259840041f61e88de82ff7662eb6e0b29eac3c124e3eddc046"
WITNESS_RAW = "8c4efcc0707fa75e7e2d2b204b56e3dc1cfdbe820fffeb6e08b44ff7be5dbce7"
SOURCE_BOUND = Fraction(45845852894935374305361051811973857280,
                        31589517376757751351352819919408656881)
CLAIM = Fraction(18338341157974129131866728620629924249600,
                 12635806950703098094294178781836968439721)
N = 13107200
EXPECTED = {
    "n": N, "knots": 2*N-1, "sum": 224818210567588123878,
    "energy": 63994021138728150917010334304964172,
    "absmax": 2798208794856892262552906588841236,
    "index": 7627511, "multiplicity": 1,
    "second": 2798208794856892262148563374516603,
    "max": 2798208794856892262552906588841236, "argmax": 7627511,
    "min": -2798208794856892260593909415934573, "argmin": 7183434,
}


def require(test, reason):
    if not test:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def patch(data):
    require(len(data) == 8*N and sha(data) == SOURCE_RAW, "bad source bytes")
    data = bytearray(data)
    last, count = -1, 0
    for line in (HERE / "changes.txt").read_text(encoding="ascii").splitlines():
        i, delta = map(int, line.split())
        require(last < i < N and delta != 0, "invalid edit")
        x, = struct.unpack_from("<q", data, i*8)
        struct.pack_into("<q", data, i*8, x+delta)
        last = i
        count += 1
    require(count == 1899, "unexpected edit count")
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--source", type=Path, help="local copy of Pan's gzip file")
    group.add_argument("--witness", type=Path, help="local patched i64le or i64le.gz")
    parser.add_argument("--checker", type=Path, default=HERE / "signed_square")
    parser.add_argument("--ntt", type=Path, help="also certify all knots modulo four primes")
    parser.add_argument("--export", type=Path, help="save verified gzip here")
    args = parser.parse_args()
    if args.witness:
        data = args.witness.read_bytes()
        if data.startswith(b"\x1f\x8b"):
            data = gzip.decompress(data)
    else:
        if args.source:
            src = args.source.read_bytes()
        else:
            with urllib.request.urlopen(URL, timeout=120) as response:
                src = response.read(91_000_000)
        require(sha(src) == SOURCE_GZ, "bad source gzip SHA-256")
        data = patch(gzip.decompress(src))
        del src
    require(len(data) == 8*N and sha(data) == WITNESS_RAW, "bad witness SHA-256")
    with tempfile.TemporaryDirectory() as td:
        raw, knots = Path(td) / "a", Path(td) / "c"
        raw.write_bytes(data)
        cmd = [args.checker.resolve(), raw]
        if args.ntt:
            cmd.append(knots)
        stats = json.loads(subprocess.check_output(cmd))
        print(json.dumps(stats), flush=True)
        require(stats == EXPECTED, "recomputed statistics differ")
        if args.ntt:
            subprocess.run([args.ntt.resolve(), raw, knots], check=True)
    q = Fraction(2*N*stats["absmax"], stats["sum"]**2)
    require(q == CLAIM and q < SOURCE_BOUND, "rational comparison failed")
    require(q < Fraction("1.451299567136369013"), "upper decimal failed")
    print("witness SHA-256", sha(data))
    print("exact upper bound", q)
    print("exact improvement over Pan", SOURCE_BOUND-q)
    if args.export:
        with args.export.open("xb") as out:
            with gzip.GzipFile(filename="", fileobj=out, mode="wb", mtime=0,
                               compresslevel=6) as gz:
                gz.write(data)
        print("gzip SHA-256", sha(args.export.read_bytes()))


if __name__ == "__main__":
    main()
