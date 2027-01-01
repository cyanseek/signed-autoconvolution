#!/usr/bin/env python3
"""Reconstruct SignedPatch and replay it against the Leaps in Bounds statement."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
WITNESS = "d2634e40b56c6897e84a3af11242a045d6fdaf000bf78873d8a716d7a9236557"
UPPER = "157c722d32e4439a5be58469699d20734fe2ceefe3f9e9415c0937ef5eeb71a4"
CHECKER = "671b5b0594e0d254be960607d185eff8048f878e5aa616d1b549fec0649978dd"
P = 18338341157974129131866728620629924249600
Q = 12635806950703098094294178781836968439721


def require(test, detail):
    if not test:
        raise RuntimeError(detail)


def source_digest(p):
    return sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def generate(work, witness):
    dest = work / "a.gz"
    shutil.copyfile(witness, dest)
    require(sha256(dest.read_bytes()).hexdigest() == WITNESS, "incorrect gzip")
    command = [sys.executable, "-B", ROOT / "gen_c1d_block_cert.py",
               "--witness", dest, "--project", work,
               "--module", "SignedPatch", "--p", str(P), "--q", str(Q)]
    entry = json.loads(subprocess.check_output(command, cwd=work))
    meta = entry.pop("meta")
    require([entry] == json.loads((ROOT / "check.json").read_bytes()),
            "unexpected theorem or statement")
    top = Path("LeapsInBounds/Proofs/SignedPatch.lean")
    require(source_digest(work / top) == source_digest(ROOT / top) == UPPER,
            "top theorem does not match the checked text")
    require(source_digest(ROOT / "check_lean.lean") == CHECKER,
            "Leaps checker does not match")
    require(meta["N"] == 13107200 and meta["K"] == 8 and meta["b"] == 136,
            "unexpected block dimensions")
    for name in ["Statements", "Proofs/StepCert"]:
        target = work / "LeapsInBounds" / name
        target.mkdir(parents=True, exist_ok=True)
        for f in (ROOT / "LeapsInBounds" / name).glob("*.lean"):
            shutil.copyfile(f, target / f.name)
    print("Generated", meta, flush=True)


def replay(work, parts):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(work)]+[
        str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p])
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, env=env, text=True)
    require("version 4.36.0," in version, "Lean 4.36.0 required")
    print(version.strip(), flush=True)

    def build(module):
        name = "LeapsInBounds/" + module
        subprocess.run(["lean", "-j1", "-o", name+".olean", name+".lean"],
                       cwd=work, env=env, check=True)

    build("Statements/Radical")
    build("Statements/Autocorrelation")
    for source in ["Kronecker", "AutoconvBridge", "SignedAutoconvBridge", "BlockSignedAutoconv"]:
        build("Proofs/StepCert/" + source)
    prefix = "Proofs/SignedPatch/"
    build(prefix+"Params")
    with ThreadPoolExecutor(parts) as pool:
        list(pool.map(build, [prefix+f"B{i}P{j}" for i in range(8) for j in range(8)]))
    print("All 64 data modules built", flush=True)
    for i in range(8):
        build(prefix+f"B{i}")
    build(prefix+"Blocks")
    for t in range(16):
        build(prefix+f"Out{t:02d}")
        print("Output block", t, "checked", flush=True)
    build("Proofs/SignedPatch")
    result = subprocess.check_output(
        ["lean", "-j1", "--run", ROOT/"check_lean.lean", ROOT/"check.json"],
        cwd=work, env=env, text=True)
    print(result, end="")
    require(json.loads(result) == {}, "kernel replay failed")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--witness", type=Path, default=ROOT.parent/"c1d.i64le.gz")
    ap.add_argument("--parts", type=int, choices=range(1, 5), default=1,
                    help="parallelism for the 64 data modules only")
    ap.add_argument("--generate-only", action="store_true")
    ap.add_argument("--keep", type=Path, help="new directory in which to retain generated files")
    args = ap.parse_args()

    def run(d):
        generate(d, args.witness)
        if not args.generate_only:
            replay(d, args.parts)

    if args.keep:
        d = args.keep.resolve()
        d.mkdir()
        run(d)
    else:
        with tempfile.TemporaryDirectory(prefix="signed-patch-", dir=ROOT) as tmp:
            run(Path(tmp))


if __name__ == "__main__":
    main()
