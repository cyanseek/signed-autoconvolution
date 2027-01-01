#!/usr/bin/env python3
"""Generate block-decomposed (K=8, L=1,638,400) pure-kernel Lean 4 formalization for
13,107,200-step `signed-autoconvolution-supremum` (C1d) witness staying below Lean 4's
default `LEAN_NAT_MAX_SIZE` (2^29 bits), using zero-List `Nat.add`/`Nat.shiftLeft`
balanced binary trees for <0.2s per-part kernel reduction.
"""
import argparse, gzip, hashlib, json, pathlib, struct, time
from fractions import Fraction


def make_nat_tree(names: list[str], width_bits: int) -> str:
    if len(names) == 1:
        return names[0]
    m = len(names) // 2
    left = make_nat_tree(names[:m], width_bits)
    right = make_nat_tree(names[m:], width_bits)
    return f"(Nat.add {left} (Nat.shiftLeft {right} {width_bits * m}))"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--witness", type=pathlib.Path, required=True)
    ap.add_argument("--project", type=pathlib.Path, required=True)
    ap.add_argument("--module", default="SignedAutoconv13107200")
    ap.add_argument("--p", type=int, required=True)
    ap.add_argument("--q", type=int, required=True)
    args = ap.parse_args()

    t0 = time.time()
    raw = gzip.open(args.witness, "rb").read() if args.witness.name.endswith(".gz") else args.witness.read_bytes()
    N = len(raw) // 8
    vals = struct.unpack(f"<{N}q", raw)
    S = sum(vals)
    if S < 0:
        vals = tuple(-x for x in vals)
        S = -S
    off = max(0, -min(vals))
    xs = [v + off for v in vals]
    xmax = max(xs)
    SX_total = sum(xs)
    assert SX_total - N * off == S

    num = args.p * S * S
    den = 2 * N * args.q
    assert num % den == 0, "Expected exact ratio p/q = 2*N*M / S^2"
    M = num // den

    K = 8
    assert N % K == 0
    L = N // K
    parts_per_block = 8
    part_len = L // parts_per_block  # 204,800
    cs = 64                          # 3,200 chunks per part (2,176 hex chars each)
    assert part_len % cs == 0
    chunks_per_part = part_len // cs  # 3,200

    req_half = max(xmax, N * (xmax * xmax + off * off) + M, 2 * N * (xmax * off) + M)
    b = max(8, req_half.bit_length() + 1, (L * xmax + 1).bit_length())
    b = ((b + 7) // 8) * 8
    assert xmax < (1 << (b - 1))
    assert L * xmax < (1 << b) - 1
    assert N * (xmax * xmax + off * off) + M < (1 << (b - 1))
    assert 2 * N * (xmax * off) + M < (1 << (b - 1))
    assert 2 * L * b < (1 << 29)
    fuelL = L.bit_length() + 1

    slot_bytes = b // 8
    assert xmax < (1 << 64)
    zpad = b"\x00" * (slot_bytes - 8)
    pack64 = struct.Struct("<Q").pack

    def pack_chunk_hex(arr):
        bs = b"".join(pack64(v) + zpad for v in arr)
        return hex(int.from_bytes(bs, "little"))

    mod = args.module
    mod_dir = args.project / "LeapsInBounds" / "Proofs" / mod
    mod_dir.mkdir(parents=True, exist_ok=True)
    sha = hashlib.sha256(args.witness.read_bytes()).hexdigest()[:16]

    SX_blocks = [sum(xs[r * L : (r + 1) * L]) for r in range(K)]
    assert sum(SX_blocks) == SX_total

    # Write Params.lean
    params_lines = [
        "module",
        "",
        "public import LeapsInBounds.Proofs.StepCert.Kronecker",
        "",
        "@[expose] public section",
        f"namespace LeapsInBounds.Proofs.{mod}",
        f"def K : ℕ := {K}",
        f"def L : ℕ := {L}",
        f"def b : ℕ := {b}",
        f"def fuelL : ℕ := {fuelL}",
        f"def xmax : ℕ := {xmax}",
        f"def off : ℕ := {off}",
        f"def M : ℕ := {M}",
        f"def p : ℕ := {args.p}",
        f"def q : ℕ := {args.q}",
    ]
    for r, sxr in enumerate(SX_blocks):
        params_lines.append(f"def SX{r} : ℕ := {sxr}")
    params_lines += [
        "def SX : ℕ → ℕ",
    ] + [f"  | {r} => SX{r}" for r in range(K)] + [
        "  | _ => 0",
        f"end LeapsInBounds.Proofs.{mod}",
        "",
    ]
    (mod_dir / "Params.lean").write_text("\n".join(params_lines), encoding="utf-8")

    # Write 64 zero-List part modules B{r}P{j}.lean and 8 block modules B{r}.lean
    for r in range(K):
        b_start = r * L
        for j in range(parts_per_block):
            p_start = b_start + j * part_len
            lits = [
                pack_chunk_hex(xs[p_start + i * cs : p_start + (i + 1) * cs])
                for i in range(chunks_per_part)
            ]
            lines = [
                "module",
                "",
                "@[expose] public section",
                f"namespace LeapsInBounds.Proofs.{mod}.B{r}P{j}",
                "",
            ]
            # Level 1: 200 defs of 16 chunks each (200 * 16 = 3200)
            gsize = 16
            gnames = []
            for g in range(0, chunks_per_part, gsize):
                sub = lits[g : g + gsize]
                gn = f"g{g // gsize}"
                gnames.append(gn)
                lines.append(f"noncomputable def {gn} : Nat := {make_nat_tree(sub, b * cs)}")
            # Level 2: group into blocks of 16 -> 13 supergroups
            step = b * cs * gsize
            snames = []
            for s in range(0, len(gnames), 16):
                sub = gnames[s : s + 16]
                sn = f"s{s // 16}"
                snames.append(sn)
                lines.append(f"noncomputable def {sn} : Nat := {make_nat_tree(sub, step)}")
            # Level 3: combine supergroups (non-uniform last group handled cleanly by exact offsets!)
            # Note: s0..s11 each have 16*16=256 chunks, s12 has 8*16=128 chunks!
            # Build exact offset tree cleanly:
            def combine_with_widths(items):
                if len(items) == 1:
                    return items[0]
                m = len(items) // 2
                le, lw = combine_with_widths(items[:m])
                re, rw = combine_with_widths(items[m:])
                return f"(Nat.add {le} (Nat.shiftLeft {re} {lw}))", lw + rw

            s_items = []
            for s in range(0, len(gnames), 16):
                cnt = min(16, len(gnames) - s)
                s_items.append((f"s{s // 16}", cnt * step))
            part_expr, total_w = combine_with_widths(s_items)
            assert total_w == b * part_len
            lines.append(f"noncomputable def part : Nat := {part_expr}")
            lines += [f"end LeapsInBounds.Proofs.{mod}.B{r}P{j}", ""]
            (mod_dir / f"B{r}P{j}.lean").write_text("\n".join(lines), encoding="utf-8")

        part_names = [f"B{r}P{j}.part" for j in range(parts_per_block)]
        blines = [
            "module",
            "",
            "public import LeapsInBounds.Proofs.StepCert.BlockSignedAutoconv",
            f"public import LeapsInBounds.Proofs.{mod}.Params",
        ] + [f"public import LeapsInBounds.Proofs.{mod}.B{r}P{j}" for j in range(parts_per_block)] + [
            "",
            "@[expose] public section",
            f"namespace LeapsInBounds.Proofs.{mod}.B{r}",
            "open LeapsInBounds.Proofs.StepCert",
            f"open LeapsInBounds.Proofs.{mod}",
            "",
            f"noncomputable def X : ℕ := {make_nat_tree(part_names, b * part_len)}",
            "",
            f"theorem hIn : checkInBlock b fuelL L xmax SX{r} X = true := by decide +kernel",
            "",
            f"end LeapsInBounds.Proofs.{mod}.B{r}",
            "",
        ]
        (mod_dir / f"B{r}.lean").write_text("\n".join(blines), encoding="utf-8")

    # Write Blocks.lean
    blk_lines = [
        "module",
        "",
        "public import LeapsInBounds.Proofs.StepCert.BlockSignedAutoconv",
        f"public import LeapsInBounds.Proofs.{mod}.Params",
    ] + [f"public import LeapsInBounds.Proofs.{mod}.B{r}" for r in range(K)] + [
        "",
        "@[expose] public section",
        f"namespace LeapsInBounds.Proofs.{mod}",
        "open LeapsInBounds.Proofs.StepCert",
        "",
        "noncomputable def X : ℕ → ℕ",
    ] + [f"  | {r} => B{r}.X" for r in range(K)] + [
        "  | _ => 0",
        "",
        "theorem hIn_all : ∀ r < K, checkInBlock b fuelL L xmax (SX r) (X r) = true := by",
        "  intro r hr",
        f"  have hrK : r < {K} := hr",
        "  match r with",
    ] + [f"  | {r} => exact B{r}.hIn" for r in range(K)] + [
        f"  | _ + {K} => omega",
        "",
        f"end LeapsInBounds.Proofs.{mod}",
        "",
    ]
    (mod_dir / "Blocks.lean").write_text("\n".join(blk_lines), encoding="utf-8")

    # Write 16 output-block check modules Out00..Out15.lean
    for t in range(2 * K):
        olines = [
            "module",
            "",
            "public import LeapsInBounds.Proofs.StepCert.BlockSignedAutoconv",
            f"public import LeapsInBounds.Proofs.{mod}.Blocks",
            "",
            f"namespace LeapsInBounds.Proofs.{mod}.Out{t:02d}",
            "open LeapsInBounds.Proofs.StepCert",
            f"open LeapsInBounds.Proofs.{mod}",
            "",
            f"public theorem ok : checkOutBlock b fuelL L K off M X {t} = true := by decide +kernel",
            "",
            f"end LeapsInBounds.Proofs.{mod}.Out{t:02d}",
            "",
        ]
        (mod_dir / f"Out{t:02d}.lean").write_text("\n".join(olines), encoding="utf-8")

    # Write top-level proof module
    ratio = Fraction(args.p, args.q)
    main_lines = [
        "module",
        "",
        "public import LeapsInBounds.Statements.Autocorrelation",
        "import LeapsInBounds.Proofs.StepCert.BlockSignedAutoconv",
        f"import LeapsInBounds.Proofs.{mod}.Blocks",
    ] + [f"import LeapsInBounds.Proofs.{mod}.Out{t:02d}" for t in range(2 * K)] + [
        "",
        "/-!",
        f"# Formal Upper Bound for `signed-autoconvolution-supremum` (`N = {N:,}`)",
        "",
        f"Source: `{args.witness.name}` (sha256:{sha}...)",
        f"Proves `C_{{1d}} ≤ {args.p} / {args.q} ≈ {float(ratio):.16f}`",
        "using block-decomposed (K=8, L=1,638,400) pure-kernel O(1) guard-bit Kronecker verification",
        "(default `LEAN_NAT_MAX_SIZE`, zero `sorry`, zero `native_decide`; axioms `[propext, Classical.choice, Quot.sound]`).",
        "-/",
        "",
        f"namespace LeapsInBounds.Proofs.{mod}",
        "open LeapsInBounds.Proofs.StepCert",
        "",
        "private theorem h_params :",
        "    (2 ≤ b) ∧ (0 < K) ∧ (0 < L) ∧ (0 < q) ∧",
        "    (L < 2 ^ fuelL) ∧ (xmax < 2 ^ (b - 1)) ∧ (L * xmax < 2 ^ b - 1) ∧",
        "    (K * L * (xmax ^ 2 + off ^ 2) + M < 2 ^ (b - 1)) ∧",
        "    (2 * (K * L) * (xmax * off) + M < 2 ^ (b - 1)) ∧",
        "    (K * L * off < ∑ r ∈ Finset.range K, SX r) ∧",
        "    (2 * (K * L) * M * q ≤ p * (∑ r ∈ Finset.range K, SX r - K * L * off) ^ 2) := by",
        "  decide +kernel",
        "",
        "private theorem hOut_all : ∀ t < 2 * K, checkOutBlock b fuelL L K off M X t = true := by",
        "  intro t ht",
        f"  have ht2K : t < {2 * K} := ht",
        "  match t with",
    ] + [f"  | {t} => exact Out{t:02d}.ok" for t in range(2 * K)] + [
        f"  | _ + {2 * K} => omega",
        "",
        f"public theorem upper : LeapsInBounds.SignedAutoconvolutionSupremum.RadicalUpperBound [({args.p}, 1)] {args.q} := by",
        "  obtain ⟨hb, hK, hL, hq, hfL, hxmax, hLxmax, hpos, hneg, hS, hrat⟩ := h_params",
        "  exact block_signed_autoconv_radicalUpperBound X SX hb hK hL hq hfL hxmax hLxmax hpos hneg hS hrat hIn_all hOut_all",
        "",
        f"end LeapsInBounds.Proofs.{mod}",
        "",
    ]
    (args.project / "LeapsInBounds" / "Proofs" / f"{mod}.lean").write_text("\n".join(main_lines), encoding="utf-8")

    entry = {
        "id": f"signed-autoconvolution-supremum-{mod}",
        "statementModule": "LeapsInBounds.Statements.Autocorrelation",
        "statement": "LeapsInBounds.SignedAutoconvolutionSupremum.RadicalUpperBound",
        "args": [[[args.p, 1]], args.q],
        "proofModule": f"LeapsInBounds.Proofs.{mod}",
        "theorem": f"LeapsInBounds.Proofs.{mod}.upper",
        "meta": {"N": N, "K": K, "L": L, "b": b, "xmax": xmax, "off": off, "M": M, "S": S, "gen_s": round(time.time() - t0, 2)},
    }
    print(json.dumps(entry, indent=2))


if __name__ == "__main__":
    main()
