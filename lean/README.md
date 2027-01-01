# Lean proof of the upper bound

For the independent one-sided lower bound $111/92$, see [the finite harmonic test](HARMONICS.md).

`LeapsInBounds.Proofs.SignedPatch.upper` proves this precise Leaps in Bounds statement.

```lean
LeapsInBounds.SignedAutoconvolutionSupremum.RadicalUpperBound
  [(18338341157974129131866728620629924249600, 1)]
  12635806950703098094294178781836968439721
```

This is an existence theorem for an admissible signed function satisfying the two-sided bound. It does not assert optimality.

## Rebuild

Use Linux x86-64 with Lean 4.36.0, Mathlib v4.36.0 and Python 3.10 or later. From the repository root, with Lean and Lake available, run

```sh
cd lean
lake exe cache get
lake env python3 replay.py --parts 4
```

The first command after changing directory obtains Mathlib's compiled cache. The second reconstructs the modules, compiles them and replays the proof. Omit `--parts 4` for serial compilation. A full run needs substantial memory. The recorded kernel replay used 19,472,068 KiB peak RSS, so 32 GiB is a reasonable allowance. Temporary modules are removed when the command finishes. Use `--keep path-to-new-directory` to inspect them.

For a source-only check with Python and no network, run `python3 replay.py --generate-only` from this directory. The program verifies the SHA-256 of [the published heights](https://github.com/cyanseek/signed-autoconvolution/blob/1301dffbe177900fd814e78aefb81d583b6bc6f4/c1d.i64le.gz), uses the local alias `a.gz`, regenerates the top-level theorem and all of its proof data, and compares the theorem and statement arguments against the committed files. The generated Lean sources total about 449 MB. Only the small inputs and top-level theorem are tracked here.

## Verification result

On 1 January 2027 all 64 input data modules, eight input checks and sixteen output checks compiled, followed by [the theorem](LeapsInBounds/Proofs/SignedPatch.lean). The [upstream checker](https://github.com/daniel-munro/leaps-in-bounds/blob/7c96bcf6f46e820d05b8f51c9a97bb727fdd3ba6/scripts/check_lean.lean) returned `{}` in 317.65 seconds. It replays the declarations in the proof namespace, checks the statement independently and permits only `propext`, `Classical.choice` and `Quot.sound`. The run used the default Lean natural-number limit. See [the run data](result.json). This was an automated local verification. Independent replay is welcome.

## Method and credits

The signed input vector is shifted by 9,636,176,400,695,990 to encode nonnegative digits. A block holds 1,638,400 digits at 136 bits each. The proof checks their ranges and sums, separates signs in the convolution, and tests both inequalities using guard bits. Splitting the data keeps the packed products within Lean's kernel limit.

The [block generator and four StepCert modules](https://github.com/Jallocates/autoconvolution-lean-records/tree/ecea4f5bcae6ea2e6465f82987ab4fb96da6aaef/lean) are by Jason Pantano under [the original MIT license](../LICENSE-Pan). Only the generator's project-path default was removed. The statement files, Lake configuration and checker come from [Daniel Munro's Leaps in Bounds](https://github.com/daniel-munro/leaps-in-bounds/tree/7c96bcf6f46e820d05b8f51c9a97bb727fdd3ba6) under [its MIT license](LICENSE-Leaps). Line endings are normalized to LF. The computation used the same texts with CRLF in the two statement files and the checker.

The new input, proof instantiation, verification and documentation were prepared with OpenAI Codex (GPT-6.3 Astra) at the account holder's request. No human review is claimed.
