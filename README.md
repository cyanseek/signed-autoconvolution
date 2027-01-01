# A sparse improvement for the signed third autocorrelation constant

On 1 January 2027, a change to 1,899 of Jason Pantano's 13,107,200 integer heights gave the following upper bound for [Tao's $C_{1d}$](https://teorth.github.io/optimizationproblems/constants/1d.html).

$$
C_{1d} \le
\frac{18338341157974129131866728620629924249600}{12635806950703098094294178781836968439721}
< 1.451299567136369013.
$$

The improvement over [Pantano's witness](https://github.com/Jallocates/autoconvolution-lean-records/tree/ecea4f5bcae6ea2e6465f82987ab4fb96da6aaef/1d) is about $1.34855 \times 10^{-15}$. The optimal value remains open. This is a self-archived computational bound pending independent review.

[Lean upper proof and replay](lean/README.md) · [Kernel results](lean/result.json) · [GMP and NTT run log](replay-output.txt)

On the lower side, [a one-frequency transfer](transfer/) gives the candidate $180000000/134999999$. It relies on Tomar’s published nested certificate. Our exact checks cover the new finite inequalities and the header of part 000. Independent verification of all 2,048 parts is outside those checks.

Our [finite harmonic test](lean/HARMONICS.md) improves the earlier [short Lean bound of $68/59$](lean/LOWER.md) to $111/92$. It proves a strict one-sided inequality for every admissible input. This single-file proof uses no external certificate. Tomar’s $4/3$ remains stronger.

## Verify

Use Python 3.10 or later, a little-endian system, GCC with `__int128` and the GMP development package. Both checks use integers throughout. Allow about 600 MB of temporary storage and a few GB of RAM.

```sh
g++ -O3 -std=c++17 signed_square.cpp -lgmp -o signed_square
g++ -O3 -std=c++17 check_ntt.cpp -o check_ntt
python3 controls.py
python3 verify.py --witness c1d.i64le.gz --ntt ./check_ntt
```

The last command is offline. To reproduce the witness from its predecessor, run `python3 verify.py --ntt ./check_ntt` instead. This downloads [Pantano's original gzip](https://raw.githubusercontent.com/Jallocates/autoconvolution-lean-records/ecea4f5bcae6ea2e6465f82987ab4fb96da6aaef/1d/c1d_live_dec26_13107200.i64le.gz), checks both hashes, applies `changes.txt` and checks the resulting raw bytes. Pass `--source path/to/original.gz` to use a local copy. Add `--export rebuilt.gz` to save the verified heights. Different zlib versions can yield different compressed files with identical uncompressed bytes.

| File | SHA-256 |
| --- | --- |
| Pantano gzip | `c9ba090e855289bf03124c679bd1a215ec5516919f8061381e26bcd1366b644f` |
| Pantano raw | `158041e13bcf83259840041f61e88de82ff7662eb6e0b29eac3c124e3eddc046` |
| `c1d.i64le.gz` | `d2634e40b56c6897e84a3af11242a045d6fdaf000bf78873d8a716d7a9236557` |
| Patched raw | `8c4efcc0707fa75e7e2d2b204b56e3dc1cfdbe820fffeb6e08b44ff7be5dbce7` |

## Why this gives an upper bound

The raw data consist of $N=13{,}107{,}200$ successive signed 64-bit little-endian integers $a_i$ without a header. Write $S=\sum_i a_i$, $h=1/(2N)$ and extend $a_i$ by zero outside $0\le i<N$. On the $i$th cell of width $h$ from $-1/4$, set $f=a_i/(hS)$. Extend $f$ by zero elsewhere. The integral of $f$ is one.

Convolving two interval indicators gives a triangle of height $h$. All the triangle vertices lie on the same grid. The value of $f*f$ at $-1/2+(k+1)h$ is $2Nc_k/S^2$, with $c_k=\sum_i a_i a_{k-i}$. The two exterior vertices are zero. The convolution is affine between consecutive vertices, so the largest absolute value is $2N\max_k |c_k|/S^2$.

| Quantity | Exact value |
| --- | ---: |
| Sum $S$ | 224818210567588123878 |
| Maximum $c_k$ at $k=7627511$ | 2798208794856892262552906588841236 |
| Minimum $c_k$ at $k=7183434$ | −2798208794856892260593909415934573 |
| Multiplicity of the absolute maximum | 1 |
| $E=\sum_i a_i^2$ | 63994021138728150917010334304964172 |

Indices start at zero. The negative side matters. For heights $(3,-2)$ the knots are $(9,-12,4)$, and using only the positive maximum would report $36$ instead of $48$.

## Search and exact checks

The patch lists zero-based indices and signed increments. It has $\ell^1$ norm 29,174 and changes the sum by $-21{,}762$. The search used a first-order correction to the **normalized** peak. Let $b$ denote the original vector, $C=b*b$, $M=\max_k |C_k|$, $B=\sum_i b_i$, and $\sigma_k=\operatorname{sign}(C_k)$. For an edit vector $d$ the linearized excess of a near-extremal row, in unnormalized knot units, is

$$
|C_k|-M + 2\sum_j(\sigma_k b_{k-j}-M/B)d_j.
$$

The last term accounts for changing the mass. We swept rows with $M-|C_k|<7\cdot10^{18}$ in increasing order of slack. Whenever the excess was above $-2.6\cdot10^{18}$, we changed the single coefficient multiplying the left or right endpoint height, rounding the correction away from zero with a 1% margin on the target. The endpoint heights give large derivatives. Three passes changed coordinates. A fourth made no change. The search is heuristic. The bound uses the full quadratic convolution of the final vector.

1. **Packed square.** Cauchy–Schwarz gives $|c_k|\le E<2^{127}$. Pack the signed polynomial at radix $2^{128}$ and square it exactly in GMP. Each next signed block is its coefficient less a possible incoming borrow of one, still in the signed range. The checker restores that borrow, propagates the next one, checks the final carry and directly sums the extremal and boundary knots.
2. **Modular comparison.** A separate implementation checks every one of the 26,214,399 coefficients by length-$2^{25}$ zero-padded transforms over four prime fields. It checks primality, the order of each transform root, the coefficient bounds and the zero tail. The product of the primes exceeds $2E$, so matching all four residues proves equality over the integers. All comparisons passed.
3. **Controls.** Seven small vectors use direct sums and exact rational overlap lengths between knots. Each corrupted coefficient file must fail. Zero mass, malformed length and excessive energy must also fail.

## Attribution and review status

The starting heights are from [Jason Pantano, 27 December 2026](https://doi.org/10.5281/zenodo.25672440), distributed under [the original MIT license](LICENSE-Pan). Pantano refined [Peter Seelman's construction](https://github.com/Aspect5/teorth-certificates/tree/d8a4994157dad6bcf79aab190815129fef6f3cca/1d-signed-autoconvolution), which builds on the NW, Tir and Du rows in the [constant's history](https://teorth.github.io/optimizationproblems/constants/1d.html). The patch and the verification programs here were prepared with OpenAI Codex (GPT-6.3 Astra). Search, computation and writing were automated at the account holder's request. No human review of the new bound or independent third-party replay is claimed. The new upper bound passed a local replay with the Leaps in Bounds kernel checker. The Lean directory credits the prior formalization.
