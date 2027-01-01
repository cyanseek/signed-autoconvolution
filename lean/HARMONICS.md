# A finite harmonic test for signed autoconvolutions

Let $f$ be real, integrable, supported on $[-1/4,1/4]$, with integral one. We prove that **for some $t\in[-1/2,1/2]$**,

$$
(f*f)(t)>\frac{111}{92}=1.206521739\ldots .
$$

In particular this improves our [short Lean bound of $68/59$](LOWER.md) by $293/5428$ for the [signed problem](https://leapsinbounds.org/constants/signed-autoconvolution-supremum/). [Tomar's Theorem 1.3](https://hexagonmath.org/pdf/2611.00395v1) gives the stronger $4/3$ using a large computer-assisted proof. The point here is a single-file proof with no external certificate. It does not depend on Tomar's construction.

## Replay

From this `lean` directory with Lean 4.36.0 and Lake installed, run

```sh
lake exe cache get
lake build LeapsInBounds.Proofs.SignedHarmonics
lake env lean --run check_lean.lean check-harmonics.json
```

The expected final output is `{}`. No upper-bound witness or generated data files are needed. [SignedHarmonics.lean](LeapsInBounds/Proofs/SignedHarmonics.lean) contains two public theorems. `oneSided` gives the strict inequality above. `lower` specializes it to the [Leaps in Bounds statement](https://github.com/daniel-munro/leaps-in-bounds/blob/09a7de130bd54a19e5eb91fc6967d5f35ddcc28c/formal/LeapsInBounds/Statements/Autocorrelation.lean) with the absolute value. Both use only `propext`, `Classical.choice` and `Quot.sound`.

## Proof

**Use one nonnegative deficit for every frequency.** Suppose $g=f*f\le 111/92$ on $J=[-1/2,1/2]$. Then $D=111/92-g$ on $J$ has integral $19/92$. Write $F_j=\int e^{2\pi i j x}f(x)\,dx$ and $R_j=\Re F_j$. Since $g$ is supported on $J$, for each positive integer $j$,

$$
 F_j^2=-\int_J e^{2\pi ijt}D(t)\,dt,\qquad
 2R_j^2=|F_j^2|+\Re(F_j^2)\le
 L_j:=\int_J(1-\cos(2\pi jt))D(t)\,dt .
$$

The same $D$ controls every $R_j$. Keeping its dependence on $t$ until after summation will matter.

**Reconstruct the mass.** Set

$$
 \epsilon_N=\frac1{2N+1},\quad
 a_j=\epsilon_{j-1}-\epsilon_j,\quad
 B_N(x)=1-\sum_{j=1}^N a_j\cos(2jx),\quad
 C_N=B_N(\pi/2).
$$

A telescoping derivative identity gives

$$
 B_N'(x)\sin x-B_N(x)\cos x=-\epsilon_N\cos((2N+1)x).
$$

Thus $(u B_N(x)-\epsilon_N\cos x)/\sin x$ is nondecreasing on $(0,\pi)$ for $u=\pm1$. Compare at $\pi/2$ for both signs. Including the endpoints by direct evaluation yields

$$
 |B_N(x)-C_N\sin x|\le\epsilon_N\qquad(0\le x\le\pi).
$$

For odd $N\ge21$ we have $0<C_N\le C_{21}<11/7$, by alternating decreasing coefficients. Translate by $\pi/2$ to get

$$
 Q_N(x)=1-B_N(\pi/2+2\pi x)
       =\sum_{j=1}^N a_j(-1)^j\cos(4\pi jx).
$$

On the support of $f$, $|Q_N(x)+C_N\cos(2\pi x)-1|\le\epsilon_N$. Although $f$ may change sign, integration still gives

$$
 1-\epsilon_N\|f\|_1\le\int Q_N f+C_N R_1.
$$

**Use the same expansion without the translation.** Set $P_N(t)=B_N(|2\pi t|)-\epsilon_N$. The coefficients telescope, so $\int_J P_ND=\sum_{j=1}^N a_j L_{2j}$. Also $P_N(t)\le C_N\sin|2\pi t|$ on $J$.

For $b=7/20$ and $\lambda=133/156$, completing squares gives $4b(-1)^jR_{2j}\le 2b^2+L_{2j}$ and $4bR_1\le 2b^2/\lambda+\lambda L_1$. Summing yields

$$
 4b(1-\epsilon_N\|f\|_1)
 \le 2b^2(1+C_N/\lambda)
  +\int_J [P_N(t)+\lambda C_N(1-\cos(2\pi t))]D(t)\,dt .
$$

Since $156^2+133^2=205^2$, the bracket is at most $C_N(133+205)/156=(13/6)C_N$. Therefore the right-hand side is bounded by

$$
 2b^2\left(1+\frac{11}{7\lambda}\right)+
 \frac{13}{6}\cdot\frac{11}{7}\cdot\frac{19}{92}
 =4b-\frac{121}{458850}.
$$

Choose an odd $N\ge21$ so large that $\epsilon_N\|f\|_1<1/20000$. This contradicts the last two inequalities.

The proof and Lean implementation were developed with OpenAI Codex (GPT-6.3 Astra). No human review is claimed.
