# A one-frequency transfer for the signed third autocorrelation constant

**Candidate.** In [Tao's problem 1d](https://teorth.github.io/optimizationproblems/constants/1d.html), with real functions and the absolute value inside the maximum, we obtain

$$
 C_{1d}\ \ge\ M=\frac{180000000}{134999999}
   =\frac43+\frac{4}{404999997}.
$$

This is about $9.466\cdot10^{-9}$ above the [Arifuddin candidate](https://github.com/Foundation-0/math0/blob/12e5513ee9a4fd8968d5efa8c1ee04ef934fde63/studies/extremal-optimization-records-wave3/proof.md) of $10^{12}/749999999769$. The margin over $4/3$ increases by a factor of about 24.05.

**Dependency.** This is an unrefereed extension of [Tejasvi Singh Tomar, Theorem 1.3, Section 6 and Appendix B](https://hexagonmath.org/pdf/2611.00395v1). We rely on the reported validation and geometry of Tomar's nested certificate with 2,048 parts. The numerical lower bound $4/3$ by itself would be insufficient. In particular, we take the common tiles and tube tolerance, absence of pinned values and the stated primary arc widths for all N arcs as inputs from the v13 construction. We authenticated part 000 and the header. We have not rerun all the parts. Our [short Lean proof of $68/59$](../lean/LOWER.md) does not prove this stronger result.

[Lean checks of the analytical estimates](LEAN.md) cover the local replacement, mass bounds and primary localization. The complete transfer argument below is a written proof with an external input.

## Reproduce the finite checks

Run `python3 -I verify.py` in this directory. Only Python's standard library is needed. [verify.py](verify.py) checks all 256 arc intervals, ten rectangles crossed with twelve bands, the arithmetic allowances and nine negative controls. It uses integers and rational numbers throughout. The mathematical argument below explains the reduction to these tests.

To compare [header.json](header.json) with the source, run `python3 -I verify.py cert_t25_sub_000.json.gz`. The member comes from `one_sided_tau1_4_parts.tar` in [Zenodo 23715661, version 13](https://doi.org/10.5281/zenodo.23715661). The following bounded range request retrieves just this member from that version. It requires a server supporting byte ranges. The script checks the size and SHA-256 before decompressing the header.

```sh
curl -fL --max-filesize 26666277 --range 188928-26855204 \
  https://zenodo.org/api/records/23715661/files/one_sided_tau1_4_parts.tar/content \
  -o cert_t25_sub_000.json.gz
python3 -I verify.py cert_t25_sub_000.json.gz
```

The [published manifest](https://github.com/tejasvi/autocorrelation-lower-bounds/blob/bfabb085b8c4725d2f3f1002341bdeb592cf8979/signed/nested/PARTS_SHA256SUMS) and the tar archive's first member agree. Part 000 has SHA-256 `fcab49afcbbfce900a814dd97828755bf3546645740d0d251f37f5171f79e30b`. The header reproduces Tomar's data under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), with `arcs` removed and indentation added.

## 1. Why matching only one frequency suffices

Let $I=[-1/2,1/2]$, $K_p(t)=e^{-2\pi i p t}$, $S(p)=\int_I K_p(t)\,dt$ and $G_\mu=S-\widehat\mu$. Write

$$
  \tau=\frac14,\quad\delta=\frac1{180000000},\quad
  \beta=1-\frac1M=\tau+\delta,\quad\epsilon=10^{-6}.
$$

Suppose $f$ is real, integrable, supported in $[-1/4,1/4]$, with nonzero integral. Normalize the integral to one. If $g=f*f$ satisfies $|g|\le M$ almost everywhere, define $d\omega=(1-g/M)\,dt$ on $I$. This measure has mass $\beta$ and density between zero and two. Also $G_\omega=\widehat f^{\,2}/M$ by the convolution identity. These functions are entire by compact support.

On the circle $T_1$ of center $21/20$ and radius $3/5$, $S$ has winding one. Its only enclosed zero is the simple zero at 1. The homotopy from $S$ to $G_\omega$ meets zero on the circle since a square has even winding when nonvanishing there. Thus for some $z\in T_1$,

$$
  \widehat\omega(z)=\sigma S(z),\qquad \sigma\ge1.
$$

[Will Kirschenman](https://github.com/willk30/optimization-certificates/blob/c1ead4cfdde623a57d3a60f8b8abe56337095927/c1d-lower/PROOF.md), [Tiruviluamala](https://github.com/theslyprofessor/opt-certs-2026-12/tree/60e0f649326471dcabdcb41126161139123e6f12/C_1d_v1) and [Arifuddin](https://github.com/Foundation-0/math0/blob/12e5513ee9a4fd8968d5efa8c1ee04ef934fde63/studies/extremal-optimization-records-wave3/proof.md) use two-frequency replacement to transfer Tomar's certificate. Here the density cap leaves slack in Tomar's **first localization radius**. This permits a different replacement at each stage, preserving just one complex frequency exactly.

Let $T$ be the union of Tomar's auxiliary ellipse boundaries in the header. We will prove two facts about positive measures on $I$.

* There is a measure $\nu_0$ of mass $\tau$ with $\widehat\nu_0(z)=\widehat\omega(z)$.
* For each $p\in T$ there is a measure $\nu_p$ of mass $\tau$ with $\widehat\nu_p(p)=\widehat\omega(p)$ and
$$
 |\widehat\nu_p(w)-\widehat\omega(w)|<\epsilon
 \qquad(w\in T\cup T_1).
$$

First, $\nu_0$ rules out a type E arc at $z$. An E separation precludes a crossing for any positive measure of mass at most $\tau$. Hence choose a type N arc containing $z$. These are the type H arcs in the paper. There are no pinned values. Use the notation $z_c,d,Y,L,m_S$ of Lemma 6.5. In particular $|z-z_c|\le d$, $|S(z)|\ge m_S$ and $|S(z)-S(z_c)|\le Ld$. We have $\sigma\le\tau e^{\pi Y}/m_S$ by $\nu_0$.

Here the actual width of the primary arc matters. The [v13 construction record](https://github.com/tejasvi/autocorrelation-lower-bounds/blob/bfabb085b8c4725d2f3f1002341bdeb592cf8979/signed/nested/search/RUNS.md) and [assembly](https://github.com/tejasvi/autocorrelation-lower-bounds/blob/bfabb085b8c4725d2f3f1002341bdeb592cf8979/signed/nested/search/assembly/stream_assemble.py) give parameter length $1/4096$ for the N arcs. Half the endpoint distance gives $d\ge(3/5)\sin(\pi/4096)>1/4000$.

Among densities between zero and two of mass $\beta$, placing the density two in the two end intervals of length $\beta/4$ maximizes the integral of $|t|$. This follows by comparing with the constant cutoff $1/2-\beta/4$. Therefore

$$
 \int_I |t|\,d\omega(t)\le\beta/2-\beta^2/8.
$$

Integrating the derivative of $K$ along the segment from $z$ to $z_c$ gives, for **every** $\nu_p$,

$$
\begin{aligned}
 |\widehat\nu_p(z_c)-\sigma S(z_c)|
 &\le \epsilon+d\left[\pi e^{\pi Y}(\beta-\beta^2/4)+
        (\tau e^{\pi Y}/m_S)L\right]\\
 &<d\left[\pi e^{\pi Y}\tau+(\tau e^{\pi Y}/m_S)L\right]=r_\tau.
\end{aligned}
$$

Indeed $\tau-\beta+\beta^2/4>3/200$ and $3(3/200)/4000>10^{-6}$. This is the radius used in Lemma 6.5 and in [the v13 checker, `r1_bound`](https://github.com/tejasvi/autocorrelation-lower-bounds/blob/bfabb085b8c4725d2f3f1002341bdeb592cf8979/signed/nested/check_nested.py). Larger node thresholds give at least this radius.

We now follow Definitions 6.6 and 6.11 and Lemmas 6.9 and 6.10 of the paper. At each node retain the actual previous crossing locations of $\omega$ and their multipliers. At an arc split choose a half containing the retained location. All the $\nu_p$ belong to the node set, since the root condition was just proved and every earlier exact crossing of $\omega$ costs less than $\epsilon$ for each $\nu_p$. This rules out an empty node.

At a witness with representative $\eta$, $G_\eta$ is nonzero and has odd winding on its tile. Deform it to $G_\omega$. For some point $p$ on the tile we have $G_\omega(p)=-\kappa G_\eta(p)$ with $\kappa\ge0$, allowing a boundary zero. Since $G_{\nu_p}(p)=G_\omega(p)$, the measure $(\nu_p+\kappa\eta)/(1+\kappa)$ in the convex hull of the node set has $G(p)=0$. Thus no separated arc can contain $p$. Pass to a child covering $p$ and record the exact equality for $\omega$. This gives the new tube condition for every replacement, with the full tolerance again. Such a descent in the finite tree is impossible. This proves the candidate once the two replacement facts are established.

## 2. Compressing one frequency to one atom

Fix $p$ and put $\lambda=-2\pi i p=A-iB$ where $B>0$. Work on an interval of length at most $h=9/400$ on which $|A|h\le1/6$ and $Bh\le1$. Let $\mu$ be the restricted measure of mass $m>0$. There is a point $c$ in the interval such that

$$
 \int e^{A(t-c)}\sin(B(t-c))\,d\mu(t)=0.
$$

The integrand has opposite weak signs at the two choices of endpoint for $c$, so continuity suffices. The corresponding cosine integral is positive. Denote it by $m'$. Then the atom $m'\delta_c$ matches the $\lambda$ moment exactly.

For a complex exponent $\xi$, interpolate $e^{\xi t}$ by a combination of $e^{\lambda t},e^{\bar\lambda t}$ having the same value and derivative at $c$. The residual is

$$
 R_\xi(t)=(\xi-\lambda)(\xi-\bar\lambda)
 \int_c^t e^{A(t-u)}\frac{\sin(B(t-u))}{B}e^{\xi u}\,du .
$$

This follows by applying $(D-\lambda)(D-\bar\lambda)$ and checking the two zero initial data. The oriented integral has a nonnegative weight in either direction, as $B|t-u|\le1$. The two interpolating moments are preserved, so the original moment minus the new one is exactly $\int R_\xi\,d\mu$.

At $\xi=0$, using $e^{A(t-u)}\ge5/6$ and $\sin x/x\ge5/6$ for $|x|\le1$,

$$
 R_0(t)\ge\frac{25}{72}|\lambda|^2(t-c)^2.
$$

The second moment about $c$ is at least $m^3/48$, by comparing with density two on $[c-m/4,c+m/4]$ on the whole real line. In this comparison the difference of densities has the same weak sign as $(t-c)^2-(m/4)^2$. Thus the saved mass $m-m'$ is positive. On a union of $n$ such cells of total mass at least $m_*$, summing and using convexity gives savings at least

$$
 \frac{25}{72}\frac{|\lambda|^2 m_*^3}{48n^2}.
$$

Empty cells require no operation. Leave the rest of $I$ unchanged. If the total saving is $D\ge\delta$, mix the result with the original measure using weight $\delta/D$ on the result. This removes exactly $\delta$ and preserves the chosen complex moment.

For the primary frequency $p=z$, take 50 equal cells covering $I$. Here $|\lambda|\ge2.7$, $m_*\ge1/4$. The saving is at least $27/81920000>\delta$. This gives $\nu_0$.

For $p\in T$, use 32 equal cells on $[-9/25,9/25]$. Section 3 below shows that this interval has mass at least $1/50$. The tile data give $1.77\le\Re p\le7.02$ and $|\Im p|\le1.153$. Thus $|\lambda|\ge11$ and both cell constraints hold. The saving is at least $121/17694720000>\delta$.

To control other frequencies $w$, set $\xi=-2\pi i w$. Comparing the nonnegative integration weights for $R_\xi$ and $R_0$ gives

$$
 |R_\xi(t)|\le
 \frac{|w-p||w+\bar p|}{|p|^2}\exp\left(2\pi(9/25)|\Im w|\right)R_0(t).
$$

This holds on all modified cells for $p\in T$. By Section 4 the factor is strictly below 180. After mixing, the total error is less than $180\delta=\epsilon$, as required.

## 3. A central mass forced by the first crossing

By reflection it suffices to consider $\Im z\ge0$. Reflection conjugates the Fourier value at the conjugate frequency and preserves the central mass. Use the two parametrizations

$$
 z(s)=\frac{21}{20}\pm\frac35\frac{1-s^2}{1+s^2}
          +i\frac65\frac{s}{1+s^2},\quad 0\le s\le1 .
$$

Suppose the mass on $[-9/25,9/25]$ is at most $1/50$. We find a real projection $F(s,t)=\Re((a+ib)K_{z(s)}(t))/10$ with $|a|+|b|=10$, for which the Lebesgue integral exceeds both zero and the integral against every such measure. This contradicts the crossing with $\sigma\ge1$.

The table in `direction` chooses one pair of integers for both ends of each of the 128 equal subintervals on each branch. For $t$ use the grid of 400 equal cells of $I$, including both boundaries of the central interval. Interpolate linearly in each variable. The bounds $|K|\le7$, $|z|\le1.65$, $|z'|\le1.2$, $|z''|\le2.4$ give second derivative bounds of 800 in $t$ and 160 in $s$. The two interpolation errors add, each at most the second derivative bound times the squared cell length divided by eight.

Each spatial cell contributes two endpoint values. The piecewise linear Lebesgue integral gives each value weight $1/800$. For the density bounded by two each weight is at most $1/400$. The total mass in the central cells is at most $8/400$. Keep only their eight highest scores, combine them with the outside scores, pad with 100 zeros and take the largest 100. Their sum divided by 400 bounds every fractional allocation of mass at most $1/4$ obeying the central cap. Discarding excess mass $\delta$ costs at most $7\delta$. The zero padding makes this upper bound nonnegative. For a fixed measure, the endpoint comparisons extend to the whole interpolated arc by linearity.

Grid values are evaluated by the degree-26 exponential series at $\pi_0=314159265/10^8$. The script checks $\pi_0<\pi<\pi_0+10^{-8}$ using Machin's formula with alternating arctangent sums. The complex argument has modulus less than 5.2. All polynomial operations are exact integers after clearing denominators. Rounding each final component down to a multiple of $10^{-8}$, the projected error is below

$$
 (7\cdot1.65+1)10^{-8}+2(5.2)^{27}/27! <10^{-6}.
$$

This uses the mean value bound along the segment in the parameter $\pi$ and the geometric bound on the exponential tail. The complete allowance is

$$
 (1+\beta)\left(100/400^2+20/128^2+10^{-6}\right)+7\delta .
$$

All 256 subintervals pass with slack above $0.00326978$ after subtracting the allowance.

## 4. Bounding the error at earlier frequencies

Write $p=a+ib$, $u=|\Re w|$, $v=|\Im w|$, $q=1/|p|^2$. The square of the distance ratio in Section 2 is bounded by

$$
 \left(1+(u^2+v^2+2v|b|)q\right)^2-4u^2q+4u^2 b^2q^2 .
$$

Indeed the product of squared distances is $(u^2+(\Im w-b)^2+a^2)^2-4u^2a^2$. For each band $j/10\le|b|\le(j+1)/10$, use the upper endpoint for $|b|$ and $0\le q\le(1.77^2+(j/10)^2)^{-1}$. Use an upper bound for $v$. The resulting expression is separately convex in $u^2$ and $q$, so the corners suffice.

The rectangles with upper corners $(7.02,1)$ and $(5.30,1.078)$ cover $T_1$ and all tiles except the two T7b ellipses. For T7b divide the normalized horizontal displacement from its center to the right edge into eight equal steps, using the upper horizontal extent and the largest vertical extent on each step. These bounds also cover points to the left of center. The script checks the rounded rectangles by squaring. It bounds each exponential by its Taylor sum through degree 16 plus twice the next term, valid here for arguments between 0 and 4. All 120 squared factors are below $31785<180^2$.

## Provenance

The starting points are Tomar's [nested certificate format](https://github.com/tejasvi/autocorrelation-lower-bounds/blob/bfabb085b8c4725d2f3f1002341bdeb592cf8979/signed/nested/FORMAT_NESTED.md), the replacement approach described in Section 1 and Arifuddin's use of a first-crossing mass window. The localization slack, the single-frequency compression, the transfer with the stated constants and the finite checks here were developed with OpenAI Codex (GPT-6.3 Astra) at the account holder's request. No human review is claimed.
