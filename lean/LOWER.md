# A small Lean lower certificate for the signed problem

For every real square-integrable $f$ of integral 1 supported on $[-1/4,1/4]$, there is a $t$ with

$$
|(f*f)(t)|\ge\frac{68}{59}=1.15254237288\ldots
$$

[SignedContour.lean](LeapsInBounds/Proofs/SignedContour.lean) proves this in the [Leaps in Bounds formulation](https://github.com/daniel-munro/leaps-in-bounds/blob/7c96bcf6f46e820d05b8f51c9a97bb727fdd3ba6/formal/LeapsInBounds/Statements/Autocorrelation.lean). The contribution is a short machine-checked bound. The literature has stronger lower bounds, including [Tomar's $4/3$](https://hexagonmath.org/pdf/2611.00395v1). Appendix A of that paper also reports kernel-checked Lean proofs. The present proof fits in a single file without external proof data.

## Reproduce

From this `lean` directory with Lean 4.36.0 and Lake installed, run

```sh
lake exe cache get
lake build LeapsInBounds.Proofs.SignedContour
lake env lean --run check_lean.lean check-lower.json
```

The final command should print `{}`. The upper-bound input data are unnecessary for this proof. The local check used the same Mathlib revision and the upstream kernel replay program. The theorem is `LeapsInBounds.Proofs.SignedContour.lower`. Lean reported only `propext`, `Classical.choice` and `Quot.sound`.

## Proof sketch

The starting observation is the bounded deficit in [V. Patankar's proof of $1.152$](https://github.com/vidigoat/optimization-records/blob/a5fcdef1dc0e1ece83736e771491962652b2a1ec/tao/certificates/c1d_lower/README.md). We give the details that allow an elementary verification on a circle.

### Force a crossing by a half-turn

Put $g=f*f$, $J=[-1/2,1/2]$, $M=68/59$ and $F(z)=\int e^{zx}f(x)\,dx$. Assume $|g|<M$ everywhere. The function $h=M-g$ on $J$ has mass $M-1$, takes values between 0 and $2M$, and satisfies

$$
z\int_J e^{zx}h(x)\,dx=M(e^{z/2}-e^{-z/2})-zF(z)^2.
$$

Write $q=e^{it}$, $w=(5/2)q^2$, $z=2\pi i+w$ and $L=e^{w/2}-e^{-w/2}$. The right side becomes $-ML-zF(z)^2$.

Consider the real part of $\bar q(1-i)(|z|-iz)F(z)$ for $0\le t\le\pi$. Its endpoint values are opposite. At a zero, square the purely imaginary expression and use

$$
\big((1-i)(|z|-iz)\big)^2=-4(|z|+\operatorname{Im}z)z.
$$

Since $\operatorname{Im}z>0$, we get $zF(z)^2=cw$ for some $c\ge0$. The real and imaginary parts of $L$ have the same weak signs as the corresponding parts of $w$ because $|\operatorname{Im}w|\le5/2<\pi$. Hence the right side has modulus at least $M|L|$ there.

### Bound the error on the whole circle

Let $u=|\operatorname{Re}w|$, $v=\operatorname{Im}w$, $d=(M-1)/M=9/68$ and $a=d/2$. Measure $y$ from the right endpoint of $J$ when the real part of $z$ is nonnegative, and from the left endpoint otherwise. The weight has modulus $e^{u/2} e^{-uy}$. For $0\le y\le a$ use $Q(y)=1-uy+u^2y^2/2$ as an upper bound for $e^{-uy}$. For $y\ge a$ use $Q(a)$. Since $h\le2M$ and $Q$ decreases on $[0,a]$,

$$
\left|\int_J e^{zx}h(x)\,dx\right|
\le e^{u/2}(M-1)\left(1-\frac{du}{4}+\frac{d^2u^2}{24}\right).
$$

The proof integrates the excess $Q(y)-Q(a)$ only on the interval of length $a$ adjacent to the chosen endpoint.

### Certify the scalar inequality

It remains to prove, for $0\le u\le5/2$,

$$
d^2 |z|^2 e^u\left(1-\frac{du}{4}+\frac{d^2u^2}{24}\right)^2
< |L|^2=e^u+e^{-u}-2\cos v .
$$

With $u^2+v^2=25/4$, bound $|z|^2$ above by using $\pi<22/7$ and $|v|\le(v^2+(7/5)^2)/(2(7/5))$. Taylor polynomials through degree eight with error $2|x|^9/9!$ for each exponential and cosine yield a polynomial gap in $u$ alone. Here $|v|^9\le(5/2)(v^2)^4$. The Lean lemma `positiveGap` exhibits both degree-15 expansions, on $[0,2]$ and $[2,5/2]$. Even after subtracting $1/100$ every coefficient is positive. Ring normalization checks the identities exactly. This contradicts the forced crossing.

The argument and its Lean implementation were prepared with OpenAI Codex (GPT-6.3 Astra). No human review is claimed.
