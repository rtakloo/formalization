# Removing higher prime powers in the character sum

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §14, prime sums for equation (14.2). Lean namespace `QuadraticTwists.Arithmetic.MixedCharacter`.

For $\psi=\chi_1\chi_2$, `remove_powers` proves

$$
\left|\sum_{n\le x}\frac{\psi(n)\Lambda(n)}{n}
-\sum_{p\le x}w(p)\log p\right|
\le 4\sum_{n\ge1}n^{-3/2}.
$$

The right side is independent of $x$ and of the two twists. The weight $w(p)=\psi(p)/p$ follows from [MixedIdentity](../../QuadraticTwists/MixedIdentity.lean). Mathlib's `Mathlib.NumberTheory.VonMangoldt` gives the support of $\Lambda$ on prime powers and its value $\log p$ there.

After subtracting the prime terms, every surviving index has the form $p^{2+k}\le x$. The lemma `higher_power_cover` supplies a pair with $p\le x$ and $0\le k<\lfloor x\rfloor$. Absolute values permit summing over the full finite rectangle even if a cover has repetitions. Since $|\psi|\le1$ and $\log p\le2\sqrt p$, each term costs at most $2p^{-3/2}2^{-k}$. The geometric sum is at most two, and the remaining sum is bounded by the full convergent series over positive integers. No prime distribution theorem enters this estimate.
