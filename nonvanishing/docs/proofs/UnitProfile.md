# Completing equation (14.3) at the length used in §15

[UnitProfile.lean](../../QuadraticTwists/UnitProfile.lean) follows Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §14. See the [exact hypotheses and axiom reports](../../verification/unit-profile.log).

For a fixed admissible pair, a finite prime set $P$ and a continuous real function $G$ on its local cube, Joint.correlation_limits proves all four limits at $X=K^{3333/10000}$ under the stated external inputs.

$$
 \mathbb E_K[G V_i U_j]\longrightarrow
 \mathbf 1_{i=j}\, c \int G\,d\mu_P .
$$

Here $\mu_P$ is the product Sato–Tate measure. The proof first works on the local Hecke basis. The [moving trace estimate](MovingCorrelations.md) handles the errors and all nonconstant terms. The new step evaluates its unit-index main term.

## The finite coefficient

Write $H=Z(X)$ for the box normalizer. Mark exactly the places in the box dividing $n$. For $n$ coprime to $P$, Joint.coefficient_formula identifies the main term with $\alpha_D(n)/H$ times the [finite detector](../../QuadraticTwists/Detection.lean) on these marks. Indeed, if $b$ divides $(m,n)$, then $b$ is coprime to the conductor since $m$ is in the box. Complete multiplicativity and $\alpha_D(b)^2=1/b$ reduce the summand to $2\alpha_D(n)b/m$. The sum of the common divisors factors as a product of $1+p$ over marked primes dividing the squarefree integer $m$.

## Uniformity and endpoints

If $|Z(Y)-c_B\log Y|\le E$ for $1\le Y\le X$, Joint.harmonic_shift proves for every integer $d\ge1$

$$
 \left|Z(X/d)-H\max(1-\log d/\log X,0)\right|\le 2E .
$$

Below one the cutoff sum vanishes. At one the harmonic estimate applies. For fixed conductor and $P$, the [harmonic estimate](../../QuadraticTwists/HarmonicBox.lean) supplies the same $E$ for the whole sequence and the normalizer tends to infinity. All active prime factors are at least $X^{1/100}$, so eventually none are excluded and $H/(p-1)$ is uniformly small compared with $H$.

For any $\epsilon>0$ set $e=\epsilon H/8$. Eventually $2E$ and all the terms $H/(p-1)$ are at most $e$. The one-prime error is at most $2e$. For a semiprime the three shifted sums and two prime corrections cost at most $3e+3e+2e$. If the larger prime exceeds $X$, it marks no place and the two-prime profile reduces to the one-prime profile. A lone prime above $X$ gives $H$ exactly. Multiplication by $|\alpha_D(n)|/H$ gives the required $\epsilon/\sqrt n$ bound uniformly.

Joint.detector_correlations combines the resulting profiles with the square-sum comparison for the moving trace. The mollifier and detector second moments bound the absolute products, permitting continuous approximation. No fourth or third moment estimate enters this deduction.

## Remaining hypothesis

Joint.pair_of_powers uses the four proved correlations in the fixed-pair deduction of Theorem 1.1. Beyond the external inputs it still needs [DetectorPowers](PairReduction.md) for both twists at every positive truncation. The full interval $0<\theta<1/3$ in Lemma 14.1 also remains open in Lean.
