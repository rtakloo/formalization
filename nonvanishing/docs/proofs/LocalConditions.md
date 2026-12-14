# Corollary 1.5 and the diagonal part of Proposition 12.1

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §§1, 10–12. The input data and conductor range for [Corollary 1.5](../../QuadraticTwists/LocalConditions.lean) are those of [Theorem 1.4](SingleDensity.md). Fix any finite prime set $P$, including the empty set. Write $x_f=(\lambda_f(p))_{p\in P}$, $\rho=(1-2\delta)/(4+\delta)$ and $A=\{f:|L_f|\ge(\log K)^{-1/2-\varepsilon}\}$.

## Reading the theorem

`Sieve.local_from_formulas` returns two [LocalResult](../../QuadraticTwists/LocalEvent.lean) structures on the same forms and the same event. The reference measure $\mu$ is product Sato–Tate. The harmonic result takes $w_f=\omega_f$ and $g=1$. The ordinary result takes $w_f=1/d$ and

$$
g(x)=\prod_{p\in P}\frac{1+1/p}{(1+1/p)^2-x_p^2/p}.
$$

* `continuous_limit` proves $\sum_f w_f G(x_f)\to\int Gg\,d\mu$ for every fixed continuous real $G$.
* `continuous_lower` gives $\liminf\sum_{f\in A}w_f G(x_f)\ge \rho\int Gg\,d\mu$ for nonnegative continuous $G$.
* `box` gives both conclusions for interval indicators. If each interval has nonempty relative interior, the restricted mass divided by the entire mass **inside that same box** has lower limit at least $\rho$. No division is needed for degenerate intervals.

## Proof

1. [SatoTate](SatoTate.md) constructs the angular law and proves orthogonality. [SatoDensity](SatoDensity.md) gives the equivalent semicircle integral. [CubeEuler](CubeEuler.md) sums the one-coordinate expansion, and [CubeLaw](CubeLaw.md) proves the product moment identities. [CubeBasis](CubeBasis.md) gives uniform approximation on the whole cube. The [ordinary trace](VerticalTrace.md) at nonsquares follows from harmonic approximation by square indices. This proves both [full-family limits](VerticalLaws.md) with the [continuous extension](VerticalLimit.md).
2. [LocalDensity.lean](../../QuadraticTwists/LocalDensity.lean) uses the uniform [test approximation](TestApprox.md). For either centered moment $Y$, changing the test by at most $\eta$ costs at most $\eta\sum_f\omega_f|Y_f|$. [CenterTest](CenterTest.md) bounds this last sum independently of the approximation. The [missed absolute first moment](AbsoluteLeakage.md) vanishes by the smoothing estimates. The [tangent argument](TestTangent.md) yields an asymptotic lower comparison with $\rho$ times the full weighted mean. No lower bound on this mean is needed.
3. For ordinary counting, approximate the product of $G$ and the clipped transfer observable on the union of the two prime sets. They may overlap. [LocalNatural](LocalNatural.md) controls both the full and restricted means and takes the truncation limit. [LocalEvent](LocalEvent.md) restores the convergent main term in each law.
4. [CubeAtom](CubeAtom.md) proves atomlessness and positivity on nonempty open sets. [CubeBox](CubeBox.md) controls the boundary and the interior with arbitrary choices of interval endpoints. [ContinuitySet](ContinuitySet.md) proves the indicator inequalities and the ratio assertion.

## Individual moments

For $q=K^{o(1)}$ and $0<a<1/3$, [continuous_moments](../../QuadraticTwists/LocalMoments.lean) proves the two harmonic limits for any fixed continuous real $G$, including signed tests,

$$
\sum_f\omega_f G(x_f)V_f\to\int G\,d\mu,\qquad
\sum_f\omega_f G(x_f)V_f^2\to(1+1/a)\int G\,d\mu.
$$

This uses the same centered estimates and the harmonic full-family limit alone. For a fixed pair, the [mixed calculation](MixedLimit.md) proves the unequal-twist covariance. See the [conditional size result](PairReduction.md) for its role in Theorem 1.1.
