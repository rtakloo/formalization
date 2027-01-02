# The Dedekind residue in the quadric normalization

[Issue 72](https://github.com/rtakloo/formalization/issues/72) · [Lean proof](../Manin/HomQhnResidueFromVoight.lean) · [v1 §2](https://arxiv.org/pdf/2612.37749v1#page=20)

For every number field $F$ and real $s>1$, `hom_qhn_euler_voight_series`
proves absolute convergence and the identity
$$
\prod_{w\in\operatorname{Spec}^{(1)}(\mathcal O_F)}
       (1-N(w)^{-s})^{-1}
  = \sum_{0\ne I\subseteq\mathcal O_F} \frac{1}{N(I)^s}.
$$
Lean embeds the real product in $\mathbb C$ for this equality. The proof
uses no analytic continuation or residue hypothesis.
With `h : UnitaryVoight F`, `hom_qhn_residue_from_voight F h` gives
`∃ ρ : ℝ≥0, HomQhnResidue F ρ`. This supplies the residue argument of
[#51's `hom_qhn_number_field`][application] for the split quadric.
Proposition 13.1 and the quotient mass remain outside this result.

## Norms, indices and convergence

* `Ideal.absNorm I` is $\#(\mathcal O_F/I)$ by [`Ideal.absNorm_apply`][norm]
  and [`Submodule.cardQuot_apply`][card]. The sum ranges over nonzero
  **integral** ideals including the unit ideal. The modulus in
  `idealExponentEquiv` is $1$, so no primes are deleted.
* `homQhnPrimeEquiv` identifies `PrimeAway 1` with `HeightOneSpectrum (𝓞 F)`
  by preserving the prime ideal. `hom_qhn_prime_norm` checks equality with
  the norm used by [#51][haar] after casting from $\mathbb R_{\ge 0}$.
  Different primes above a single rational prime occur separately.
* `hom_qhn_multipliable` uses `summable_prime_absNorm_rpow` with
  $\varepsilon=s-1$ and summability of the logarithms of the positive
  factors. For finitely many places and exponents below $M$,
  `hom_qhn_geometric_expansion` expands the product of geometric sums.
  Every finite family of exponent vectors fits in such a box. Nonnegativity
  lets us pass first to $M\to\infty$, then to the limit over finite sets
  of places. [Unique ideal factorization][ideals] and
  [multiplicativity][weights] transfer this sum to the ideals.
  `hom_qhn_hasSum_euler` and `hom_qhn_euler_series` give both convergences.
* `hom_qhn_voight_summable` proves the full complex summability clause
  for $\Re z>1$ from $|N(I)^{-z}|=N(I)^{-\Re z}$.
  `hom_qhn_euler_ennreal` casts the product into $\mathbb R_{\ge 0}\cup\{\infty\}$,
  identifies it with the corresponding ideal sum and proves finiteness.
  The proof uses $N(I)>0$ and $0<N(w)^{-s}<1$ to commute powers,
  subtraction and reciprocals with these casts.

For $P_U=\mathbb Z$ with trivial Galois action, `hom_qhn_euler_factor`
checks the **individual** convergence factors at one in both real and
extended nonnegative real scalars. They are $\lambda_w=(1-N(w)^{-1})^{-1}$
at finite places and $1$ at infinity. The global limit uses the product
for $s>1$ multiplied by $s-1$ before letting $s\downarrow 1$. There is
no assertion of convergence of the unscaled product at one.
[The measures in #51][measures] use $\rho\prod_v\lambda_v^{-1}d\omega_{H,v}$
on the quadric and $\rho^{-1}\prod_v\lambda_v\,d^\times t_v$ on the torus.
The different enters through the self-dual measures. The zeta series
contains neither archimedean gamma factors nor a discriminant multiplier.

## External input and the limit

John Voight, [*Quaternion Algebras*, Springer, 2021, Chapter 26][voight],
pp. 433–434, §26.2, takes an arbitrary number field with $r$ real places
and $c$ complex places. Paragraph 26.2.1 and (26.2.2) use the integral
ideals, nonzero prime ideals and absolute norms above. Theorem 26.2.3 and
(26.2.4) give continuation to $\Re z>0$ with a simple pole at one and
$$
 R=\frac{2^r(2\pi)^c h_F\operatorname{Reg}_F}{w_F\sqrt{|d_F|}}>0.
$$
Here $h_F$ is the ordinary class number, $w_F$ counts roots of unity and
$d_F$ is the discriminant. The normalization uses the ordinary Dedekind
zeta function. For each $F$, [`UnitaryVoight F`][input] asks for a
positive real $R$ and a holomorphic $H$ on that half-plane with
$H(1)=R$ and $H(z)=(z-1)\sum_I 1/N(I)^z$ for every $\Re z>1$, together
with absolute convergence there. The pole is removed by defining
$H(1)$ to be the residue. The Euler product identity is absent from
this hypothesis.

`hom_qhn_residue_voight_value` uses continuity of $H$ at one and the
proved product identity for every real $s>1$. It checks
`0 < fullZetaResidue F` and `HomQhnResidue F (fullZetaResidue F).toNNReal`.
Thus the real coercion of the witness is exactly $R$. The analytic
continuation and positive pole remain explicit external input. The
Euler results allow `F : Type*`. The two residue results use `F : Type`
as in the imported `UnitaryVoight`.

## Source pins and checks

The iPad starting revision is `9811450`. [#51][haar] is pinned at
`3db228dde5e33f0ac52985da5c87b7af1df4aec7`. The same Haar file and
`UnitaryVoight.lean` (blob `1084af6c57c6eca2a92cddb8834577267ab6b82d`)
are in bootstrap `ddcdc75b7f460000bef9cd99ad6546095fc1422d`.
The iPad branch lacks the Haar module. The direct Lean 4.19.0 check
used staged bootstrap dependencies and Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. A fresh import checked
`hom_qhn_number_field F (hom_qhn_residue_voight_value F h).2`.
The quadric and torus measures use the same witness. All twelve new declarations
reported only `propext`, `Classical.choice` and `Quot.sound` under
`#print axioms`. No full project build was run.

[application]: https://github.com/rtakloo/formalization/blob/3db228dde5e33f0ac52985da5c87b7af1df4aec7/manin/Manin/HomQuadricHaarNormalization.lean#L3233-L3268
[haar]: https://github.com/rtakloo/formalization/blob/3db228dde5e33f0ac52985da5c87b7af1df4aec7/manin/Manin/HomQuadricHaarNormalization.lean#L2127-L2137
[measures]: https://github.com/rtakloo/formalization/blob/3db228dde5e33f0ac52985da5c87b7af1df4aec7/manin/Manin/HomQuadricHaarNormalization.lean#L2565-L2583
[input]: https://github.com/rtakloo/formalization/blob/ddcdc75b7f460000bef9cd99ad6546095fc1422d/manin/Manin/UnitaryVoight.lean#L12-L20
[ideals]: https://github.com/rtakloo/formalization/blob/ddcdc75b7f460000bef9cd99ad6546095fc1422d/manin/Manin/IdealFactors.lean#L45-L75
[weights]: https://github.com/rtakloo/formalization/blob/ddcdc75b7f460000bef9cd99ad6546095fc1422d/manin/Manin/IdealEuler.lean#L34-L71
[norm]: https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/RingTheory/Ideal/Norm/AbsNorm.lean#L209
[card]: https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/RingTheory/Ideal/Norm/AbsNorm.lean#L56
[voight]: https://link.springer.com/content/pdf/10.1007/978-3-030-56694-4_26.pdf
