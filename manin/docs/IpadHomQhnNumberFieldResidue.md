# The number-field residue for the split quadric

[Issue #80](https://github.com/rtakloo/formalization/issues/80) ·
[Lean module](../Manin/HomQhnNumberFieldResidue.lean) ·
[Euler comparison in #72](IpadHomQhnResidueFromVoight.md)

**Result.** For each number field $F$, one external theorem on the ordinary
Dedekind series gives exactly one positive $\rho$ satisfying
`HomQhnResidue F ρ`. Its real value is
$$
C_F=\frac{2^{r}(2\pi)^c}{w_F\sqrt{|d_F|}}h_F\operatorname{Reg}_F.
$$
The proof characterizes **which** $\rho$ works. Positivity alone would
not pick the residue. Lean proves $C_F>0$ independently of the analytic
theorem. Over $\mathbb Q$ it proves the analytic input as well, with
$C_{\mathbb Q}=1$.

## Published source and normalization

I checked the [Springer edition of John Voight, *Quaternion Algebras*,
GTM 288 (2021), Chapter 26][source], PDF SHA-256
`cae5c060827a1a0f828a3d30c580f7e650c4c3b5e5caec09630c176deb37ce74`.
Page numbers below are printed pages. This comparison uses the published
chapter. I did not check alternative author revisions or the references
behind its proof.

* **Field and series.** Page 433, §26.2 restarts with an arbitrary number
  field, $[F:\mathbb Q]=r+2c$. The totally real hypothesis in §26.1
  belongs to the quaternion mass formula. For $\Re s>1$ the sum runs
  once over each nonzero integral ideal of $\mathcal O_F$, including
  the unit ideal. The norm is the index $\#(\mathcal O_F/I)$. Paragraph
  26.2.1 and (26.2.2), pp. 433–434, use all nonzero prime ideals.
  Equations (26.2.8)–(26.2.9), p. 434, separate the ordinary ideal
  classes. No narrow, principal or omitted-prime condition occurs.
* **Continuation.** Theorem 26.2.3 and (26.2.4), p. 434, give analytic
  continuation to $\Re s>0$ with a simple pole at $1$ and complex limit
  $\lim_{s\to1}(s-1)\zeta_F(s)=C_F$. The star denotes the leading
  Laurent coefficient. This is the uncompleted series. The factor
  $\sqrt{|d_F|}$ occurs in the coefficient, with no additional gamma or
  discriminant factor multiplying the series.
* **Constants.** [Class number][class] counts the ordinary class group.
  [Torsion order][units] counts roots of unity, since they and their
  inverses are integral and a torsion unit has finite multiplicative
  order. The signed integer discriminant enters under an absolute value.
  Each conjugate pair contributes one complex place. The [regulator][reg]
  is the absolute determinant after deleting any one place from the
  weighted logs of a fundamental system of units. Real logs have weight
  one and complex logs weight two.
* **Regulator convention.** The short description on p. 433 is clarified
  by (26.2.15)–(26.2.19), p. 435, (26.2.20)–(26.2.21), p. 436, and
  Exercise 26.3, pp. 452–453. Squared complex radii give the weight two.
  In the log variables $u_i$, use all but one coordinate together with
  $t=\sum_i u_i$. This has absolute Jacobian one. Units translate the
  first coordinates by the projected log lattice and preserve $t$.
  Integrating $e^t\,dt$ for $t\le0$ gives one. This explains the deleted
  coordinate determinant without the Euclidean hyperplane factor
  $\sqrt{r+c}$. The real signs, complex angles and rescaled complex
  volume give $2^r(2\pi)^c$, and dividing by torsion gives $1/w_F$.
  This normalization check is mathematical source review. Lean uses
  Mathlib’s regulator directly in the literature premise.

## Lean dependencies and scope

1. `HomQnrVoight2623 F` asks for a function $Z$ holomorphic on the
   punctured half-plane, equal to the quotient-cardinality series for
   $\Re s>1$, with the complex punctured limit in (26.2.4). It leaves
   $Z(1)$ arbitrary. This is the only external premise. I found no
   general Dedekind continuation theorem in pinned Mathlib.
2. `hom_qnr_norm` and `hom_qnr_series` prove the positive index and absolute
   convergence using #72. Casting a positive integer to $\mathbb C$ and
   raising it to $-s$ gives the reciprocal of its $s$-power.
   `hom_qnr_group` groups by the count of ideals of each norm with modulus
   one. The zero fiber is empty. No regulator or class number weights
   occur in the summands.
3. `hom_qnr_regularize` sets $H(1)=C_F$ and $H(s)=(s-1)Z(s)$ elsewhere.
   The punctured limit gives continuity of this update. Mathlib’s
   removable singularity theorem gives differentiability at one.
   `hom_qnr_unitary` proves `UnitaryVoight F` and `fullZetaResidue F = homQnrCoefficient F`.
   `hom_qnr_from_unitary` applies #72’s `hom_qhn_residue_voight_value`.
   These interfaces and the grouping theorem use `F : Type`.
4. For `F : Type*`, `hom_qnr_limit` restricts the complex limit to
   $s\downarrow1$ and uses #72’s proved real Euler product identity.
   `hom_qnr_iff` and `hom_qnr_exists_unique` use uniqueness of the limit.
   Positivity makes the conversion to a nonnegative real exact.
   `hom_qnr_rat` separately identifies nonzero ideals over $\mathbb Q$
   with $n+1$ by their norm and applies Mathlib’s Riemann zeta theorem.
   The rational regulator is the empty determinant.
5. [v1 §2, pp. 19–20, (2.3)][v1] omits archimedean factors. For
   $P_U=\mathbb Z$ with trivial action the invariant rank is one.
   Thus §13, Proposition 13.1, Step 3, p. 66, uses precisely this scalar
   on the quotient side. [The Haar theorem][haar] still has its own
   measurable and Borel structures and coordinate equivalence. The
   general analytic input remains external. The metric, quotient and
   Tamagawa mass applications and Proposition 13.1 remain separate.

## Reproducibility

The iPad base was `52ede03844cb00373af42678714503a2b72e75b8`. I checked
[#72][euler] against bootstrap `767b000ce8bc3418ea12bdcb85d3fd5a87032d2a`
and compared the staged sources for 196 transitive project inputs,
including the bootstrap Haar module missing from the worker tree.
The direct check used Lean 4.19.0, commit `6caaee842e94`, and Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. The issue report records
the checks. No full build or change to shared imports or registers.

[source]: https://doi.org/10.1007/978-3-030-56694-4_26
[class]: https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/NumberTheory/NumberField/ClassNumber.lean#L33-L35
[units]: https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/NumberTheory/NumberField/Units/Basic.lean#L122-L139
[reg]: https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/NumberTheory/NumberField/Units/Regulator.lean#L41-L105
[v1]: https://arxiv.org/pdf/2612.37749v1#page=19
[haar]: https://github.com/rtakloo/formalization/blob/767b000ce8bc3418ea12bdcb85d3fd5a87032d2a/manin/Manin/HomQuadricHaarNormalization.lean#L3241-L3264
[euler]: https://github.com/rtakloo/formalization/blob/b533b6abf4ca069f841115fad8eca4ba3465f12c/manin/Manin/HomQhnResidueFromVoight.lean
