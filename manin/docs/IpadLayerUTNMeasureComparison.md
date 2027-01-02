# Local Haar measure in entry and exponential coordinates on UTₙ

[Issue #92](https://github.com/rtakloo/formalization/issues/92) ·
[Lean module](../Manin/LayerUTNMeasureComparison.lean) ·
[Integral model and normalized Haar](IpadLayerUTNIntegralLocal.md)

For a number field $K$, a finite place $v$ and $n\ge 0$, write
$O=\mathcal O_v$, $q=|O/\mathfrak m|$, $p=\operatorname{char}(O/\mathfrak m)$,
$D=|O/\mathfrak d_v|$ and $r=\binom n2$. Let $H$ be **any** Haar measure on
$U=\mathrm{UT}_n(K_v)$ giving $U(O)$ mass one as in #90. With $dx$ the
additive Haar measure of [v1 §2, p. 19][norm], the answer at **every**
finite place is

$$
 (X\mapsto 1+X)_*(dx^{\otimes r})
   = \exp_*(dx^{\otimes r})
   = (D^{-1/2})^r H .
$$

Here $X$ has the $r$ strict upper entries as coordinates. Both measures
on the left are left and right invariant. The common mass of $U(O)$ is
$(D^{-1/2})^r$. Logarithm transports that same ambient measure back to
$dx^{\otimes r}$. There is no additional factorial factor in these formulas.

* `layerUc_mass`, `layerUc_comparison`, `layerUc_haar` and
  `layerUc_normalized` give the mass, the equality with the specific
  #90 Haar measure, bi-invariance and the comparison for arbitrary $H$.
* `layerUc_transport` gives both exponential and log pushforwards.
  `layerUc_good` gives equality with #90 away from the different,
  including places where $p<n$. The finite-place statements take Borel
  measurable structures on the field and group. Second countability
  follows from the dense countable subfield and the root chart. The
  argument for `layerUc_countable` adapts `unitaryAdic_countable` to
  arbitrary universes. Local compactness and the required σ-finiteness
  are supplied in the proofs.

## The trace pairing and the scale

The manuscript is [arXiv:2612.37749v1, 22 December 2026][norm]. Section 2
specifies the finite-place mass explicitly. [Section 5, p. 33][exp]
uses product measures in exponential coordinates. This calculation uses
that specified normalization and proves the local transport in Lean.
It requires no extra harmonic-analysis theorem as a premise.

Use the trace character of [#74](IpadLayerConductorApplication.md),
with positive sign on rational $a/p^k$ before composition with trace
(`layer_character_sign`). Write $A^\perp$ for the annihilator in the
pairing $\theta_v(tx)$. Reversing the sign leaves the annihilators
unchanged. The conductor here means the largest fractional ideal on
which the character is trivial.

1. `layerUtTrace_different_pow` and `layerUtTraceNorm_pow` give
   $\mathfrak d_v=\mathfrak m^e=(\pi^e)$ and $D=q^e$, using the residue
   cardinality and the digit count of #90. Theorems
   `layerUtTrace_annihilator` and `layerUtTrace_annihilator_dual`
   give $O^\perp=\mathfrak d_v^{-1}=\pi^{-e}O$ and
   $(\mathfrak d_v^{-1})^\perp=O$. Away from the different, $D=1$ and
   $O$ is its own annihilator.
2. Multiplication by $\pi^e$ identifies the cosets of $O$ in
   $\pi^{-e}O$ with $O/\mathfrak d_v$. Thus every additive Haar measure
   satisfies $\mu(O^\perp)=D\mu(O)$ (`layerUtTrace_dual_mass`).
   The reciprocal-mass requirement forces $\mu(O)=D^{-1/2}$ and
   $\mu(O^\perp)=D^{1/2}$. This also handles the ramified places.
   `layerUtTraceHaar` scales the mass-one additive Haar measure by
   $D^{-1/2}$. Theorems `layerUc_unique` and `layerUc_reciprocal`
   identify it by either the prescribed mass or the reciprocal test.
3. `layerUtTraceFourier_box` and `layerUtTraceFourier_dual` compute
   the positive-sign Fourier transform of constant multiples of the
   two indicators. Translation by an element of the lattice kills the
   integral for a nontrivial character. The test integrands are integrable
   since the character is continuous with norm one
   (`layer_character_continuous`, `layer_character_norm`) and the two
   open lattices have finite mass. On the annihilator, integration
   gives precisely the lattice mass. `layerUtTraceFourier_inversion`
   proves that transforming twice recovers these two even test functions.
   This checks the self-dual scale. General Fourier inversion on the
   local field is outside this calculation.

## Transport without an analytic change-of-variables assumption

Order the roots $(i,j)$ by increasing $j-i$. In entry coordinates, the
corrections for multiplication by $1+A$ on the left and right are $A+AX$
and $A+XA$. For each root the correction depends only on strictly smaller
heights. The same property holds for $\exp X-1$ by the band estimate
of [#79](IpadLayerUnitriangularGeneral.md), and for $\log(1+X)$ by
inverting the triangular map one height at a time.

* `LayerUcJacobian` uses the linear coefficient of each coordinate
  polynomial on $x+Te_j$. The representing polynomials are constructed
  by evaluating the matrix expressions over the polynomial ring.
  Uniqueness on an infinite field gives identity diagonal blocks and
  zero blocks above them. `layerUc_det` and `layerUc_jacobians` give
  determinant $1$ for each translation, exp and log in characteristic
  zero. This is a formal polynomial Jacobian calculation.
* For measure preservation, `layerUc_step` splits the finite product
  below a given height and at or above it. The corresponding change
  translates the second factor by a measurable function of the first.
  The product-measure skew product lemma applies by additive invariance.
  `layerUc_preserving` composes these changes from highest to lowest
  so all lower inputs still have their original values. This proves
  preservation directly. The determinant computation alone is never
  used as a global substitution rule.
* `layerUcChart` uses #90's homeomorphism. The preimage of $U(O)$
  under the inverse chart is exactly $O^r$. Product measure therefore
  gives the mass in `layerUc_box`. Haar uniqueness then identifies
  the measures on all Borel sets.

## Exact lattice exception

By `layerUc_coeff`, $1/i!\in O$ exactly for $i<p$. Truncation uses
$0\le i<n$, so `layerUc_factorial` gives the precise condition $n\le p$.
It is necessary even for the full lattice equivalence

$$
  \forall g\in U,\qquad g\in U(O)
  \quad\Longleftrightarrow\quad \log(g)\in\mathfrak{ut}_n(O).
$$

Indeed, let $S$ have ones on the first superdiagonal and zeros elsewhere.
The $(0,k)$ entry of $\exp S$ is $1/k!$ for $k<n$
(`layerUc_shift_pow`, `layerUc_shift_exp`). If $p<n$, take $k=p$.
Then $g=\exp S$ is nonintegral while $\log g=S$ is integral.
Conversely #90 proves sufficiency. This yields `layerUc_lattice`.
The union of $p<n$ and the support of the different is finite
(`layerUc_exceptions`). Only the second set can change the Haar scale.

## Scope and pins

The result concerns the actual upper unitriangular group over each
finite completion. It does not prove the adelic quotient volume,
invariance of representation vectors, the general unipotent assertion
or the remaining application of Lemma 5.1 and (5.2). In particular, it
does not replace the hypotheses on the averaging law in
[#85](IpadLayerUTNContraction.md).

| Source | Commit |
| --- | --- |
| #74 | `8bbb4a5d7836f7a1b68e8e6bf8a0d9c66d9ac0ad` |
| #79 | `117ea6b141f492ef38bb0ea40287a9a95711d53c` |
| #85 | `be03b6621c9d96882295b3608b344357ccd4d605` |
| #90 | `2bb9aadf730748f306c2f7c0cbf9adcb84b8ab1b` |
| Bootstrap | `09b5b518cc43ee4de2fba0964bcdb78365634898` |
| iPad starting point | `98ab655e9b3c9173b787453e33a334e2e17d9758` |
| Mathlib | `c44e0c8ee63ca166450922a373c7409c5d26b00b` |

Lean 4.19.0. The direct import is `Manin.LayerUTNIntegralLocal`.
Targeted checks and independent reviews are reported on #92.

[norm]: https://arxiv.org/pdf/2612.37749v1#page=19
[exp]: https://arxiv.org/pdf/2612.37749v1#page=33
