# The two standard charts of the projective line

[Issue 68](https://github.com/rtakloo/formalization/issues/68) supplies the one-factor scheme comparison required by [issue 69](https://github.com/rtakloo/formalization/issues/69). The result holds over an arbitrary field `k`. It uses the projective spectrum of the standard graded ring
$S=k[P_0,P_1]$, with structure morphism induced by $k\simeq S_0$.
The [Lean module](../Manin/HomQuadricProjCharts.lean) constructs the coordinate equivalences and the scheme pullbacks. No chart equivalence is a hypothesis.

## Coordinates and the base

Write $R_c=(S[P_c^{-1}])_0$. For each `c : Fin 2`, `homQpcEquiv` is the algebra isomorphism

$$
 k[T]\longrightarrow R_c,\qquad T\longmapsto P_{1-c}/P_c.
$$

Thus the parameter on the first open is $P_1/P_0$ and on the second it is $P_0/P_1$.
The inverse `homQpcDehom` sets $P_c=1$ and $P_{1-c}=T$. The proof of
`hom_qpc_left` checks constants and the variable. In the other direction,
`hom_qpc_scale` uses the support of a homogeneous polynomial, so the argument
also works over finite fields. For a numerator of degree $n$,
`hom_qpc_reconstruct` recovers it in the full localization by multiplying the
rescaled evaluation by $P_c^n$. The denominator is a unit there.
`hom_qpc_right` applies this to every fraction and uses injectivity into the full localization.

`homQpcZero` identifies the degree-zero subring with the constants.
`homQpcStruct` composes Mathlib's map to its spectrum with the induced map to
$\operatorname{Spec} k$. The homogeneous chart restricts this map along
`homQpcCoeff` by `hom_qpc_away_base`. After the coordinate change,
`hom_qpc_chart_base` gives exactly the map induced by $k\to k[T]$.
`homQpcOpen` is the scheme isomorphism from $D_+(P_c)$ to the affine line.
`hom_qpc_chart_eq`, `hom_qpc_chart_range` and `hom_qpc_chart_cover` identify
the inverse followed by inclusion, its image and the union of the images.
Downstream code writing the graded expressions or the algebra equivalence
explicitly can enable the local instances `MvPolynomial.gradedAlgebra` and
`Manin.homQpcAlgebra`.

## Intersections

* `hom_qpc_poly_pullback` identifies the intersection by its two maps to
  the affine lines. Its ring is `HomQpcW k i j`, the degree-zero localization
  at $P_i P_j$. Both maps agree on constants by `hom_qpc_poly_coeff`.
* For distinct indices, `hom_qpc_poly_left` and `hom_qpc_poly_right` give
  localization at $T$ for the respective ring maps. Their images of $T$
  multiply to one by `hom_qpc_poly_inverse`. These equalities specify inversion
  in both directions. For equal indices the two maps agree by `hom_qpc_self`,
  and `homQpcDen` is one.
* For any three indices, including repetitions, `hom_qpc_triple_pullback`
  computes the fiber product of the two pair opens over the common homogeneous
  chart. `hom_qpc_triple` compares both routes from **each** vertex to the
  localization at $P_iP_jP_l$ as ring homomorphisms. Precomposition with
  `homQpcEval` gives the same compatibility for polynomial coordinates.

## Connection to the four charts and limits

`homQpcU` and `homQpcV` send the two ratios to `homQscU` and `homQscV`.
The equalities `hom_qpc_u_eval` and `hom_qpc_v_eval` recover the two
`Polynomial.aeval` maps in [issue 64's affine product](../Manin/HomQuadricSchemeCharts.lean).
`hom_qpc_affine_product` transports that pullback to the spectra of the two
homogeneous chart rings over the given field.

This supplies both basic opens, the maps over the field and the inversion
needed to start #69 after publication. Identifying the glued scheme with
the product and identifying the pullback of its actual diagonal are the
next steps. Issues #66 and #67 still require that comparison. No global
Picard, canonical sheaf or manuscript application follows here.

## Sources and verification

* iPad #64 at `473d328794b79d4f65df719b0ae3bc45eb983f02`, including its
  [report](IpadHomQuadricSchemeCharts.md). The 51 earlier project sources used
  for the dependency objects match bootstrap `22e23cc04fb4d2f9e16ce7ca0975c5940d87de94`.
* Lean 4.19.0 (`6caaee842e94`), Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
  See [Proj basic opens and pullbacks](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean#L107-L250),
  [homogeneous restrictions and localization](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/RingTheory/GradedAlgebra/HomogeneousLocalization.lean#L697-L790)
  and [transport along a ring equivalence](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/RingTheory/Localization/Defs.lean#L734-L758).
* The publication comment records the direct module, type, axiom and source
  checks. Shared imports and registers remain for bootstrap. The project
  import check currently reports this module and 15 earlier modules outside
  the library import closure. No full build was run.
