# The canonical class on the four split-quadric charts

[Issue #63](https://github.com/rtakloo/formalization/issues/63) ·
[Lean module](../Manin/HomQuadricCanonicalCover.lean)

**Proved in the cover model.** The signed Jacobians of the four charts
represent bidegree $(-2,-2)$. The diagonal represents $(1,1)$. Hence
the inverse canonical class is the square of the diagonal class in
`HomQpgCech`. The equality also holds for the corresponding families of
invertible submodules of the rational function field, before quotienting
by principal families. The scheme comparison remains open.

## Calculation

Let $k$ be a field and $F$ a fraction field of the Laurent polynomial
ring in $x,y$ over $k$, with compatible algebra maps. The formalization
takes $k$ and $F$ in one universe for localization of Kähler differentials.
Write $x=p_1/p_0$ and $y=q_1/q_0$ at the generic point. On chart
$i=(c,d)$ require $p_c q_d\ne 0$ and use the ordered coordinates
$u_i=x^{1-2c}$ and $v_i=y^{1-2d}$. The convention is $e_j=g_{ij}e_i$.

The formulas in `hom_qcc_change` express the new coordinates as the old
ones or their inverses. Inverting $z$ contributes $-z^{-2}$ since
$d(z^{-1})=-z^{-2}dz$ by the derivation rule. The two variables never
exchange places. In the table the row is the source $i$ and the column
is the target $j$. Entries multiply $du_i\wedge dv_i$ to give
$du_j\wedge dv_j$.

| $i$ to $j$ | 00 | 01 | 10 | 11 |
| --- | --- | --- | --- | --- |
| 00 | $1$ | $-y^{-2}$ | $-x^{-2}$ | $x^{-2}y^{-2}$ |
| 01 | $-y^2$ | $1$ | $x^{-2}y^2$ | $-x^{-2}$ |
| 10 | $-x^2$ | $x^2 y^{-2}$ | $1$ | $-y^{-2}$ |
| 11 | $x^2y^2$ | $-x^2$ | $-y^2$ | $1$ |

* **Basis and determinant.** `hom_qcc_basis` tracks the actual two
  indeterminates in the chart algebra map, identifies its range with
  the chart ring, and localizes the polynomial differential basis to
  $F$. The proof adapts `hom_qpg_chart_polynomial` to retain the images
  of both generators. `hom_qcc_jacobian` identifies the diagonal matrix
  with the columns of the target differentials in the source basis.
  `hom_qcc_form_change` computes the scalar on the exterior square.
  `hom_qcc_form_ne_zero` tests the wedge against the determinant of the
  basis, which evaluates to one.
* **Signs and infinity.** Put $\epsilon_i=(-1)^{c+d}$.
  `hom_qcc_jac` gives the determinant as $\epsilon_j/\epsilon_i$ times
  the twist of bidegree $(-2,-2)$. The sign is a coboundary of chart
  units by `hom_qcc_orientation_delta`. For a field extension and any
  point in both charts, `hom_qcc_evaluation` lifts the determinant to
  the overlap ring and evaluates it as
  $(\epsilon_j/\epsilon_i)(p_{c'}/p_c)^{-2}(q_{d'}/q_d)^{-2}$
  for $j=(c',d')$. Only the four selected homogeneous coordinates
  must be nonzero. No division by a vanishing affine coordinate is
  needed at infinity. The signs specialize correctly in characteristic two.
* **Diagonal and rational volume form.** The chart equation is
  $f_i=(p_0q_1-p_1q_0)/(p_cq_d)$. The pinned `hom_qpg_local_zero`
  and `hom_qpg_ideal` identify the diagonal and its chart ideal.
  The frame $1/f_i$ of $\mathcal O(D)$ has ratio $f_i/f_j$ by
  `hom_qpg_local_ratio` and `hom_qpg_diagonal_cocycle`. Put
  $a_i=\epsilon_i f_i^2$. By `hom_qcc_ratio`, the signed determinant
  is $a_j/a_i$. Thus $a_i^{-1}du_i\wedge dv_i$ is independent of the
  chart and nonzero by `hom_qcc_volume_glue` and
  `hom_qcc_volume_ne_zero`. Its expression on 00 is
  $dx\wedge dy/(y-x)^2$.
* **Cover groups.** Relative to this common form, the canonical frames
  have coefficients $a_i$. Their ratios define `homQccCanonical`.
  `hom_qcc_data_cocycle` and `hom_qcc_subsheaf` identify the coefficient
  family and its inverse in the submodule model. In Čech classes,
  `hom_qcc_bidegrees` uses the pinned diagonal calculation and
  `hom_qcc_anticanonical` proves
  `homQccAnti k F = homQccDiagonal k F ^ 2`.

## Height coordinates and manuscript scope

The ordered generators are the diagonal and the row line
$\mathcal O(-1,0)$. A bidegree $(r,s)$ has coefficients $(s,s-r)$
in this basis. `hom_qcc_coordinates` proves that the anticanonical
coefficients are uniquely $(2,0)$. Its pairing with the dual coordinates
$(u,a)$ is $2u$. In the existing `homQohCoord` for a supplied place
system and splitting, `hom_qcc_height` evaluates this pairing at $g$
as twice the sum of the two `homOhcRow` values, using
`hom_ohc_quadric_rows`.

The source is [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1)
with printed page numbers. Proposition 1.1 (pp. 13–15) concerns the
Picard exact sequence and linearizations. The paragraph after the proof
on p. 15 extends the Picard and effective-cone discussion to spherical
quotients. The computation here supplies a canonical-class calculation
for this example. It does not prove Proposition 1.1 in general. The
table on p. 63 and Remark 14.5 on p. 75 explain why a maximal torus in
$\mathrm{SL}_2$ fails the stronger hypothesis (H) on the derived group.

The metric convention in (1.7) on p. 19 and the paragraph after
(13.1)–(13.2) on p. 65 use the full anticanonical class with induced
metrics. The vanishing line coefficient here is specific to this class.
The calculation gives no equality for an independently chosen adelic
metric, no normalization of measures and no counting theorem.

## What is still required for the scheme statement

1. Identify the four chart and overlap algebras and their restriction
   maps with the affine cover of the scheme $X=\mathbf P^1_k\times \mathbf P^1_k$. Compare the cover classes with invertible sheaves
   in $\operatorname{Pic}(X)$, respecting tensor products and duals.
2. Identify the regular local frames of $\det\Omega^1_{X/k}$ with
   the ordered wedges used here via localization and restriction,
   and the Cartier diagonal bundle with the $1/f_i$ family. Under this
   comparison the proved equality gives $-K_X=2D$ in the scheme Picard
   group. I found no packaged scheme canonical-sheaf and Picard comparison
   in the pinned Mathlib algebraic geometry sources.
3. For an adelic application, identify the chosen section and its
   linearization with the dual of the common form and verify the induced
   metrics under this isomorphism, including any rational rescaling via
   the product formula. The coordinate pairing alone supplies none of
   these comparisons.

## Sources and verification

The clean iPad base was `9031cba0dd279e4344e0daba0547937ea5d40b59`.
I used the requested [Picard module](https://github.com/rtakloo/formalization/blob/c7b486bbd1f2148f1c4a38b26c2b59c90e22da65/manin/Manin/HomQuadricPicardGeometry.lean)
and [scope report](https://github.com/rtakloo/formalization/blob/c7b486bbd1f2148f1c4a38b26c2b59c90e22da65/manin/docs/ClaudeHomQuadricPicardGeometry.md)
at `c7b486bbd1f2148f1c4a38b26c2b59c90e22da65`. The 50 transitive
project prerequisites came from bootstrap
`2872ed47892783b7774089ff5b2b6d8394235507`, including
`HomQuadricOrbitHeightInstance` and `HomQuadricFiberCharacters`.
Those sources and project pins agree with the Picard report's earlier
bootstrap base `61c5e44cc64941e7816bab8ce4d71c1c42cd41db`.

* Lean 4.19.0 (`6caaee842e94`) and Mathlib
  `c44e0c8ee63ca166450922a373c7409c5d26b00b` matched the project.
  I compiled all 51 dependency modules individually with
  `lean -j2 -o` under `lake env` in scratch storage. I compared each
  source byte for byte with its pinned Git blob. The Picard module is
  absent from the iPad base and this bootstrap tip.
* With this scratch directory on `LEAN_PATH`,
  `lake env lean Manin/HomQuadricCanonicalCover.lean` and compilation
  to a scratch object passed without warnings. A separate importing
  file ran `#check` and `#print axioms` on all 44 public declarations
  (25 theorems). A scratch copy with appended commands checked the
  private localization lemma too. Only `propext`, `Classical.choice`
  and `Quot.sound` occurred. A separate Lean file verified the 16
  ordered pairs against the signed monomials in the table. The source
  scan for `sorry`, `admit`, `axiom`, `native_decide` and `unsafe` was clean.
* Two independent reviewers checked the source mathematics and the Lean
  argument in parallel. A separate contributor helped construct the
  localized basis lemma. I reran the checks on the combined module.
* `python3 check.py --plan` exited 1 at the shared import check.
  The iPad branch has 13 modules outside the library import closure,
  including this one. No full project build was run. Bootstrap needs
  to integrate the Picard prerequisite first, then add this import,
  register the cover results and run the library audit. Keep the
  scheme and adelic comparisons open.
