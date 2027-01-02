# Regular canonical and diagonal frames on the split quadric

[Issue 66](https://github.com/rtakloo/formalization/issues/66) ·
[Lean module](../Manin/HomQuadricCanonicalSheaf.lean)

Let $X=Z\times_{\operatorname{Spec} k} Z$ for the projective line of
[#68](../Manin/HomQuadricProjCharts.lean). Write $D$ for the relative
diagonal. For each affine chart $U_i=\operatorname{Spec} A_i$ of
[#69](../Manin/HomQuadricProductSchemeIso.lean), let
$I_i=\ker(\texttt{homQpsDiag}\ k\ i)$. The construction
`homQcsAntiSheaf k i` is an isomorphism of sheaves of modules on $U_i$

$$
\widetilde{\operatorname{Hom}_{A_i}(\bigwedge^2_{A_i}\Omega^1_{A_i/k},A_i)}
\;\simeq\;
\widetilde{\operatorname{Hom}_{A_i}(I_i^2,A_i)}.
$$

It works over every field, including characteristic two. The overlap
calculation is in the regular coordinate rings. The remaining task is to
descend the affine maps to the intrinsic sheaves on $X$.

## Regular frames

The open immersions are `homQpsChart`. Their ranges cover $X$ by
`hom_qps_cover`. The equations `hom_qps_chart_base` and `hom_qps_pair_pullback`
fix the base field and intersection maps. Write $B_{ij}$ for
`homQpgOverlap k i j`, with the two algebra maps $L,R$ induced by the
inclusions in [#64](../Manin/HomQuadricSchemeCharts.lean).

* **Differentials.** For $i=(c,d)$ put $u_i=P_{1-c}/P_c$ and
  $v_i=Q_{1-d}/Q_d$. The presentation `hom_qsc_polynomial` specifies
  the images of both indeterminates. By transporting the polynomial
  differential basis through this equivalence, `hom_qcs_basis` obtains
  the ordered basis $(du_i,dv_i)$ over $A_i$. The determinant functional
  and the wedge of a basis give inverse maps by the universal property of
  the exterior power and extensionality on alternating maps. Thus
  `homQcsFrame` is an equivalence from $A_i$ to the determinant module,
  sending $1$ to $w_i=du_i\wedge dv_i$.
* **Restriction.** The construction `homQcsRes` uses
  `KaehlerDifferential.map` and the universal alternating map over
  the target algebra. The identity `hom_qcs_res` computes restriction
  on ordered wedges. In particular `hom_qcs_rational_frame` identifies
  the image through `homQscChartIso` with the exact form `homQccForm`
  of [#63](../Manin/HomQuadricCanonicalCover.lean).
* **Cartier ideal.** The pullback square `hom_qps_diagonal` and
  `hom_qps_diag_kernel` give $I_i=(f_i)$ for
  $f_i=(P_0Q_1-P_1Q_0)/(P_cQ_d)$. The ring $A_i$ is a domain, and
  `hom_qcs_nonzero` proves that $f_i$ is nonzero. Multiplication by $f_i^n$
  gives `homQcsIdealFrame`, an equivalence from $A_i$ to $I_i^n$.
  Its inverse functional `homQcsCartier` multiplies by $1/f_i^n$ in the
  rational model by `hom_qcs_rational_cartier`. This gives the local
  frames for $D$ and $2D$ at $n=1,2$. The functional is integral on its
  domain even at points of the diagonal.

## Transition functions and the affine maps

Take the convention $e_j=g_{ij}e_i$. For $j=(c',d')$ set
$U_{ij}=(P_{c'}/P_c)(Q_{d'}/Q_d)$ and $\epsilon_i=(-1)^{c+d}$.
The unit `homQcsUnit` has inverse given by the reversed denominator.
The equation $L(f_i)=U_{ij}R(f_j)$ in `hom_qcs_cartier_change`
therefore gives $U_{ij}$ for the change of frame of $\mathcal O(D)$.

For $xy=1$ in any commutative $k$-algebra the derivation rule gives
$dy=-y^2 dx$. Applying this to each changed coordinate and preserving
the order in the wedge gives

$$
R(w_j)=J_{ij}L(w_i),\qquad
J_{ij}=\epsilon_i\epsilon_j U_{ij}^{-2}.
$$

`hom_qcs_regular_change` proves this for all sixteen ordered pairs,
including self-intersections. The localization in `hom_qsc_localization`
takes the differential basis to a basis over $B_{ij}$, so
`hom_qcs_overlap_frame` proves that the old wedge still generates freely.
No unselected coordinate is inverted.

The module isomorphism `homQcsAnti` takes a functional $a_i$ on the
determinant to $b_i$ on $I_i^2$ by
$b_i(f_i^2)=\epsilon_i a_i(w_i)$. Its construction dualizes a composition
of linear equivalences. On the intersection the equality
$R(a_j(w_j))=J_{ij}L(a_i(w_i))$ is equivalent to
$R(b_j(f_j^2))=U_{ij}^{-2}L(b_i(f_i^2))$ by `hom_qcs_anti_change`.
This checks both directions of compatibility.

For the sheaf map, `homQcsSection` applies a localized linear map at
each prime. A local fraction $m/s$ goes to the fraction with the same
denominator and numerator the image of $m$. This preserves local
representability and commutes with restrictions inside each affine.
`homQcsTilde` verifies the inverse on sections and packages these maps
as a sheaf isomorphism. Applying it to `homQcsAnti` gives the displayed
affine result.

The stronger result `hom_qcs_overlap_sheaf` constructs two trivializations
of the determinant over $B_{ij}$ by the restricted wedges, and two
trivializations of the same ideal $(L(f_i)^2)$ by $L(f_i)^2$ and
$R(f_j)^2$. Applying the signed dual formula in each pair of frames
gives **equal isomorphisms of associated sheaves on**
$\operatorname{Spec} B_{ij}$ by `hom_qcs_sheaf_eq`. This argument
compares the two formulas directly on the common ring and uses
`hom_qcs_dual_frame` to check equality on all functionals.

## Scope and remaining scheme bridge

The statements distinguish two kinds of restriction. Inside each
$U_i$ the isomorphism acts on all open subsets. Between the different
affine schemes $U_i$ and $\operatorname{Spec} B_{ij}$ the transition proof
uses the ring maps, regular differential modules and associated sheaves
constructed directly over the intersection ring. To obtain a global
isomorphism $\omega_X^{-1}\simeq\mathcal O_X(2D)$ in `(homQpsX k).Modules`
one still needs the following identifications and descent.

1. Identify the restrictions of the relative canonical sheaf and the
   dual of the square of the diagonal ideal sheaf with the two displayed
   affine associated sheaves.
2. Give natural isomorphisms comparing restriction of the associated
   sheaf along each localization $A_i\to B_{ij}$ with the associated
   sheaf of the localized module. Identify the comparison maps on
   exterior squares and duals with the regular frame calculations above.
3. Transport the affine maps to the common restrictions and descend
   the resulting equality of sheaf morphisms through the open cover.

The pinned [affine associated sheaf](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/AlgebraicGeometry/Modules/Tilde.lean)
constructs the sheaf and compares its stalks with localizations. I found
no ready-made canonical sheaf, Cartier bundle, or combined restriction
comparison for these operations in that algebraic geometry API.
The global isomorphism and its Picard-class consequence remain open.
No class equality in `HomQpgCech` is used to infer a sheaf isomorphism.

## Inputs and checks

The source pins are #48 `c7b486b`, #63 `78ba8a7`, #64 `473d328`,
#68 `30e46c3`, #69 `9811450`, and bootstrap `ddcdc75`.
Lean is 4.19.0 and Mathlib is `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

With the pinned dependencies on `LEAN_PATH`, direct compilation of the
module by `lake env lean -j2` to a scratch object passed without warnings.
A separate importing file ran `#check` and `#print axioms` on all 69
declarations, including all 33 theorems. The only reported axioms were
`propext`, `Classical.choice` and `Quot.sound`. The source scan for
`sorry`, `admit`, `axiom`, `native_decide` and `unsafe` was clean.
These checks cover the module and its imported dependencies. Shared
library integration and the full project audit are separate.
