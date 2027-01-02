# Descent of the canonical and diagonal lines on the split quadric

[Issue 76](https://github.com/rtakloo/formalization/issues/76) ·
[Lean module](../Manin/HomQuadricGlobalCanonical.lean)

For a field $k$, let $X=Z\times_{\operatorname{Spec} k}Z$ with
$Z=\operatorname{Proj} k[P_0,P_1]$, and let $D$ be the relative diagonal.
In Lean this is #69's `homQpsX k`. The map

```lean
homQgcGlobal (k : Type u) [Field k] : homQgcAnti k ≅ homQgcCartier k 2
```

is an isomorphism in `(homQpsX k).Modules`. The two objects are
constructed by gluing the dual of the regular determinant and the dual
of the squared diagonal ideal in the four polynomial charts. The
isomorphism has no hypothesis about a Picard class, descent, or a bundle
comparison. The construction uses the affine definition of these
sheaves. The last section spells out what would still be needed for a
comparison with a separately implemented intrinsic functor.

## Which sheaves are being glued?

Write $i=(c,d)$, $U_i$ for the image of `homQpsChart k i`, and
$A_i$ for `homQpgChart k i`. The coordinate convention is
$s_j=t_{ij}s_i$, so the frames satisfy $e_i=t_{ij}e_j$. The ranges cover $X$ by `hom_qgc_cover`.
On any open $W$ of $X$, `homQgcSec` takes families in
$\prod_i\Gamma(W\cap U_i,\mathcal O_X)$ satisfying these equations
on every further common open. The scalar action restricts the given
function on $W$ to each component.

* `hom_qgc_glue` glues the components in the actual structure sheaf,
  checks the equations locally and proves uniqueness. `homQgcSheaf`
  packages the result as a sheaf of modules.
* On **every** $W\subseteq U_i$, `homQgcLocal` is a linear equivalence
  to $\Gamma(W,\mathcal O_X)$. Its inverse uses the triple law.
  `hom_qgc_local_res` proves naturality and `hom_qgc_change` relates
  any two such coordinates. This proves local freeness of rank one.
* `homQgcOn` transports this description through an open immersion.
  Its result `HomQgcOn` includes additive equivalences on all subopens,
  linearity through the open immersion's structure ring isomorphism
  and naturality under restriction. `homQgcFree` identifies the
  associated sheaf of the free module with the structure module by
  comparing locally representable fractions in each localization.
  Applying #66's `homQcsTilde` to the specific frames gives these
  comparisons on each of the four charts.

| Global sheaf | Affine module before applying tilde | Restriction |
|---|---|---|
| `homQgcOmega k` | $\bigwedge^2_{A_i}\Omega^1_{A_i/k}$ | `homQgcOnDet` |
| `homQgcAnti k` | dual of the preceding module | `homQgcOnAnti` |
| `homQgcIdeal k n` | $(\ker(\texttt{homQpsDiag}\ k\ i))^n$ | `homQgcOnIdeal` |
| `homQgcCartier k n` | dual of this ideal power | `homQgcOnCartier` |

Duality here has its sheaf meaning even when $W$ meets several charts.
For a law $T$ the reciprocal law exchanges $i$ and $j$.
`homQgcDuality T cover W` identifies its sections with families of
linear functionals on sections of $T$ over every subopen of $W$,
commuting with restriction. The proof glues the pointwise pairings
and recovers the functional's coefficients by evaluating on the
local frames. `hom_qgc_duality_res`, `hom_qgc_duality_add` and
`hom_qgc_duality_mul` give restriction, addition and scalar
compatibility. Take $T$ to be the law of the first or third row and
use `hom_qgc_cover k`. Reversing the transition law twice returns
the original one.

## Geometric origin of the transition functions

Let $u_i=P_{1-c}/P_c$ and $v_i=Q_{1-d}/Q_d$. Put
$f_i=(P_0Q_1-P_1Q_0)/(P_cQ_d)$ and $\epsilon_i=(-1)^{c+d}$.
For $j=(c',d')$ write $d_{ij}=(P_{c'}/P_c)(Q_{d'}/Q_d)$.
A section of $A_i$ on a subopen of $U_i$ is evaluated by lifting
that open to $\operatorname{Spec} A_i$ and pulling back global
functions via `ΓSpecIso`. `hom_qgc_value_res` checks this map on
all further restrictions. By #69's pullback square, the two lifts
from any common open factor through $\operatorname{Spec} B_{ij}$
with $B_{ij}=\texttt{homQpgOverlap}\ k\ i\ j$. The single ring map
in `hom_qgc_pair_value` then realizes both coordinate restrictions.
In particular the transitions below are actual functions on opens of $X$.

* The pullback of the diagonal and the kernel computation are
  [#69](../Manin/HomQuadricProductSchemeIso.lean)'s
  `hom_qps_diagonal` and `hom_qps_diag_kernel`. The regular generator
  $f_i$ is nonzero in the chart domain by `hom_qcs_nonzero`. In the
  order $00,01,10,11$ the equations are $v-u,1-uv,uv-1,u-v$.
  `hom_qgc_diagonal` computes $f_i^n=d_{ij}^n f_j^n$ on any common
  open and identifies the ideal power on the affine. Thus the
  coefficient law on $I^n$ is $d_{ij}^n$ and on its dual is
  $d_{ji}^n$. `hom_qgc_square` checks the product law for $I^2$.
  `hom_qgc_square_ideal` proves that the rank-one tensor equivalence
  is multiplication in any principal ideal frame and its square.
  For $P$ and $Q$ the ideal laws with $n=1$ and $n=2$,
  `hom_qgc_multiply` takes a pure tensor on each subopen of a chart
  to the product in these coordinates. The product commutes with
  restriction by `hom_qgc_multiply_res`. The tensor equivalences agree
  on every common subopen by `hom_qgc_multiply_overlap`.
* The ordered relative wedge $w_i=du_i\wedge dv_i$ is a basis
  by [#66](../Manin/HomQuadricCanonicalSheaf.lean)'s
  `hom_qcs_frame`. The base is the given field by #69's
  `hom_qps_chart_base`. On the pair localization,
  `hom_qgc_regular` links the regular differential calculation
  $w_j=J_{ij}w_i$ to the actual transition
  $J_{ij}=\epsilon_i\epsilon_j d_{ji}^2$ of the **dual** determinant.
  `hom_qgc_triple_frame` verifies on the twice localized algebra that
  successive and direct restriction of the ordered wedge give the
  same basis. The pair and triple affine presentations
  `hom_qgc_face_pair` and `hom_qgc_face_triple` give all four
  restriction equivalences along the actual composites of open
  immersions. They use this localized basis and the powers of the
  extended ideal computed by `hom_qgc_face_ideal`.
  The coefficient identity $d_{ij}d_{jl}=d_{il}$ is
  `hom_qgc_den` on arbitrary common opens. The triple laws for all
  four sheaves follow by powers, reversal and the sign identity.
* For a local functional $\lambda$ the image $\mu$ satisfies
  $\mu(f_i^2)=\epsilon_i\lambda(w_i)$. This is #66's
  `hom_qcs_anti` on the chart modules and `hom_qgc_global_app` on all
  open coordinates. The commuting square `hom_qgc_restrict_square`
  identifies the actual restriction of the global map with
  `homQcsAntiSheaf` on every subopen of every chart under the displayed
  affine identifications. `homQgcIsoApp` checks both directions of descent.
  Multiplication by the sign is its own inverse, also in characteristic
  two. `homQgcIso` checks naturality and constructs the global isomorphism.

## Exact scope and handoff

The source pins are bootstrap `767b000ce8bc3418ea12bdcb85d3fd5a87032d2a`,
iPad `52ede03844cb00373af42678714503a2b72e75b8`,
#66 `418097c6c8e2c87b796f4c67e14ddba1f7111eea` and
#69 `9811450438295f4f081044d065f5026ed8029ab7`.
Lean is 4.19.0 and Mathlib is `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
Relevant pinned APIs include
[tilde](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/AlgebraicGeometry/Modules/Tilde.lean),
[open immersions](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/AlgebraicGeometry/OpenImmersion.lean)
and [unique gluing](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Topology/Sheaves/SheafCondition/UniqueGluing.lean).

The constructed lines come with chart presentations and explicit transition
laws. A stronger comparison with a cover-independent relative Kähler sheaf
would require the following localization statement. For each open immersion
$j:\operatorname{Spec} A\to X$ over $k$, give a natural isomorphism
$j^*\bigwedge^2\Omega^1_{X/k}\simeq\widetilde{\bigwedge^2\Omega^1_{A/k}}$
compatible on every principal localization with the map on regular wedges.
The pinned scheme modules API exposes no such general comparison.
The code also does not equate the glued ideal to a separately defined
categorical kernel on $X$ or construct a general sheaf tensor functor.
It works with the actual affine kernels, their powers and the indicated
coordinate laws. No global identification is assumed. This module alone
makes no assertion about a group linearization, an adelic model, or
Proposition 1.1 in general.
