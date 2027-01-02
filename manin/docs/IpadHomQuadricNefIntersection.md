# Projection degrees and the nef test on the split quadric

[Issue #105](https://github.com/rtakloo/formalization/issues/105) ·
[Lean module](../Manin/HomQuadricNefIntersection.lean) ·
[Closure calculation](IpadHomQuadricEffectiveCone.md)

**Partial checkpoint.** The calculation with pushforwards of curves is
unconditional for the stated curve type. The comparison with a degree
function of restricted invertible sheaves has explicit hypotheses.
The construction of that degree and the two projection formulas remain open.

## Curves and degrees

Let $k$ be any field and $X=\mathbf P^1_k\times_k\mathbf P^1_k$.
A `HomQniCurve k` consists of a closed immersion $i:C\to X$ of an
integral scheme with two explicit dimension conditions.

* There is a point distinct from the generic point. Every strict
  specialization starts at the generic point.
* The actual structure morphism $C\to\operatorname{Spec}k$ makes
  $k(C)$ a finitely generated **field** extension of $k$ of
  transcendence degree one. Finite generation here means generation as
  an intermediate field, allowing denominators.

The first condition expresses dimension one by specialization chains.
The second is the usual function-field characterization for varieties.
The Lean proof records both. It does not derive the second from the first
for every closed subscheme of $X$.

For $f_j=\pi_j\circ i$, the integer $d_j$ is zero if the generic point
of $C$ maps away from the generic point of $\mathbf P^1$. Otherwise the
map on the generic stalks induces a field inclusion, and
$$
 d_j=[k(C): f_j^*k(\mathbf P^1)].
$$
This counts inseparable degree as well. The definition `homQniDegree`
requires finiteness whenever the generic point maps to the generic point.
The theorem `hom_qni_positive` detects exactly this case.

The proof of finiteness has three steps.

1. `hom_qni_base_comp` checks composition on the ground field using the
   stalk maps. The chart at zero identifies the generic stalk of
   $\mathbf P^1$ with the fraction field of $k[t]$, compatibly with $k$
   (`hom_qni_chart_field`).
2. In the resulting tower, additivity of transcendence degree gives
   transcendence degree zero for the top extension. A finite set of field
   generators over $k$ still generates over the middle field. These
   generators are algebraic, hence give a finite extension
   (`hom_qni_tower`).
3. Applying this to each projection gives `hom_qni_finite_fst` and
   `hom_qni_finite_snd`. No degree of a projection is an input to the
   curve structure.

## The calculation

For the class of a line bundle $L$ with intrinsic Picard coordinates
$(a,b)$ from #84, `homQniIntersection` evaluates
$$
  I(L,C)=a d_1+b d_2 .
$$
This defines a pairing by pushforward of the fundamental cycle to each
projective line. The coefficients come from the morphisms of schemes.
Additivity on the actual Picard group is `hom_qni_mul`.
The real extension `homQniReal` agrees on integral classes by
`hom_qni_real`.

Take the point $o$ given by evaluation at zero on an affine chart.
The two maps $x\mapsto (x,o)$ and $y\mapsto(o,y)$ are closed immersions.
Indeed, each is a section of a separated projection. Separatedness
follows from the diagonal closed immersion of #87. Integrality of
$\mathbf P^1$ comes from #88 and `hom_qni_line` checks its dimension
using the two affine charts and maximality of nonzero primes in $k[t]$.
All three test curves meet the function-field condition. The projections
are identities or constant maps. The latter miss the generic point
since $t$ is nonzero but evaluation at zero kills it.

| Class | $\mathbf P^1\times\{o\}$ | $\{o\}\times\mathbf P^1$ | Diagonal |
|---|---:|---:|---:|
| $(1,0)$ | 1 | 0 | 1 |
| $(0,1)$ | 0 | 1 | 1 |
| $\mathcal O_X(\Delta)$ | 1 | 1 | 2 |

The rows in `hom_qni_table` use the divisor classes in the first column.
The class $(1,0)$ is the first projection's fiber class, so the first
numerical column is the *other* ruling. The diagonal row uses the
dual of the actual diagonal ideal. In particular $I(\Delta,\Delta)=2$.

The real test `homQniNef` quantifies over all the indicated curves.
Nonnegative coordinates suffice by nonnegativity of the projection
degrees. Necessity follows separately from the two ruling embeddings.
Thus `hom_qni_quadrant` gives the quadrant and `hom_qni_nef` identifies
it with the closed conical hull of ample classes in #103.

No geometric irreducibility, smoothness, separability or algebraic
closedness is required. The proof works again over any extension
$K/k$ in the same universe. The theorem `hom_qni_extension` uses the
coefficient substitution on Picard classes from #93, which preserves
bidegrees. Taking $K=\bar k$ tests all integral curves over that field
with the recorded function-field condition. This argument never
requires a particular integral $k$-curve to stay integral after extension.
It does not compare individual curve degrees across base change.

## Restricted sheaves and the remaining theorem

For any morphism $i:Y\to X$, `homQniPullIso` identifies Mathlib's actual
pullback of a twist with the line glued by its pulled-back transitions.
The proof uses the adjunction comparison in #95. Theorem
`hom_qni_pull_rank` proves that every restricted invertible sheaf is
locally free of rank one. Multiplication in the pulled-back frames
satisfies the tensor product universal property against every module
sheaf on $Y$ by `hom_qni_tensor`. This works for all integral twists,
including negative coordinates.

The missing result is a construction, for each `C : HomQniCurve k`,
of the usual degree of line bundles on $C$ with a proof of
`HomQniComparison C d`. In Lean, $d$ is defined on all module sheaves
and is invariant under isomorphism. Its values off invertible sheaves
can be set to zero. The other requirements are additivity for tensor
products of invertible sheaves and the two equalities
$$
 \deg_C(i^*\mathcal O_X(1,0))=d_1,\qquad
 \deg_C(i^*\mathcal O_X(0,1))=d_2 .
$$
One way to finish would be to construct the degree by Euler
characteristic and prove the Cartier divisor formula. For an effective
Cartier divisor $D$ on $X$ meeting $C$ properly, the formula should give
$$
 \deg_C(i^*\mathcal O_X(D))=
 \sum_{p\in C\cap D}[\kappa(p):k]\,
 \operatorname{length}_{\mathcal O_{C,p}}(\mathcal O_{C,p}/(g_p)),
$$
where $g_p$ is the restricted local equation. For a dominant projection
one must compare the length of a fiber with the full extension degree.
For a constant-image projection one may use a fiber avoiding its image.
This length formula and the requisite identification of the two twists
with the corresponding hyperplane pullbacks are still open. Self-intersections
are not proper intersections and must use line bundle degree.

Given the comparison, `hom_qni_add` proves additivity on twists and
`hom_qni_restriction` transports the resulting formula to every invertible
sheaf via a pulled-back isomorphism. The conditional theorem
`hom_qni_restricted_criterion` then identifies nonnegative restricted
degrees with membership in the cone of #103. No assumption about nefness
appears in `HomQniComparison`. The construction of a numerical degree
invariant of the restricted sheaf alone remains necessary even for the
intersection table to be read in that convention.

## Pinned inputs and verification

| Source | Revision |
|---|---|
| iPad starting tip | `eadee92f8e5b2948f271c40477930d032465882a` |
| Bootstrap | `0e41c91017bddbe044f04ab4d9bccef338ec1774` |
| #84 | `c90eafba2361a48fe28e374b965d4b8aebde971b` |
| #86 | `df251497e68f3e7098e826310b0fb4b059091123` |
| #87 | `df046e530d74bdda4c38795dac163883d2f4360d` |
| #88 | `75d951f9278b6a0782dbe1739692854306678b10` |
| #89 | `98ab655e9b3c9173b787453e33a334e2e17d9758` |
| #93 | `716af71ee734441171493ddd76269b1ddeee86e2` |
| #95 | `42d22100538b32b80e6d18c474e7c9859efbfe45` |
| #103 | `66322991bb380f8cea0e79e9ddf1b734c4288f60` |
| Mathlib | `c44e0c8ee63ca166450922a373c7409c5d26b00b` |

Direct project imports are #103, #95 and #93. The targeted command
uses Lean 4.19.0 with the project dependencies already compiled.

```sh
lake env lean -j1 -o "$LEAN_PATH/Manin/HomQuadricNefIntersection.olean" Manin/HomQuadricNefIntersection.lean
```

The issue records type, axiom and source checks and independent review.
Shared imports and register entries are left to bootstrap.
