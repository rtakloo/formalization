# The Picard group of the split quadric off the diagonal

[Issue #88](https://github.com/rtakloo/formalization/issues/88) ·
[Lean module](../Manin/HomQuadricOpenPicard.lean) ·
[Picard group of the product](IpadHomQuadricAffinePicard.md) ·
[Cartier diagonal](IpadHomQuadricDiagonalIdeal.md)

For any field $k$, set $X=\mathbf P^1_k\times_k\mathbf P^1_k$ and
$U=X\setminus\Delta$. Restriction of invertible sheaves gives the exact
sequence

$$
0\longrightarrow\mathbf Z\xrightarrow{\,m\mapsto[\mathcal O_X(m\Delta)]\,}
\operatorname{Pic}(X)\xrightarrow{\,j^*\,}\operatorname{Pic}(U)
\longrightarrow 0.
$$

In the bidegrees of #84 these maps are $m\mapsto(m,m)$ and
$(a,b)\mapsto b-a$. Thus the first-row tautological line of bidegree
$(-1,0)$ restricts to a generator of degree $+1$. The proof includes
extension of **every** invertible sheaf on the actual open subscheme.
No general divisor extension theorem is assumed.

## The restriction sequence in Lean

* `homQopU` takes the open complement of the range of the closed
  diagonal immersion. `hom_qop_basic` computes its intersection with
  each product chart from the support of the kernel. The equation
  agrees with #87 by `hom_qop_eq`. The results `hom_qdi_kernel` and
  `hom_qdi_regular` identify a principal ideal with regular generator
  on each chart and its subopens. The diagonal is integral
  (`hom_qon_line`, `hom_qon_diagonal`).
* `homQodDiagonal` is the class of the dual of that ideal. In each
  frame the inclusion section has coordinate the chart equation.
  `hom_qod_data` compares the two transition functions by multiplying
  by the equation in the other frame and cancelling this non-zero-divisor
  on the overlap. This works even along the divisor. `hom_qod_degree`
  gives $(1,1)$ and `hom_qop_boundary` gives injectivity on powers.
* For an open immersion $j$, `homQorFunctor` for the inclusion of the
  open sends $M$ to the sheaf $W\mapsto M(jW)$. The quotient
  `HomQorPic` uses local rank one at each point and ordinary sheaf
  isomorphisms. `homQopRestriction` is this operation on classes.
* `hom_qop_surjective` and `hom_qop_kernel` give the last two
  exactness assertions. `homQopQuotient` identifies the quotient by
  powers of the actual diagonal with the intrinsic group of the open.
  `homQoqDiagonalQuotient` gives the integer-lattice quotient.
  `homQopDegree`, `hom_qop_restrict`, `hom_qop_row` and
  `hom_qop_basis` give the degree formula and unique expression as a
  power of the restricted row. The normalized first-row transitions
  themselves are checked in `hom_qgp_row`.

## Why the Čech computation applies to arbitrary sheaves

1. On each chart, pair and triple intersection, pass to the principal
   open obtained by inverting the restricted diagonal equation.
   `homQopLift` embeds its section ring in the common function field.
   `hom_qop_nat` checks compatibility with restriction, including the
   three faces of a triple intersection. Clearing a power of the equation
   gives exactly the chart and pair subrings used by `homQpgU4`
   (`hom_qop_chart` and `hom_qop_pair`).
2. On the four affine chart opens in $U$, #84 gives invertible section modules.
   `hom_qpg_open_trivial` and `hom_qpi_frame` provide generators.
   The affine reconstruction of #84 makes their coordinates natural on
   all subopens (`hom_qof_frames`). These frames are obtained **after**
   taking an arbitrary locally free rank-one sheaf.
3. Evaluate transition units in the common field (`homQopZ`).
   `hom_qop_unit` lifts both a chart unit and its inverse.
   `hom_qop_gauge` then identifies equality with a restricted Čech
   class with the existence of actual chart changes of frame. It uses
   injectivity on each pair and restricts the equality to every subopen.
4. Lift the Čech class by `hom_qpg_res_surjective` and `hom_qpi_onto`.
   Lift the change of frame by step 3 and glue by `hom_qor_lift`.
   Conversely `hom_qor_equiv` reads an actual isomorphism of two
   restrictions as such a change of frame. Hence `hom_qpg_open_equiv`
   tests equality of restrictions by the single integer $b-a$.
5. `HomQoqExact` separates these two statements from the group
   construction. `hom_qop_exact` proves both over every field.
   Transport of the group law along the resulting bijection agrees
   with sheaf tensor product. `hom_qoq_exists` and `hom_qoq_mul`,
   applied to `hom_qop_exact k`, construct a universal pairing and
   identify the class of **any** universal pairing. The universal
   property tests maps to arbitrary module sheaves on the open.

## Local hypotheses

`hom_qon_integral` and `hom_qon_complement` prove integrality of $X$
and $U$. For either scheme, `hom_qon_poly` identifies each stalk with
a prime localization of a polynomial ring over $k$ in two variables.
Apply it to the identity of $X$ or to the inclusion of $U$.
`hom_qon_stalk` proves the stalk is a Noetherian integrally closed
domain. For the classical regularity check, polynomial rings over a
field are regular by [Stacks, Proposition 10.114.2](https://stacks.math.columbia.edu/tag/00OQ)
and all their prime localizations are regular local rings by
[Stacks, Lemma 10.110.8, (2) ⇒ (4)](https://stacks.math.columbia.edu/tag/00OE).
This last inference is explanatory mathematics outside Lean. No
regular-local-ring predicate or regularity input enters the extension proof.

## Relation to the manuscript

[arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1), Proposition 1.1,
pp. 13–14, writes (1.1) for geometric Picard groups. Taking $k=\bar F$
gives its boundary-to-open Picard calculation for this split model.
The two rulings, diagonal and row all have split representatives over
$F$. The result over each field does not formalize Galois descent or a
sequence of Galois modules.

The torus case lies outside (H), as the table on p. 63 and the argument
on p. 64 make explicit. The height coordinates on pp. 64–65 allow
connected stabilizers. For the ordered standard rows and the right
action of $\operatorname{diag}(t,t^{-1})$, `hom_qop_character` matches
the restriction degree with the exponent on the corresponding
field-valued twist in `hom_qpg_fiber_character`. The diagonal has
exponent zero and the first row has exponent one. This gives the
single extra character coordinate, with the minus sign in (13.2)
coming from the negative logarithm of the norm. This comparison
does not construct the quotient-scheme orbit isomorphism, a general
linearization theorem, a Brauer group calculation, or any period or
Tamagawa mass formula.

## Reproduction and integration

* Bootstrap `eca77ac814b8266a9284d2ebc764dfd171db724c`, iPad base
  `be03b6621c9d96882295b3608b344357ccd4d605`, #84
  `c90eafba2361a48fe28e374b965d4b8aebde971b` and #87
  `df046e530d74bdda4c38795dac163883d2f4360d`.
* Lean 4.19.0 (`6caaee842e94`), Mathlib
  `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
* The only direct import is `Manin.HomQuadricDiagonalIdeal`.
  Targeted checks and independent reviews are reported on #88.
  Bootstrap owns shared imports and registration. No full build was run.
