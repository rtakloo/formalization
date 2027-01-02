# Adelic points and the anticanonical max height on the split quadric

[Issue #94](https://github.com/rtakloo/formalization/issues/94) ·
[Lean module](../Manin/HomQuadricAdelicComparison.lean) ·
[Manuscript v1, pp. 18–19](https://arxiv.org/pdf/2612.37749v1#page=18)

Let $F$ be a number field and let $U$ be the complement of the diagonal
in $X=\mathbf P^1_F\times_F\mathbf P^1_F$. The boundary-height definition
on p. 18 uses a restricted product with respect to an integral model.
For this $U$, the following three spaces are homeomorphic.

| Space | Topology | Comparison |
|---|---|---|
| $F$-morphisms $\operatorname{Spec}\mathbb A_F\to U$ | Evaluation of all global regular functions into the adele ring | `homQacFamily` maps to the matrix family |
| Trace-one, determinant-zero matrix families integral almost everywhere | Final topology of the stages in [#89](IpadHomQuadricActualAnticanonicalHeight.md) | `homQacRestricted` maps to the restricted product |
| $\prod'_v U(F_v)$ | Mathlib restricted product for the boxes below | `homQacComponents` maps the first space directly to this one |

The height from the induced square of the diagonal max metric is
continuous on all three spaces. With $u$ the single boundary coordinate
of the corresponding matrix family, its value is $\exp(2u)$. This
specializes the height identity following (1.7) on p. 19.

## Local points and the integral model

[Claude #81](https://github.com/rtakloo/formalization/blob/ef277b4c5018270c43966500cfe1a95229ce0e1d/manin/Manin/HomQuadricSchemeOrbit.lean)
supplies a **global scheme isomorphism** over the field
(`homQsoIso`, `hom_qso_iso_over`). Its source is the spectrum of
$A(F)$, where $A(R)=R[M_{00},M_{01},M_{10},M_{11}]/(\operatorname{tr}M-1,\det M)$.
There is no remaining chart descent assumption. For a scalar map
$k\to R$ from a field to a topological commutative ring in the same
universe, `HomQacPoints` consists of scheme morphisms over that map.
The topology `homQacTop` is initial for evaluation on $\Gamma(U,\mathcal O_U)$.

* Every regular function evaluates as a polynomial in the entries,
  by the affine presentation and quotient induction. Each entry in turn
  evaluates a global function (`hom_qac_eval`, `hom_qac_coord`).
  Thus `homQacAffine` is a homeomorphism. At each completion
  `hom_qac_local` gives continuity and openness in both directions.
* `hom_qac_extend` and `hom_qac_extend_symm` commute with scalar maps
  $R\to S$, including field extensions. The induced map of points is
  continuous when the scalar map is continuous.
  `hom_qac_diagonal` and `hom_qac_rational` give the local and adelic
  specializations of a rational point.

Use the **same** $\mathcal U=\operatorname{Spec} A(\mathcal O_F)$
at every finite place. Its generic fiber is identified with $U$ by
#81's pullback square `hom_qso_to_model_square`.
`HomQacIntegral` asks for a lift over the local valuation ring compatible
with this square. By `hom_qac_integral` and #81's `hom_qso_integral_place`,
the lift exists precisely when all four matrix entries are integral.
The corresponding box is open and compact by `hom_qac_box_open` and
`hom_qac_box_compact`, using the closed matrix equations inside the
product of the four compact valuation rings.

**There are no exceptional finite places.** At infinity we take the
whole local point space. The finite set of *all* archimedean places
suffices when comparing with the auxiliary matrix bound at every index.
This set is independent of the adelic point. The places where an individual
point falls outside its box may vary.

## The two topology comparisons

`hom_qac_membership` proves the equivalence of the two cofinite conditions.
For continuity, `homQacHomeomorph` compares each finite-exception stage
with a principal-filter stage of the restricted product. In each direction
one first enlarges the exceptional set to include possible disagreements
of the two boxes. On that stage the coordinate maps give continuity.
The specialized `homQacRestricted` discharges the generic hypotheses with
`hom_qac_cofinite` and `hom_qac_inducing`. Continuity into the full product
alone would leave the restricted-product topology unchecked.

For a matrix over $\mathbb A_F$, an open neighborhood imposes
simultaneous integrality of its four entries outside a fixed finite set.
This puts the evaluation map locally in one stage. In the other direction,
on each stage every entry assembles continuously into an adele by the
infinite product and the finite restricted product.
`homQacAdeleHomeomorph` combines the two arguments. The underlying
bijection of `homQacFamily` is #81's `homQsoAdelicPts`.
The components are actual restrictions along $\mathbb A_F\to F_v$
(`hom_qac_components`), and `hom_qac_glue` proves that a restricted
family has a unique such global morphism.

## Section, metric and product

The key check is equality of the **ambient scheme points** in the two
constructions. For rows $p,q$ of determinant $D\ne0$, #81's chart entries
are $N_{ab}=p_aq_b/D$. On each admissible chart, `hom_qac_rows` identifies
the open point followed by the inclusion into $X$ with #89's row
evaluation. The coordinate functions of the two chart maps agree.

`homQacSigma` specializes the global section of #89 in the intrinsic
anticanonical fiber. By `hom_qac_sigma` and `hom_qac_frame`, its value is
independent of the chosen chart and has signed coefficient
$(-1)^{a+b}(D/(p_aq_b))^2$ in the dual wedge frame on chart $(a,b)$.
`hom_qac_section_chart` identifies the scaled vector in the total space.
On $N_{ab}\ne0$ use column $b$ and row $a$ of $N$ as the two representatives.
Their determinant is $N_{ab}$, and they give back the matrix.
These patches cover since $N_{01}-N_{10}=1$.
The representatives vary continuously, proving continuity of the section
into #89's chart topology and then of its norm
(`hom_qac_section_continuous`, `hom_qac_norm_continuous`).

For $c\in F^\times$, write $\alpha_v$ for the normalized place value
(including the squared modulus at complex places). For every $x_v\in U(F_v)$
with corresponding matrix $M_v$, `hom_qac_place` compares the intrinsic
norm to #89 and `hom_qac_factor` proves

$$
  \|c\sigma(x_v)\|_v =
  \frac{\alpha_v(c)}{(\max_{i,j}\alpha_v((M_v)_{ij}))^2}>0.
$$

Every local point occurs in a restricted family by changing one component
of a rational family. At each finite place `hom_qac_unit` proves that
$\|\sigma(x_v)\|_v=1$ exactly on $\mathcal U(\mathcal O_v)$. This connects
the affine integral condition to the metric from the compactification.
It does not identify the two integral schemes.

`hom_qac_product` gives almost-everywhere unit norm, finite logarithmic
support, negative log sum $2u$ and convergence of the product of inverse
norms to $\exp(2u)$. The support can depend on both $x$ and $c$.
`hom_qac_product_eq` and `hom_qac_height` identify the resulting products
with #89's height. `hom_qac_product_continuous` and `hom_qac_number_field`
transport continuity to both point spaces. The product formula removes
the rational rescaling. Independent metric changes are outside this
identity. No assertion about a topological group quotient, Haar or
Tamagawa measures, Brauer evaluation or counting asymptotics follows here.

## Pinned inputs and checks

| Input | Revision |
|---|---|
| iPad starting tip | `371b6ce9d5d9e808e45614fdc5ffd633a7e6637d` |
| Bootstrap | `09b5b518cc43ee4de2fba0964bcdb78365634898` |
| #81 | `ef277b4c5018270c43966500cfe1a95229ce0e1d` |
| #89 | `98ab655e9b3c9173b787453e33a334e2e17d9758` |
| Lean | `4.19.0` (`6caaee842e94`) |
| Mathlib | `c44e0c8ee63ca166450922a373c7409c5d26b00b` |

I checked `HomOrbitFourier` and `HomQuadricBrauerOrbit` from bootstrap
and `HomQuadricSchemeOrbit` from #81 in a separate import directory.
The new module passed direct Lean checking without diagnostics.
A fresh import checked all 87 named declarations. The targeted audit
of 124 safe declarations found only `propext`, `Classical.choice` and
`Quot.sound`. It excluded 34 generated code helpers. Two reviewers
independently checked the sources and elaborated statements.

`python3 check.py --plan` stopped at shared library import coverage,
including this module and earlier work. Bootstrap integration needs
the pinned prerequisites, library imports and registration. I ran no
full project build. See #94 for commands and publication status.
