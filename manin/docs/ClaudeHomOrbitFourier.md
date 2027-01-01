# Lemma 13.3: orbit weights and the Brauer sum

Issue: [rtakloo/formalization#10](https://github.com/rtakloo/formalization/issues/10). Lean file: [HomOrbitFourier.lean](../Manin/HomOrbitFourier.lean). Source: [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1), p. 67. TeX lines refer to `Manin-tori.tex`.

**This is a reduction. Lemma 13.3 is not proved for algebraic groups.** The Hasse principle, the exact sequence for the pairing, the mass formula and integral transitivity are hypotheses. The pairing is not identified with the Brauer evaluation.

**Bootstrap integration note.** The conditional model and its registered theorem rows are imported in bootstrap. The proposal block below is historical. An independent mathematical referee found no circularity in the coefficient-one formula: `HomMass` assumes scalar (13.7), while `HomPairing.exact` assumes global-to-local cohomological exactness, with no orbit identity in either. [CTX Theorem 3.1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/A1E1F435071199BA7121C9CAC43C2AA4/S0010437X0800376Xa.pdf/brauer-manin-obstruction-for-integral-points-of-homogeneous-spaces-and-representation-by-integral-quadratic-forms.pdf#page=12) is the source for the latter exactness; applying it to the actual stabilizer remains open. The actual Br(U), Tamagawa and restricted-product identifications remain open, so `hom-brauer-orbits` is not checked.

## The claim

Lemma 13.3 (`lemm:orbits`, TeX 4081–4089): for a connected stabilizer H, Br_U is finite and, for y in U(𝔸),

Σ_{z ∈ U(F)/G(F)} τ(G_z) 1_{Ω_z}(y) = Σ_{b ∈ Br_U} e_b(y).  (13.6)

`HomBrauerBridge.lean` and `HomPeriodApplication.lean` take this as the hypothesis `horb`. Here it is derived from statements about cohomology and integral points.

## The model

| Lean | Manuscript |
|---|---|
| `S`, `G`, `X` | Gal(F̄/F), G(F̄), U(F̄), with G(F̄) transitive on U(F̄) |
| `S' v`, `G' v`, `X' v`, maps `r`, `f`, `q` | The same at v, restriction to a decomposition group, and the inclusion of F̄ in F̄_v |
| `fixedPoints S X`, fixed elements of `G` | U(F), G(F) |
| `homRationalOrbit`, its quotient | U(F)/G(F) |
| `HomH1 S K` | H¹(F, K), by locally constant cocycles |
| `homKernel h z` | ker¹(F, G_z), localization at all places |
| `HomAdelic M` | U(𝔸): local points, integral at almost all places |
| `homAdelicOrbit h M C z`, `homOrbitSet` | Ω_z = z·G(𝔸), for the restricted product over the subgroups `C v` |
| `pair v b`, `homEval h o pair b` | Local pairing of H¹(F_v, H) with Pic(H), and its product over all v |
| `τ` | z ↦ τ(G_z), a function on rational orbits |

The action is on the left. The right action of the paper is z·g = g⁻¹ • z. There are no finiteness assumptions on the groups `S`, `G`, `X`; only `B` is finite.

## What is proved

1. `hom_class_iff`, `hom_class_surjective`: two rational points have the same class in H¹(F, G_z) exactly when they are in one G(F)-orbit. A cocycle which is a coboundary in G comes from a rational point.
2. `hom_localize_class`: the class localizes to the class of the local point.
3. `hom_near_equiv`: with the Hasse principle, the rational orbits everywhere locally in the orbit of z are in bijection with ker¹(F, G_z). This is the parametrization in Step 2 (TeX 4110–4119), for each z, without twisting.
4. `hom_adelic_iff`: y is in Ω_z exactly when y_v is in z·G(F_v) at every v. The adelic group element is constructed.
5. `hom_orbit_support`: y is orthogonal to `B` exactly when y is in some Ω_z. This is Step 1 (TeX 4091–4108). Reciprocity for rational points is assumed, as one direction of `HomPairing.exact`.
6. `hom_orbit_multiplicity_eq`: only finitely many rational orbits lie in Ω_z. They all have the same weight, and m_Ω·τ(G_z) = #B (the display after (13.7)).
7. `hom_orbit_fourier`: (13.6) in this model. Each `b` has coefficient one. The weight τ(G_z) stays on the orbit side. There is no factor 1/#B.
8. `hom_orbit_fourier_integral`: the integrated formula, by `hom_brauer_orbit_sum`. The hypotheses `horb` and `hτ` of that theorem are discharged.
9. `hom_example_*`: a finite example with two places. All hypotheses of `hom_orbit_fourier` hold, each rational orbit has weight 2, and the sum is 2 on the diagonal and 0 off it. So the support condition is not vacuous. In this example ker¹ is trivial, so it does not test a multiplicity above one. There are finitely many places and localization is the identity, so the integrality conditions are vacuous and the Hasse principle is immediate. It is not arithmetic. `hom_example_fourier` applies `hom_orbit_fourier` to it.

Finiteness of ker¹(F, G_z) and τ > 0 are not separate hypotheses, but `HomMass` contains them, since `Nat.card` of an infinite set is zero. Equality of the weights in one Ω_z follows from `HomMass` and the parametrization.

## Remaining inputs

| Hypothesis | Manuscript and source | Status |
|---|---|---|
| `HomPlaces` | The actual groups, the actions and the choices F̄ → F̄_v. Transitivity of G(F̄) and G(F̄_v), continuity of restriction, smoothness of the Galois action | open, no existing row; proposed below |
| `HomHasse` | Hasse principle for simply connected semisimple G: Kneser, Harder, Chernousov. Stated on cocycles of H¹(F, G) | literature, open |
| `HomPairing.exact` | For connected H, a family of local classes, trivial at almost all v, comes from H¹(F, H) exactly when it is orthogonal to Pic(H). CTX Theorem 3.1 states the relevant exact sequence; an independent reviewer checked its statement, while actual stabilizer specialization remains open | literature, open |
| `HomPairing.zero`, `.add`, `.trivial` | The local pairing is a character in Pic(H), and trivial on the trivial class | open |
| `HomMass` | (13.7): τ(G_z)·#ker¹(F, G_z) = #Pic(H), for each rational z. Sansuc, Kottwitz, Kaletha B.0.4–B.0.5, with inner twisting and the reduction to the reductive quotient. It includes finiteness of ker¹(F, G_z) (Borel–Serre) | literature and application, open |
| `HomIntegral.rational`, `.fixed` | Spreading out; `C v` = G(O_v) | open |
| `HomIntegral.transitive` | G(O_v) is transitive on integral points for almost all v: Lang's theorem and smooth lifting for connected H | open, no existing row; proposed below |
| `Fintype B` | Finiteness of Pic(H) for connected H | open |

**The missing identification on the Brauer side.** `homEval` is the product of local pairings with the transporter class of y_v from the base point. To obtain (13.6) as printed one needs Br_U ≅ Pic(H) (CTX, Proposition 2.10(ii)) and the equality of e_b with this product (the computation behind CTX, Theorem 3.2). Neither is in Lean.

**The missing identification on the weight side.** `τ` is any function that satisfies `HomMass`. It is not defined by a Tamagawa measure. The normalization issue recorded in `LiteratureApplicabilityAudit.md` is not touched.

## Is any hypothesis the conclusion under another name?

`HomHasse` concerns G only. `HomPairing` concerns H¹ of the stabilizer of one base point, and mentions no orbit, adelic point or weight. `HomMass` is one number for each rational z, and mentions neither adelic points nor the pairing. `HomIntegral` concerns integral points. None of them contains an orbit sum. `HomMass` does carry the full weight of (13.7); the theorem does not reduce it further. With `HomPairing.exact` and `HomHasse`, the support statement is a formal consequence of cohomology, as in CTX.

## Limits

1. In `hom_orbit_fourier_integral` the evaluations must satisfy `HomBrauerBridge`, which includes measurability and the data for Br_X. Measurability of Ω_z and countability of the rational orbits are hypotheses. `HomAdelic` has no topology or measure in this file; they are arguments.
2. Finiteness of Br_U, the first assertion of Lemma 13.3, is assumed through `Fintype B`.
3. Archimedean places are ordinary members of `V`. The model makes no distinction.

## Proposed integration (not made)

Import line for `Manin.lean`, after `Manin.HomBrauerBridge`:

```lean
import Manin.HomOrbitFourier
```

Proposed rows (tab separated), for the register on `manin/2612-37749-bootstrap`. `hom-brauer-data`, `hom-brauer-orbits` and `hom-brauer-orbit-sum` exist there and not on this branch. `hom-brauer-orbits` stays `open` and should require `hom-orbit-fourier` and `hom-orbit-identification`. If `hom-brauer-orbit-sum` keeps its edge to `hom-brauer-orbits`, the row `hom-orbit-fourier-int` inherits that open row, although its theorem does not assume the orbit identity. `horb` is an explicit hypothesis of `hom_brauer_orbit_sum`, so the integrator may drop that edge.

```
hom-orbit-places	data	open	Lemma 13.3	Manin.HomPlaces	geometry	Points over algebraic closures, Galois actions and localization for G and U
hom-orbit-integral-points	data	open	Lemma 13.3	Manin.HomIntegral	hom-orbit-places	Integral models and transitivity of integral points at almost all places
hom-orbit-hasse	paper	open	Lemma 13.3	Manin.HomHasse	hom-orbit-places	Hasse principle for simply connected semisimple G
hom-orbit-pairing	data	open	Lemma 13.3	Manin.HomPairing	hom-orbit-places	Local pairings with Pic(H) and exactness of localization
hom-orbit-mass	paper	open	(13.7)	Manin.HomMass	hom-orbit-places	Mass formula for the stabilizer of each rational point
hom-orbit-identification	paper	open	Lemma 13.3	-	hom-orbit-pairing,hom-brauer-data	Identify Br_U with Pic(H) and the evaluations with the products of local pairings
hom-transporter-class	lemma	checked	Lemma 13.3	Manin.hom_class_eq	-	The transporter class does not depend on the geometric transporter
hom-class-orbits	lemma	checked	Lemma 13.3	Manin.hom_class_iff	hom-transporter-class	Rational orbits are separated by the transporter class
hom-class-base	lemma	checked	Lemma 13.3	Manin.hom_class_self	hom-transporter-class	The base point has trivial class
hom-class-onto	lemma	checked	Lemma 13.3	Manin.hom_class_surjective	hom-transporter-class	Classes trivial in G come from rational points
hom-class-localize	reduction	checked	Lemma 13.3	Manin.hom_localize_class	hom-transporter-class,hom-orbit-places	Transporter classes commute with localization
hom-class-hasse	reduction	checked	Lemma 13.3	Manin.hom_class_global	hom-class-onto,hom-orbit-hasse	Locally realized classes come from rational points
hom-near-kernel	reduction	checked	Lemma 13.3	Manin.hom_near_equiv	hom-class-orbits,hom-class-base,hom-class-localize,hom-class-hasse	Parametrize the rational orbits in an adelic orbit by ker¹
hom-adelic-local	reduction	checked	Lemma 13.3	Manin.hom_adelic_iff	hom-orbit-integral-points	Adelic orbits are determined by local orbits
hom-adelic-invariant	reduction	checked	Lemma 13.3	Manin.hom_adelic_congr	hom-adelic-local,hom-class-localize,hom-class-orbits	The adelic orbit depends on the rational orbit only
hom-orbit-near-set	reduction	checked	Lemma 13.3	Manin.hom_orbit_near	hom-adelic-local,hom-adelic-invariant	Rational orbits whose adelic orbit contains a given point
hom-adelic-class	reduction	checked	Lemma 13.3	Manin.hom_adelic_trivial	hom-orbit-integral-points,hom-class-base,hom-class-orbits	Local classes of an adelic point are trivial at almost all places
hom-eval-char	reduction	checked	Lemma 13.3	Manin.hom_eval_character	hom-adelic-class,hom-orbit-pairing	The evaluations are characters
hom-orbit-supp	reduction	checked	Lemma 13.3	Manin.hom_orbit_support	hom-adelic-class,hom-class-hasse,hom-class-localize,hom-adelic-local,hom-orbit-pairing	The orthogonal set is the union of the rational adelic orbits
hom-orbit-mult	reduction	checked	(13.7)	Manin.hom_orbit_multiplicity_eq	hom-near-kernel,hom-orbit-near-set,hom-orbit-mass,brauer-order	Multiplicity times weight is the order of the group
hom-orbit-weight	reduction	checked	(13.7)	Manin.hom_orbit_weight_pos	hom-orbit-mass,brauer-order	The weights are positive
hom-orbit-fourier	reduction	checked	Lemma 13.3	Manin.hom_orbit_fourier	hom-orbit-supp,hom-orbit-mult,hom-eval-char,brauer-sum,brauer-order	Weighted orbit sum equals the sum of evaluations
hom-orbit-fourier-int	reduction	checked	Lemma 13.3	Manin.hom_orbit_fourier_integral	hom-orbit-fourier,hom-orbit-weight,hom-brauer-orbit-sum,hom-brauer-data	Integrated orbit formula without an assumed orbit identity
hom-orbit-ex-galois	lemma	checked	Lemma 13.3	Manin.hom_example_galois	-	Example: the actions
hom-orbit-ex-places	lemma	checked	Lemma 13.3	Manin.hom_example_places	hom-orbit-ex-galois	Example: two places
hom-orbit-ex-stab	lemma	checked	Lemma 13.3	Manin.hom_example_stabilizer	-	Example: stabilizers are rational
hom-orbit-ex-inj	lemma	checked	Lemma 13.3	Manin.hom_example_value_injective	hom-orbit-ex-stab	Example: classes are determined by one value
hom-orbit-ex-cases	lemma	checked	Lemma 13.3	Manin.hom_example_value_cases	-	Example: two possible values
hom-orbit-ex-sign	lemma	checked	Lemma 13.3	Manin.hom_example_sign_add	-	Example: the sign is additive
hom-orbit-ex-hasse	lemma	checked	Lemma 13.3	Manin.hom_example_hasse	-	Example: the Hasse principle
hom-orbit-ex-integral	lemma	checked	Lemma 13.3	Manin.hom_example_integral	hom-orbit-ex-places	Example: integral points
hom-orbit-ex-pairing	lemma	checked	Lemma 13.3	Manin.hom_example_pairing	hom-orbit-ex-places,hom-orbit-ex-inj,hom-orbit-ex-cases,hom-orbit-ex-sign	Example: exact pairing
hom-orbit-ex-mass	lemma	checked	(13.7)	Manin.hom_example_mass	hom-orbit-ex-places,hom-orbit-ex-inj	Example: each weight is two
hom-orbit-ex-sum	lemma	checked	Lemma 13.3	Manin.hom_example_sum	hom-orbit-supp,hom-eval-char,hom-orbit-ex-places,hom-orbit-ex-hasse,hom-orbit-ex-integral,hom-orbit-ex-pairing,brauer-sum	Example: values of the sum of evaluations
hom-orbit-ex-fourier	lemma	checked	Lemma 13.3	Manin.hom_example_fourier	hom-orbit-fourier,hom-orbit-ex-sum,hom-orbit-ex-mass	Example: the orbit formula
```
