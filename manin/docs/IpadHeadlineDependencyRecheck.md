# Theorems 1 and 2 at the issue 26 pin

[Bootstrap 18c39a3bfda15ebbec5defd7cdd2fe55aa624295](https://github.com/rtakloo/formalization/tree/18c39a3bfda15ebbec5defd7cdd2fe55aa624295/manin)
and [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1), printed pages.
This review uses the requested snapshot even though bootstrap had advanced to
8247eca663041761570d7f9622bed5786162594b. All row IDs below refer to the pin
unless marked new. No register edits or build.

## Graph check

I parsed Dependencies.tsv by ID, followed comma-separated requires recursively
(including the starting row), checked references and topologically sorted the
graph. All 4,103 IDs are distinct, all references resolve and the sort succeeds.
Manin.lean contains 967 imports. Imports establish neither application nor
premise discharge.

| Root | Checked | Open | Reference |
|---|---:|---:|---:|
| theorem1 | 2298 | 137 | 23 |
| theorem2 | 2298 | 136 | 23 |
| theorem2-S | 2112 | 85 | 22 |
| theorem2-H | 1109 | 66 | 13 |
| theorem2-G | 933 | 45 | 14 |
| frame-criterion-application | 856 | 29 | 13 |

Counts overlap. These are register statuses, not counts of independently
verified proofs. The old IndependentSemanticAudit.md A-1 diagnosis has
partly expired. Rows 230–231 and 3603–3610 now reach the three case rows,
the homogeneous orbit inputs and the general cusp chain. Theorem 1 and
all Theorem 2 roots are open. I found no checked headline application.
Missing edges still understate the work. A checked reduction may derive a
conclusion conditional on exactly the estimate needed in the application.

## What must be instantiated

* **Common (pp. 1–4, 27–32).** Keep positive dimension/rank explicit
  (MC-01). For a point, the slice at evaluation one is empty while the
  count is eventually one. Match the log pairing, finite windows,
  covolume-one measure, quotient slice, cohomological beta and Tamagawa
  mass on the rational closure. The closure identification uses the
  inclusions, clopen Brauer locus and full support. UniformLimits.lean
  62–78 consumes CompactTranslated, ball bounds, interior, finite generators,
  separation and lower bounds. It cannot supply that analytic input by
  itself. Formula (4) has compact-interior uniformity in all cases. Only
  S and H get arbitrary deeply moving directions. Formula (5) allows
  continuous complex tests without compact support. Counting.lean 15ff
  uses Formula5 and a positive product on the same data. A positive abstract
  product does not identify its three factors. The polyhedron addendum to
  (4) on p. 4 still needs boundary-null approximation if claimed.
* **S (pp. 1, 38–50).** Geometric strict normal crossings on the given
  compactification belongs to mixed solvable groups only. NilEnd.lean
  52–65 assumes the coordinate, measure and cone data and returns deep
  and compact translated estimates, Formula5, closure, positivity and count.
  The conversion to the two versions of (4) must be made in this branch.
  ToricLimits.lean 21–47 consumes TorusPartial for the singleton fiber,
  including the upper bound and limiting main term. RelativeEnd.lean
  37ff similarly needs the translated and box inputs in the mixed case.
  The open tex-partial, rel-averaging and nil-conclusion applications
  cannot be discharged by these conversions. No spherical or V₀ premise.
* **H (pp. 1, 65–76).** Use simply connected semisimple G, connected
  reductive H with spherical derived group. The quotient disintegration
  (13.4) alone does not give (15.1). HomPeriodApplication.lean 625–669
  takes the equality with the transported smoothed sum for every bump,
  test and center as hu. Need (13.8), the height identity, absolute
  summation, one exterior stabilizer mass and the normalized bump mean.
  SmoothingFamily already requires boundedness. Establish it for the
  raw bumps before packaging them. The real sequential assertion at a
  fixed place, measurable lifts, orbit arithmetic and mass are reachable
  and open. HomPeriodComplex.lean 561–583 uses real height tests and
  complex quotient and adelic tests. This covers the real-height interface
  for the comparison. Recombine components for literal complex (15.1).
  The later Claude module audited in issue 22 is absent at this pin.
* **G (pp. 85–87, 95–98, 130–132).** FromGroup.lean 24–54 consumes
  PeriodComparison on every compact interior family, matching group
  height and Haar density, levels, support neighborhood, metric shift,
  slice, generators, lower bounds and Brauer inclusions. It returns
  CommonLimits. On p. 131 the Fourier coefficient is $1/\tau(G)$ and
  the surviving multiplier is $\beta(X)/(s_G\tau(G))=\beta(X)/i_G$ by
  (18.3), (20.4). The missing application includes (35.1), vanishing
  of other phases and transfer from smooth to continuous metrics.
  Neither the local variation bound nor a centered cell estimate alone
  realizes this comparison.

## Proposed register changes

Arrows point from consumer to prerequisite. New IDs below are proposals
for open applications. Keep the existing dependencies unless indicated.

| Consumer | Add or clarify | v1 pages |
|---|---|---|
| theorem1 | Add asymptotic directly, hence constant-tests. Already reachable indirectly through S/H. Use (5) and positive, without requiring moving (4) for the count. | 2, 4, 32 |
| geometry | Expose positive rank, Picard identification and finite height windows (new picard-realization and northcott-windows). | 1–3, 13–19, 28 |
| nil-main | Add uniform-four and moving-four applied with pairing. Neither conversion is reachable from nil-main alone. Keep nil-local-tests separate for the extra translated local assertions. | 4, 38–39 |
| toric-data | Add brauer-id for the numerical beta identification. The theorem2-S graph misses it even though toric positivity and a character sum are present. | 21, 40–45 |
| hom-index-one | Add hom-measure-normalization to compare the lattice and logarithm measures directly. | 65–67, 76 |
| hom-period-bump, h-openperiod-application | Add new hom-smoothed-unfold requiring hom-unfold-application, group-height, hom-bump-mean and hom-period-bounded-sum. Use the absolute majorant first. Record the H-specific construction of smooth before family. | 28–29, 66–69, 75–76 |
| frame-criterion-application | Add period-common → period-error → period-comparison, bringing in adelic-comparison and metric transfer. The current G closure lacks even pairing. Do not add adelic-moving. | 29–32, 97, 131 |
| period-comparison | Add frame-mixing-application, volume-ramified and new frame-character-normalization for the coefficient and quotient. Make the cusp premise explicit throughout this conditional route. | 86, 94–97, 130–131 |
| frame-mixing-application | Currently only geometry. Expose unitary-contact-variation, unitary-actual-mix-frames and open applications for joint measure replacement, fixed-level Hecke input and admissible cell cancellation. | 94, 118–131 |
| theorem2-G | Retain as general route. Add parallel new theorem2-G-compact and theorem2-G-PGL2, each requiring geometry and frame-criterion-application plus its own new cusp-compact or cusp-PGL2 respectively. | 97–98, 131–132, 135–139 |

The compact route uses a positive minimum on the compact quotient under
Corollary 21.4. For the blowup the line law and adjoint lattice comparison
give the direct tail for each fixed tolerance, as checked in
[IpadPGL2CuspApplicabilityAudit.md](IpadPGL2CuspApplicabilityAudit.md)
on this worker branch. These are alternative applications, not extra
conjuncts of the general proof. For branch-local Theorem 1 claims specialize
each corresponding Formula5 separately rather than importing the aggregate
theorem2 root and all its dependencies.

Only the general G case among the case roots reaches
cusp-general → cusp-initial → cusp-avg → cusp-lowdim → cusp-dim-bound →
v0 → vojta (pp. 85, 100, 105–106, 166–167). The reference to [56] and
the open specialization are distinct. The conditional frame criterion
itself does not reach v0. Keep this distinction when adding the edges above.
Likewise treat translated, boxes, smooth and error as obligations supplied
by the applicable route. A common reduction consuming them is not a reason
to impose the H orbit proof on G or the G frame proof on S.

## Evidence limits

I compared GeometryApplicabilityAudit.md and the older semantic audit with
the current graph. I used the earlier iPad V₀, orbit, stabilizer mass and
Hecke source audits for the scope of [56], (13.6)–(13.7) and Lemma 31.2.
In particular full pairing exactness, compatible kernel measures and fixed
level remain substantive inputs. I did not reverify external proofs or
infer implementation from literature references. Three separate readings
covered the common/S, H and G paths. This is a static audit of the stated
interfaces and dependency routes.
