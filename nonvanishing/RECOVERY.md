# Classical Lean recovery • 2026-12-15 12:25 CST

> **Historical note.** The active build and coverage information are in the [project guide](README.md) and [current status](docs/Status.md). The recovery instructions below describe December 15.

Baseline faf2a24352ffdaa2a009658eee02ec62e1a06ba5 was rebuilt with byte-identical inventories. See docs/Claims.md for the source fingerprint and TeX claims. Sections 1–21 only. Incomplete. This file supersedes older progress notes.

Restore nonvanishing from verified main. Use Lean 4.19 and pinned lake-manifest.json. Run lake exe cache get followed by bash check.sh and python3 tools/coverage.py. After editing run python3 tools/index.py, bash check.sh --record, python3 tools/coverage.py and refresh SHA256SUMS. The expanded dependency inventory now has four contiguous parts, dependencies.tsv then dependencies-2.tsv through dependencies-4.tsv, each with the same header. Reading all four reproduces the original coverage checks.

Unverified drafts may be recovered from branch recovery/classical-2026-12-15-1212-CST under nonvanishing/recovery/unchecked. Compare against main and copy only missing work. Compile one file at a time with lake build QuadraticTwists.Name. Keep the manuscript separate.

## Assignments and dependencies

* Classical audit — see docs/ClassicalAudit.md. ClassicalFour derives 4.1. Next derive moving square and linear Gaussian insertions.
* Lists — ListCharacters and ListTransfer reconstructed. GrowingTheorem proves 20.1 and 20.2. Next handle moving projection correlations.
* Moving — SmallProductMeans obtains sharp mixed means without fixed ramification. SmallProductCovariance establishes harmonic prime cancellation. Next handle signed mixed insertions.
* Coordinator — VariableListResult applies SmallProductMeans to fixed-size lists, obtaining t/(t+3) in both laws for 20.3. Remaining pair conclusions require moving projection, Gaussian conditioning and the window and correspondence applications.
* Resonance — ResonatorCount proves 20.4. For 20.5 the Holder deduction needs its truncated trace and prime inputs proved.
* Differentiated traces — DiffTrace modules give Laurent, gamma and residue calculations. Prove 21.2 including uniform differentiated residual and main terms.
* Simple zeros — SimpleZeroTransfer, Counting and Insertion give the transfer and residual reduction. Discharge harmonic moment hypotheses using 21.2 before claiming 21.1.

## 12:29 CST integration

546 modules, 4,248 public declarations. VaryProjectionResult now proves the moving simultaneous size and plus-space assertions of 20.3. VaryRows deletes primes of both conductors at negligible covariance cost. VarySquarePair gives the linear and square tests for the resulting rows. Resume with mixed signed tests, conditional projections, then window transfer. ResonatorTransfer reduces 20.5 to the prime construction. DiffTraceOperator and Volterra prove the operator calculation. SimpleZeroFirst and Reduction still require the differentiated diagonal and residual estimates. The external input for projection cancellation is SmallProduct.SW.

## 12:34 CST integration

572 modules, 4,346 public declarations. ResonatorFinal closes 20.5 for fixed twists. VaryEuler, VarySquareSix, VaryProjectionRows and Cutoff reduce the moving window calculation to the remaining signed moment and transfer steps. SimpleZeroPair specifies the aggregate error and diagonal-coefficient obligations of 21.2. Start at mixed_from_coefficients. DiffTraceShift and Laurent cover the contour and local expansions only.

## 12:40 CST integration

599 modules, 4486 public declarations. All 26 numbered endpoints through §20 now have relative proofs, pending the final external-input audit. VaryProjectionJoint links the mixed Gaussian tests and counting transfer for arbitrary P after enlarging the auxiliary test set. RankFirstBound proves FirstBound including negative sign. SimpleZeroResults has three explicit internal obligations for 21.1–2. Prove MixedTrace via the differentiated two-variable Poisson expansion, zero and nonzero frequencies, and RankSaddle. Prove FirstCoefficients and MixedCoefficients via RankQuadrature, DiffTraceVolterra and SimpleZeroTensor. Resume from the hypotheses of SimpleZeroResults and SimpleZeroBridge. No implication from those internal obligations is a completion certificate.

The resonance agent is adapting Poisson and the Bessel complement, the derivative agent handles Euler–Maclaurin and the diagonal, moving handles retained boxes, lists handles discarded boxes, classical audit handles quadrature, simple handles tensor recurrences and the coordinator handles the saddle sum and integration.
