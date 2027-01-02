# Independent type audit: bootstrap eca77ac814b8266a9284d2ebc764dfd171db724c

This published checkpoint follows `3adcc6d0cb74d91f33758028117ea77d579edca9`. The five changed Lean modules, root imports, `Audit.lean`, dependency register and `check.py` were fetched at the exact target commit; all nine blobs matched their published GitHub SHA-1 hashes. The register adds 190 checked lemmas, six checked data declarations and two **open** data inputs, `hom-qgc-intrinsic-localization` and `hom-qgp-affine-step`. Existing manuscript application rows remain **open**.

I compared the changed theorem types with arXiv:2612.37749v1 §§1, 5, 13 and 36 and with the dependency register. No changed type states an unconditional form of the manuscript applications below.

| Family | Scope of the checked type and remaining premise |
|---|---|
| Number-field zeta residue | `homQnrCoefficient` has the usual `2^r₁(2π)^r₂ hR/(w√|d|)` factors; complex places count conjugate pairs, and the class group is ordinary. `hom_qnr_residue` and `hom_qnr_exists_unique` require `HomQnrVoight2623 F`, which includes the analytic continuation and the complex limit at one. The rational-field instance is proved; general number fields remain conditional on this cited analytic theorem. |
| Global split-quadric canonical sheaf | `homQgcGlobal` is an isomorphism of chart-glued modules on the actual product scheme, with the square transition and sign tracked. Its names `homQgcOmega`, `homQgcAnti`, `homQgcCartier` and `homQgcIdeal` denote **constructed chart-glued sheaves**. Identification with the intrinsic relative Kähler determinant and global Cartier ideal remains `hom-qgc-intrinsic-localization`. |
| Global split-quadric Picard | `homQgpDegree` gives `ℤ × ℤ` for actual sheaves admitting frames on the four standard affines. The quotient `homQgpIntrinsic` uses arbitrary local rank-one trivializations, but `homQgpIntrinsicDegree` takes `HomQgpAffineStep k` as an explicit argument. The affine step must show that all intrinsic invertible sheaves admit compatible standard-chart frames, including naturality on subopens. |
| General unitriangular layers | `LayerUnitriangularGeneral` constructs upper-unitriangular matrices of arbitrary finite size and a finite-band lower-central-series/local-layer model at almost all places. This is a family of unitriangular groups, not the manuscript's statement for **any** unipotent algebraic group. The `unipotent-places` application remains open. |
| PGL₂ cusp | The changed source extends finite divisor-pair counting and a real-radius bound under explicit arithmetic and short-vector assumptions. The manuscript's weighted contact-line distribution, lattice identification, scale margin and global cusp estimate of Proposition 36.2 still require geometric input; `pgl2-blowup-cusp-application` remains open. |

The only `check.py` change extends its named-instance recognition to `local instance`; it does not relax the axiom or dependency rules. The new dependencies are acyclic by the plan checker. No changed Lean source has a `sorry`, `admit`, `axiom`, `native_decide` or `unsafe` proof token.

## Checks executed

- `/usr/bin/python3 check.py --plan` — **passed**: 6,252 entries, 5,938 theorem names, 17 checked data definitions, acyclic plan and 103 inventory entries. `git diff --check` on the inspection worktree — **passed**. Exact-token forbidden-proof scan on the five changed Lean sources — **passed**.
- Serial direct Lean 4.19.0 with `LEAN_NUM_THREADS=1`, pinned prebuilt imports and a temporary `.olean` overlay — **passed**, with empty diagnostic logs, in this order: `PGL2BlowupCusp`, `HomQhnNumberFieldResidue`, `HomQuadricGlobalCanonical`, `HomQuadricGlobalPicard`, `LayerUnitriangularGeneral`, then root `Manin.lean`.
- Import-based direct Lean `#print axioms` on all 196 new checked register names — **passed**. Each used only a subset of `propext`, `Classical.choice` and `Quot.sound`; no unexpected axiom, error or warning appeared.
- Serial direct `lean Audit.lean` — **passed**: 5,913 public theorem names and 42 checked data definitions matched the register; 14,487 distinct safe declarations in 14,512 module entries were audited, with 3,634 generated unsafe code helpers excluded. It checked 10,389 direct references among 5,955 registered declarations against the dependency plan. Only `propext`, `Classical.choice` and `Quot.sound` were reported, with no Lean error, warning or dependency error.

This is an assembled-environment check, not a clean full-source rebuild. Full `/usr/bin/python3 check.py` and clean `lake build` were not run on the 8 GB Mac.

An independent read-only reviewer examined the exact fetched theorem types against v1 and the register. They found no substantive mismatch, circularity, sign or coefficient error in the exported statements. They confirmed the analytic, intrinsic-sheaf, affine-Picard, arbitrary-unipotent and PGL₂ geometric premises above; they ran no Lean check and edited no file.
