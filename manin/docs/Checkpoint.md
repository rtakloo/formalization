# Initial checkpoint, 30 December 2026

Source [arXiv:2612.37749v1](https://arxiv.org/abs/2612.37749v1). Base repository revision `d3bd7e927dc0025be0bffc5a51c8403099e44d5d`. Lean 4.19.0 on arm64 macOS with Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The run reused an isolated copy of locally cached dependencies. A fresh network installation has yet to be tested.

## Evidence

* Individual file checks with `lake env lean` and the library build with `lake build` succeeded. The tail proof initially reversed the arguments of an inequality. That proof was corrected and rechecked. The unused scalar action on the slab membership lemma was removed.
* `lake env lean Audit.lean` examined 50 project declarations including generated ones and found only `propext`, `Classical.choice` and `Quot.sound`. The register names 11 theorems. These counts do not measure paper coverage.
* An independent verifier checked all nine pinned repositories and used a separate Lean session to inspect the four main theorem types and axioms. The verifier caught a gap in the source inventory for declarations written with `lemma`. After correction, deliberate in-memory test cases for a missing lemma, placeholder, dangling dependency and cycle were all rejected.
* An independent mathematical referee reviewed the slice, normalization, constant tests and counting deduction. A separate source auditor reviewed [the literature input for (V0)](Sources.md). The referee also checked the truncation against pp. 31–32, including endpoints, the limiting factor and quantifier order. To obtain the tail bound one needs the support condition (1.6) and slab covering argument in addition to (4.6).

## Next review

Start with [the two estimates](../Manin/Truncation.lean). Fix the same adelic measure in both. Check endpoint nullity and the compact support argument for general continuous tests. Check the tail constant across all positive integer cutoffs. Keep the open rank-zero question, the arithmetic construction of the data, the Brauer-set identification and positivity visible. The register covers only the initial dependencies. No proof of a full case of the paper is recorded here.
