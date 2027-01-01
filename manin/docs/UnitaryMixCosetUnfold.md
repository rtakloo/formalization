# Finite coset-fiber unfolding for §35

Source target: arXiv:2612.37749v1, proof of Proposition 35.1, especially the fixed finite sums in lines 7925–7947. The Lean module is [UnitaryMixCosetUnfold.lean](../Manin/UnitaryMixCosetUnfold.lean). It continues the [dyadic reindexing bridge](UnitaryMixReindex.md).

This module isolates the finite bookkeeping from the geometric quotient and the mixing input. Let `X` be the finite set of truncated rational points at a fixed target. A point `x` has a narrow-class label `label x`, an ideal tuple `tuple x`, and a residual centered contribution `h x`. For each label `a` and tuple `J`, the coefficient `unitaryMixFiberCoeff q X label tuple h a J` is the sum of `h x` over the **actual points** in that fiber. It is not supplied as an arbitrary number or as an assumed quotient average.

`unitary_mix_fiber_sum` proves the exact finite change of indexing: the point sum equals the sum over the occurring labels and tuples, with each fiber coefficient used once. Its proof uses two finite fiberwise-sum identities. If two distinct points have the same tuple, their residual contributions are added, with their multiplicity preserved. If the same tuple occurs in two different labels, the two coefficients remain separate.

`unitary_mix_fiber_coeff_support` proves that the coefficient vanishes off the tuple image of its label fiber. This is the support condition of `unitary_mix_reindex_of_window`.

`unitary_mix_points_to_parents` chooses one dyadic offset bound `N` depending only on the compact window radius `R` and truncated-shift bound `U`. It proves that a finite actual-point sum equals the class/parent/tuple sum required by the exact-sum field of `UnitaryMixCutoff`. The proof derives this equality from the fiber identity and the already checked cover theorem; it does not assume the parent sum as a hypothesis.

## Explicit application premises

The last theorem still takes the finite set of truncated points and its label and tuple maps as data. For each point, it requires:

1. its label is in the chosen finite class set;
2. its ideal tuple has the stated narrow class and is free at the chosen modulus;
3. a nonzero height test lies in the compact radius `R` after the translated log-norm shift;
4. its **individual actual contribution** factors as the displayed class weight, common scalar `C / Norm(J)`, translated height test, and residual `h x`.

The fourth condition is a pointwise scalar and Haar factorization. It is **not** the sum equality being proved. The geometric construction of the quotient chart, the identification of contact cosets and residual centered observable, and the proof of this pointwise formula for the manuscript’s rational points remain open. The finite model does not imply that a truncated real rational-point set exists or exhausts the original count. The frame-cell centered estimate, its translate-uniformity, cutoff removal, and nontriviality of the limiting filter also remain open. No conclusion of Proposition 35.1 or the headline theorem is claimed.

## Multiplicity check

A three-point toy fiber illustrates why the coefficients are sums. Give points `x₀,x₁,x₂` one label; map `x₀` to `J₀` and both `x₁,x₂` to `J₁`. With residual values `h₀,h₁,h₂`, the point sum of a tuple-frozen test is `F₀ h₀ + F₁ (h₁+h₂)`. The Lean file includes this concrete `Fin 3` identity. It is separate from the actual number-field application.

## Checks and review

From `manin/`, `lake env lean Manin/UnitaryMixCosetUnfold.lean` exited 0 on Lean 4.19.0. It emitted one harmless unused-section-variable linter warning on `unitary_mix_fiber_coeff_support`; there were no errors. A source search found no `sorry`, `admit`, `axiom`, or `native_decide` in the module. An independent reviewer checked the conditional mathematical scope and caught a mismatch in the toy model description, now corrected. The reviewer then approved the corrected finite identity and scope, without running Lean. After shared import and registration, `python3 check.py` exited 0: the full Lake build succeeded, 3,967 public theorem names matched, 8,027 safe declarations used only the standard axioms, and 6,263 direct references passed the dependency audit.

Proposed public register names: `Manin.unitary_mix_fiber_sum`, `Manin.unitary_mix_fiber_coeff_support`, and `Manin.unitary_mix_points_to_parents`. The finite model is an `example`, not a public theorem.
