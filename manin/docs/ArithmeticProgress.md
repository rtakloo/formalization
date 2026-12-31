# Arithmetic branch · Lemmas 3.3 and 8.1

This is a record of the arithmetic team’s [first](https://github.com/rtakloo/formalization/commit/ee998bf6d08e98d8170913c85b5e96e8e97e2d02) and [second checkpoints](https://github.com/rtakloo/formalization/commit/97fc6a022f0fa3764614ab4e5b5b255582674370), based on `ab268d2`. The verification counts below refer to the separate arithmetic checkout. The bootstrap branch retains its own audit and dependency register.

## The integral quotient

* [NarrowRelation](../Manin/NarrowRelation.lean) takes nonzero integral ideals coprime to the entire nonzero modulus q. The ratio I/J is represented by a/b with I(b) = J(a), equal unit residues modulo q and matching signs under every real embedding. The equivalence with two totally positive witnesses congruent to one uses the common multiplier a t² for a lift t of the inverse residue. At the unit modulus take a nonzero lift even in the zero quotient ring. The map respects the unit and products. Cancellation uses nonzero ideals.
* [NarrowFinite](../Manin/NarrowFinite.lean) chooses an auxiliary ideal in the inverse ordinary class by taking a power of a representative prime to q. After multiplication each ideal has a generator. Equal ordinary class, equal generator residue and equal real signs imply equal narrow class. The finite cancellative quotient is a commutative group.
* [NarrowCounts](../Manin/NarrowCounts.lean) uses these classes in the degree ≥ 2 branch of `FieldCountInput`. It obtains the ordinary count, cancellation for nontrivial quotient characters and the translated limit with deleted Euler factors.

## Source and normalization

The explicit literature premise `NarrowGRS q` is the fixed-field consequence of [Gun, Ramaré and Sivaraman, Theorem 1, JNT 243 (2023), p. 14](https://ramare-olivier.github.io/Maths/CountingIdeals-jnt.pdf#page=2), with their [§2 normalization, arXiv:2208.06602v2](https://arxiv.org/pdf/2208.06602v2#page=3). The source reviewer checked the statement and the integral argument. The external estimate is not proved here.

For n = [K : ℚ] ≥ 2 and fixed q, take the coefficients C = E(K) F(q)^(1/n) log(3 F(q))^n and D = n^(8n) R_K F(q)/|μ_K| in the notation of Theorem 1. They precede both the class and the real cutoff X ≥ 1. Lean bounds them by their absolute values. The absolute ideal norm is the index in the ring of integers. The main term uses the order of the unit group modulo q, divided by the number of narrow classes, times X/Nq and the full residue. The right limit of (s−1) times the real ideal series over **all** nonzero integral ideals is included in the source premise. The proof identifies that limit uniquely. There is no separate proof here of analytic continuation or summability. The deleted factor is the product of 1−1/Np over distinct prime divisors by `rayResidue_eq_product`. All powers remain in the congruence condition.

The source uses fractional ideals prime to q. [NarrowFraction](../Manin/NarrowFraction.lean) tests the principal ratio x at every real embedding and every positive power p^n dividing q. The multiplicative valuation of x−1 is bounded by exp(−n), including the case x = 1. For I = xJ choose b ∈ J with unit residue by coprimality and take a = xb. Then a−b belongs to q by the local inequalities. Conversely a unit denominator turns the integral congruence into the required inequalities. [NarrowRepresentatives](../Manin/NarrowRepresentatives.lean) compares ratios by cross multiplication. [NarrowDenominator](../Manin/NarrowDenominator.lean) factors a nonzero fractional ideal with zero orders over q into such a ratio. Together these give integral representatives for every source class. The class count in the premise is expressed using the local conditions, and `narrow_window` compares it with the quotient fiber.

## Finite characters

[NarrowIdele](../Manin/NarrowIdele.lean) uses units of Mathlib’s adèle ring. The explicit `NarrowMilne` premise is the valuation isomorphism of [Milne, CFT v4.03, V.4.6](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=182) modulo the diagonal and local modulus subgroup. The latter uses units away from q, principal units to the full depth at primes over q, positive real components and unrestricted complex components. Algebraic subgroup generation suffices. At exponent zero the valuation bound on x−1 follows from the unit condition. A single-place uniformizer has additive order +1 and maps to the ideal prime, as in v1 lines 1456–1459. A lift to the quotient followed by the inverse isomorphism gives a character whose pullback agrees with the original character. Thus nontriviality is retained. The ideal weight uses a choice of uniformizer at each prime and the unique prime exponents. The comparison works for every such choice.

Descent works in every degree. The count and character mean here require absolute degree at least two. The degree-one untwisted count follows a separate elementary argument.

The first checkpoint used a conductor bound C supported over the omitted places. The second proves that a suitable power exists. The original register entry `narrow-conductor-choice` records the first checkpoint's open input. It is discharged by `narrow-exists` in the finite-order case.

* [NarrowInfinity](../Manin/NarrowInfinity.lean) takes roots at all archimedean places to show that a finite-order character kills the positive archimedean subgroup.
* [NarrowConvergence](../Manin/NarrowConvergence.lean) passes from increasing congruence depths to local convergence, and from coordinate convergence of units to convergence of idèles, including the inverse coordinates.
* [NarrowConductor](../Manin/NarrowConductor.lean) uses continuity and finite exponent to find an open neighborhood of one in the kernel. If no power works, choose a counterexample at every depth. Remove the archimedean part and successively remove any finite set of unramified unit coordinates without changing the character. Ordered by depth and finite-set inclusion, these idèles tend to one, contradicting the open kernel.

For `narrow_finite_descent`, take a continuous nontrivial character of finite exponent, trivial on principal idèles and on single-place units outside q. Assume Milne for the moduli qⁿq. In every degree, for some n the descended nontrivial character agrees on every allowed uniformizer and every prime-to-modulus ideal weight. The extra factor q retains the prescribed support even for n = 0.

For `narrow_finite_limits`, take q to be the product of the extended exceptional ideals. Assume absolute degree at least two and the GRS and Milne premises above for qⁿq at each n. The result identifies the omitted primes exactly and gives both the count with deleted factors and the zero character mean. Each application must supply the character hypotheses above. General unitary characters remain on the analytic route in [HeckeSources](HeckeSources.md).

## First arithmetic checkpoint verification at `ee998bf`

The v1 inventory check against the bundled TeX and pages matched 103 entries. The seven modules are NarrowRelation, NarrowFinite, NarrowFraction, NarrowRepresentatives, NarrowDenominator, NarrowCounts and NarrowIdele. The import list in Manin.lean, the audit and Dependencies.tsv have only additive changes. The register covers 971 public theorems, including 30 new results in 1,047 total entries.

The initial audit found a duplicate finiteness declaration. Registering the existing theorem as an instance resolved it. Generated compiler helpers for the quotient and its setoid used lcProof. Both definitions are now noncomputable, and the original audit rules are unchanged. The final axiom scan covered 1,765 distinct declarations and found only Quot.sound, propext and Classical.choice. The dependency audit checked 1,437 direct references.

The independent source review covered the GRS specialization and the finite quotient comparison. The conductor-choice proof is still outstanding in this checkpoint.

The checkpoint passed direct `lake env lean` checks of all seven modules, Manin.lean and Audit.lean (the latter via the project script), `python3 check.py --plan`, full `python3 check.py` including `lake build`, and `git diff --check`. The corrected source was also reviewed independently.

## Finite conductor verification

This checkpoint adds NarrowInfinity, NarrowConvergence and NarrowConductor, with six public theorems. The plan covers 1,053 entries and 977 public theorem names. The audit matched every name and checked 1,451 direct references. It scanned 1,783 distinct declarations and found only Quot.sound, propext and Classical.choice.

All three modules passed direct `lake env lean` checks and independent reruns without diagnostics. Manin.lean passed directly and Audit.lean passed via the full project script. Both `python3 check.py --plan` and `python3 check.py` passed, including the Lake build. Independent mathematical review approved the finite conductor argument and comparison. Both `git diff --check` and `git diff --cached --check` passed.

## Degree-one finite-order characters after `97fc6a0`

The new entry point is `narrow_finite_limits_all` in [NarrowOneLimits](../Manin/NarrowOneLimits.lean). It gives the same three conclusions as `narrow_finite_limits` at a single modulus Q = qⁿq, with q the product of the extended ideals from S. A prime divides Q exactly when it lies above S, even for n = 0. The normalized count tends to the full residue times the inverse extension factors over S. The sum of the actual ideal weights over `normWindow Q X`, divided by X, tends to zero.

* [NarrowOneClasses](../Manin/NarrowOneClasses.lean) uses the positive norm generators from [DegreeOneIdeals](../Manin/DegreeOneIdeals.lean). Equality of their reduced residues implies narrow equivalence, with the sign check at every real embedding.
* [NarrowOneMean](../Manin/NarrowOneMean.lean) lifts a unit modulo m = NQ to its least nonnegative representative plus m. This works for m = 1 as well. The resulting map onto narrow classes respects products and preserves nontriviality on pulling back characters. The elementary reduced-class count already applies on ideal windows. Orthogonality therefore proves cancellation there without any idèle or literature premise.
* [NarrowOneResidue](../Manin/NarrowOneResidue.lean) reindexes the full scaled ideal series by absolute norm. On the right of one, the zero term of Mathlib’s real Riemann zeta sum vanishes. The right limit gives `fullZetaResidue K = 1` before deleting any Euler factors.
* [NarrowOneSplit](../Manin/NarrowOneSplit.lean) specializes [degree_one_split](../Manin/DegreeOneSplit.lean) to cardinality one. The arithmetic checkout used its own proof because it lacked that module. The other four files match the [published extension](https://github.com/rtakloo/formalization/commit/8a5f967eceb747a9d1774429e1216c4364e683ab) byte for byte.

The character hypotheses remain continuity, finite exponent, triviality on principal idèles and on single-place units outside q, and nontriviality. For the idèle comparison, assume `NarrowMilne` for every qⁿq. The degree-one theorem uses `narrow_finite_descent` to identify each ideal weight and needs no GRS estimate. The combined theorem requires `NarrowGRS` at these moduli only under a proof of absolute degree at least two, where it invokes the earlier higher-degree theorem. The literature statements and conventions are those above.

### Verification on the separate arithmetic branch

The five new modules passed direct `lake env lean` checks, individual builds, and independent serial direct checks without diagnostics. Independent mathematical review also checked the elaborated hypotheses and the exact norm windows. The direct Manin.lean check, `python3 check.py --plan`, full `python3 check.py` including the Lake build and direct Audit.lean check, and both unstaged and staged Git whitespace checks passed. The plan has 1,061 entries. The audit matched 985 public theorems, checked 1,473 direct references, and found only Quot.sound, propext and Classical.choice in 1,795 distinct declarations.
