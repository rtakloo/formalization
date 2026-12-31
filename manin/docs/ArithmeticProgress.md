# Arithmetic branch · Lemmas 3.3 and 8.1

This checkout starts at `ab268d2b657cfff152b40cd2a4caef6307267986`.
The arithmetic team owns the comparisons below. Integration and §§5–6 stay with the original checkout.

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

At application the character must be nontrivial, trivial on the principal idèles, and trivial on the **whole** specified product subgroup for a conductor bound C supported over the omitted places. The arithmetic team owns supplying these facts for any concrete character. The enlarged modulus C times the product of the extended exceptional ideals preserves the residue and suffices for the kernel condition. The positive diagonal alone does not imply the full local condition. General unitary characters remain on the analytic route in [HeckeSources](HeckeSources.md).

## Verification

The v1 inventory check against the bundled TeX and pages matched 103 entries. The seven modules are NarrowRelation, NarrowFinite, NarrowFraction, NarrowRepresentatives, NarrowDenominator, NarrowCounts and NarrowIdele. The import list in Manin.lean, the audit and Dependencies.tsv have only additive changes. The register covers 971 public theorems, including 30 new results in 1,047 total entries.

The initial audit found a duplicate finiteness declaration. Registering the existing theorem as an instance resolved it. Generated compiler helpers for the quotient and its setoid used lcProof. Both definitions are now noncomputable, and the original audit rules are unchanged. The final axiom scan covered 1,765 distinct declarations and found only Quot.sound, propext and Classical.choice. The dependency audit checked 1,437 direct references.

The independent source review covered the GRS specialization and the finite quotient comparison. The conductor-choice proof is still outstanding in this checkpoint.

The checkpoint passed direct `lake env lean` checks of all seven modules, Manin.lean and Audit.lean (the latter via the project script), `python3 check.py --plan`, full `python3 check.py` including `lake build`, and `git diff --check`. The corrected source was also reviewed independently.
