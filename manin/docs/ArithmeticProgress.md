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

The first checkpoint used a conductor bound C supported over the omitted places. The second proves that a suitable power exists. The original register entry `narrow-conductor-choice` records the first checkpoint's open input. It is discharged by `narrow-exists` in the finite-order case.

* [NarrowInfinity](../Manin/NarrowInfinity.lean) takes roots at all archimedean places to show that a finite-order character kills the positive archimedean subgroup.
* [NarrowConvergence](../Manin/NarrowConvergence.lean) passes from increasing congruence depths to local convergence, and from coordinate convergence of units to convergence of idèles, including the inverse coordinates.
* [NarrowConductor](../Manin/NarrowConductor.lean) uses continuity and finite exponent to find an open neighborhood of one in the kernel. If no power works, choose a counterexample at every depth. Remove the archimedean part and successively remove any finite set of unramified unit coordinates without changing the character. Ordered by depth and finite-set inclusion, these idèles tend to one, contradicting the open kernel.

For `narrow_finite_descent`, take a continuous nontrivial character of finite exponent, trivial on principal idèles and on single-place units outside q. Assume Milne for the moduli qⁿq. In every degree, for some n the descended nontrivial character agrees on every allowed uniformizer and every prime-to-modulus ideal weight. The extra factor q retains the prescribed support even for n = 0.

For `narrow_finite_limits`, take q to be the product of the extended exceptional ideals. Assume absolute degree at least two and the GRS and Milne premises above for qⁿq at each n. The result identifies the omitted primes exactly and gives both the count with deleted factors and the zero character mean. Each application must supply the character hypotheses above. General unitary characters remain on the analytic route in [HeckeSources](HeckeSources.md).

## Verification at `ee998bf`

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
* [NarrowOneSplit](../Manin/NarrowOneSplit.lean) adapts the prime-fiber proof from [DegreeOneSplit](https://github.com/rtakloo/formalization/blob/c7a6a58adc2d214c1c6e79e19dabfbf7e851b926/manin/Manin/DegreeOneSplit.lean) and the maximality argument from SplitNorm. Those modules are absent at the arithmetic base. The degree-one theorem also records the unique prime above each rational prime. The support statement over the base field uses the exact modulus divisibility equivalence.

The character hypotheses remain continuity, finite exponent, triviality on principal idèles and on single-place units outside q, and nontriviality. For the idèle comparison, assume `NarrowMilne` for every qⁿq. The degree-one theorem uses `narrow_finite_descent` to identify each ideal weight and needs no GRS estimate. The combined theorem requires `NarrowGRS` at these moduli only under a proof of absolute degree at least two, where it invokes the earlier higher-degree theorem. The literature statements and conventions are those above.

### Verification of the degree-one extension

The five new modules passed direct `lake env lean` checks, individual builds, and independent serial direct checks without diagnostics. Independent mathematical review also checked the elaborated hypotheses and the exact norm windows. The direct Manin.lean check, `python3 check.py --plan`, full `python3 check.py` including the Lake build and direct Audit.lean check, and both unstaged and staged Git whitespace checks passed. The plan has 1,061 entries. The audit matched 985 public theorems, checked 1,473 direct references, and found only Quot.sound, propext and Classical.choice in 1,795 distinct declarations.

## General unitary characters after `8a5f967`

[UnitaryLimits](../Manin/UnitaryLimits.lean) proves the literature-relative Lemma 8.1 for a nontrivial continuous homomorphism χ from the actual idèles to ℂ. Require modulus one everywhere, triviality on principal idèles and the positive diagonal, and triviality on single-place units away from the omitted primes. There is no finite exponent or degree restriction. The hypotheses of `unitary_cancellation` work for any nonzero integral modulus q. For a finite set S in the base field, `unitary_omitted_limits` uses q = primeModulus K S, proves the exact prime support and identifies the deleted residue with the full residue times the inverse extension factors. Both normalized sums over `normWindow q X` tend to zero. The second uses the conjugate ideal weights.

* [UnitaryArch](../Manin/UnitaryArch.lean) inserts exp(t) at all infinite places and one elsewhere. The mixed-space norm counts each complex place twice.
* [UnitaryFinite](../Manin/UnitaryFinite.lean) uses the residue cardinality raised to minus the additive order. Integrality of the idèle and its inverse gives finite support. On a principal idèle the product agrees with Mathlib’s normalized finite absolute values.
* [UnitaryWeights](../Manin/UnitaryWeights.lean) represents an allowed ideal by the product of its single-place uniformizers raised to its prime exponents. This map is multiplicative. Evaluating χ gives the existing `narrowIdealWeight`. The quotient of two choices at one prime is a local unit, so unramifiedness gives the same value for every choice. Unit modulus and conjugation pass to all ideal weights.
* [UnitaryNorm](../Manin/UnitaryNorm.lean) combines the two products and proves strict positivity, multiplicativity and the product formula. The norm on the diagonal is exp([K : ℚ] t). It sends each uniformizer of additive order +1 to 1/N𝔭 and each ideal representative to 1/NI.
* [UnitaryTate](../Manin/UnitaryTate.lean) identifies the idèle term at s with χ(I) (NI)⁻ˢ. The positive norm fixes the complex power convention. Absolute convergence comes from the ordinary untwisted series by the modulus-one bound. Conjugation preserves all the character hypotheses. Both comparisons evaluate at s. The proof applies `hecke_cancellation_of_tate` with the proved norm and diagonal facts, then reverses the two comparisons to give the conjugate limit.

### Remaining analytic inputs

See [HeckeSources](HeckeSources.md) for the source statements and measure conventions. These three inputs remain explicit.

1. `UnitaryDeletedZeta q` supplies a positive ordinary residue A = rayResidue q (fullZetaResidue K) and a holomorphic regular part Z on an open neighborhood of Re s ≥ 1. For Re s > 1 the untwisted ideal series with exactly these omissions sums to Z(s) + A/(s−1).
2. `UnitaryTate q η` is required for η = χ and its conjugate. It asks for J and F on an open neighborhood of Re s ≥ 1. J is differentiable away from the trivial and norm quasi-characters of the family η |·|ˢ. F is holomorphic and nowhere zero there. On Re s > 1, J equals F times the sum of η(x_I) |x_I|ˢ over the actual ideal representatives. The premise packages the specialization of [Tate, Main Theorem 4.4.1](https://sites.math.rutgers.edu/~alexk/2023S572/Tate1950.pdf#page=50) and the local and global comparisons in §§2.5 and 4.5. Lean quantifies these functions by their properties. Constructing the integral, test functions and factors, including all local volumes and restoring any extra deletions, remains external.
3. `SimplePoleTauberian` is the nonnegative-coefficient simple-pole form of [Kato, Theorem 3.1](https://arxiv.org/pdf/1406.0427#page=5) with d = m = ℓ = 1. The existing Hecke deduction applies it to the three nonnegative series. Neither twisted cancellation nor either twisted mean is a premise.

### Verification of the unitary extension

All six modules passed individual builds, direct `lake env lean` checks, independent serial reruns and mathematical review. The direct Manin.lean check and both `python3 check.py --plan` and `python3 check.py` passed, including the full build and direct Audit.lean run. The register now has 1,091 entries including 28 new theorems. All 1,013 public theorem names matched. The audit checked 1,522 direct references and 1,861 distinct declarations, with only Quot.sound, propext and Classical.choice. Both Git whitespace checks passed.

## A05 · done · ordinary to deleted zeta

Queue read at bootstrap `30ea6f81d6ca69211d815247ac60302c18a70284`, arithmetic parent `3841efb`. [UnitaryDelete](../Manin/UnitaryDelete.lean) splits a multiplicative ideal series into multiples of one allowed prime and their complement. Multiplication by that prime is a bijection onto the multiples. Induction over distinct primes gives `unitary_delete` for complex weights, reusable in A08. [UnitarySupport](../Manin/UnitarySupport.lean) reindexes the surviving terms by actual ideals prime to the enlarged modulus. The inclusion requires only containment of prime supports.

[UnitaryZeta](../Manin/UnitaryZeta.lean) takes `UnitaryFullZeta K`, the specialization of [Voight, Quaternion Algebras, §26.2, equations 26.2.2–4 and Theorem 26.2.3](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_26). The input consists of the ordinary series on all nonzero integral ideals for Re s > 1, its positive residue given by the right limit defining `fullZetaResidue`, and a holomorphic regular part on an open neighborhood of Re s ≥ 1. No deleted series is included.

The multiplier D is entire. [UnitaryPole](../Manin/UnitaryPole.lean) uses the divided difference at 1 to construct the new regular part D(s)Z(s) + A·dslope(D,1)(s). The residue D(1)A is exactly `rayResidue` and is positive. The empty deletion product equals one by `unitaryZetaFactor_one`. Positive powers leave the multiplier unchanged by `unitaryZetaFactor_pow`. The proof of `unitary_deleted_zeta` uses each distinct prime divisor once for arbitrary mixed exponents. This supplies the earlier `unitary-zeta-input` in `unitary_omitted_full`, retaining the two character comparisons and the simple-pole Tauberian input.

A05 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1027 public theorems and checked 1542 references across 1901 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A06 · done · continuity and the principal quotient

Queue read at bootstrap `30ea6f81d6ca69211d815247ac60302c18a70284`, arithmetic parent `5603bcb`. [UnitaryFiniteTopology](../Manin/UnitaryFiniteTopology.lean) pulls the open integral restricted product back along both finite component maps, for the idèle and its inverse. The two valuation inequalities force every finite valuation to be one. Translating this neighborhood proves local constancy and hence `unitaryFiniteNorm_continuous`. [UnitaryArchTopology](../Manin/UnitaryArchTopology.lean) proves continuity of the mixed norm and the positive diagonal, including inverse coordinates. [UnitaryTopology](../Manin/UnitaryTopology.lean) proves `unitaryNorm_continuous`, `unitaryClassNorm_continuous` and `unitaryClassNorm_pos` using the product formula and quotient topology. The actual continuous unitary character descends nontrivially through the same principal subgroup in `unitaryClass_character`. No external topology premise was added.

## A07 · done · one character comparison

Queue read at bootstrap `30ea6f81d6ca69211d815247ac60302c18a70284`, arithmetic parent `5603bcb`. [UnitaryReflect](../Manin/UnitaryReflect.lean) conjugates the difference quotient at the reflected point to preserve complex differentiability. [UnitaryConjugate](../Manin/UnitaryConjugate.lean) takes the preimage of the original open domain by conjugation and reflects J and F in both argument and value. Positivity of the idèle norm fixes the complex power convention. The trivial character and the real norm are fixed by conjugation. Nonvanishing and the exact series identity transfer at the same s. Thus `unitary_reflect_tate` supplies the second comparison. The two limits in `unitary_single_cancellation` and `unitary_omitted_single` require only one Tate specialization besides the ordinary full zeta and Kato inputs and the character hypotheses.

A06 and A07 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1040 public theorems and checked 1555 references across 1924 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A08 · done · auxiliary Euler deletions

Queue read at bootstrap `30ea6f81d6ca69211d815247ac60302c18a70284`, arithmetic parent `045298d`. Assume a unitary character, containment of prime supports from q to Q and unramifiedness outside q. [UnitaryNestedWeight](../Manin/UnitaryNestedWeight.lean) gives equality of character weights on every surviving ideal. The [Euler multiplier](../Manin/UnitaryEuler.lean) D includes exactly the primes of Q away from q. It is entire and nonzero on Re s > 0 because the modulus of each subtracted term is strictly less than one there.

[UnitaryRestore](../Manin/UnitaryRestore.lean) uses the ordinary full zeta input for summability. On Re s > 1, `unitary_series_delete` and `unitary_series_restore` prove L_Q = D L_q and its converse on the actual ideal subtypes. At fixed global J, `unitary_comparison_delete` divides F_q by D and `unitary_comparison_restore` takes F_q = D F_Q. Both restrict the original domain to Re s > 0, retaining the closed half-plane Re s ≥ 1. The equivalence `unitary_nested_tate_iff` gives both directions. The two original windows in `unitary_restored_cancellation` require only the single comparison at Q, the original character hypotheses at q, the full zeta and simple-pole Tauberian inputs.

A08 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1052 public theorems and checked 1584 references across 1943 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A09 · in progress · test functions

Queue read at bootstrap `30ea6f81d6ca69211d815247ac60302c18a70284`, arithmetic parent `74bc1e6`. This is the test-function checkpoint. [UnitarySmall](../Manin/UnitarySmall.lean) proves a small arc of the unit circle contains no nontrivial subgroup by repeated squaring. [UnitaryLocal](../Manin/UnitaryLocal.lean) inserts each finite multiplicative group continuously into the actual idèles. `unitaryLocal_conductor` finds a positive principal-unit depth killed by χ using continuity and the small-arc result. No finite exponent or minimal conductor is needed.

[UnitaryGaussian](../Manin/UnitaryGaussian.lean) constructs the polynomial Gaussians of [Tate §2.5](https://sites.math.rutgers.edu/~alexk/2023S572/Tate1950.pdf#page=20) and proves real sign and complex phase cancellation. The polynomial for angular exponent m is conjugate(z)^m for m ≥ 0 and z^(−m) otherwise. [UnitaryTest](../Manin/UnitaryTest.lean) forms a tensor on the adèles. Use the inverse local character on omitted units, zero elsewhere at omitted places, and the integer indicator at every other finite place. The finite tests are locally constant, supported in the integer rings, and compactly supported given compactness of those rings. Only finitely many components differ from one on any given adèle. The global test is nonzero at one. `unitary_local_prime` identifies the unramified coefficient with any local uniformizer value.

The next checkpoint must match archimedean parameters to χ and normalize the Euler comparison. Inputs still to be used include the finite local-field compactness fact, archimedean character classification, normalized Tate integral continuation and tensor factorization, and local Mellin calculations. The full zeta and Tauberian inputs from the preceding checkpoints remain explicit.

The A09 test-function checkpoint passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1070 public theorems and checked 1600 references across 2012 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A09 · done · normalized Euler comparison

Queue read at bootstrap `658a2c30119daab8dca179b1f0f2d8314dc9dd3e`, after the separate test checkpoint `2517d1b`. The target in [UnitaryGlobal](../Manin/UnitaryGlobal.lean) is `unitary_lemma_8_1`. It takes the original character hypotheses, the full zeta and simple-pole Tauberian inputs, and the four specializations listed below. [UnitaryShell](../Manin/UnitaryShell.lean) evaluates the geometric sums for unramified primes. [UnitaryEulerProduct](../Manin/UnitaryEulerProduct.lean) proves the product identity by taking the limit of finite deletions from A05. Absolute convergence gives domination, and only the unit ideal survives. This proves nonvanishing in the convergence region and identifies the limit of the reciprocal products with the ordinary ideal series.

[UnitaryMellin](../Manin/UnitaryMellin.lean) cancels the phases of the selected character. [UnitaryGamma](../Manin/UnitaryGamma.lean) proves holomorphy and nonvanishing on Re s > 0 of the product of Γℝ(s+δ+iτ) and πΓℂ(s+|m|/2+iτ) in Mathlib’s Deligne convention. The factor π at each complex place comes from the polar integral with measure 2 dx dy / r². The complex absolute value in the idèle norm is r². The real measure is dx/|x|. Normalize every finite unit group to volume one, absorbing the finitely many different-dependent constants by rescaling Haar measure. In `UnitaryHaar` the regular Borel Haar measure has global box volume 2^r₁ (4π)^r₂, with ordinary radii from 1 to exp(1) and finite units. This fixes the scalar. Auxiliary deletions are optional under this normalization. `unitary_lemma_8_1_aux` also allows any larger prime support and restores the original sums by A08.

### A09 external applications

* `UnitaryLocalData` uses compactness of local integer rings and the classification of continuous unitary characters at infinity. The parameters must agree with the actual restriction to idèles with identity finite component. See [Poonen, Tate’s thesis, §4 and Corollary 4.15](https://math.mit.edu/~poonen/786/notes.pdf).
* `UnitaryMellin` supplies the real and complex radial Gaussian integrals on Re s > 1, in the conventions of [Tate §2.5](https://sites.math.rutgers.edu/~alexk/2023S572/Tate1950.pdf#page=20).
* `UnitaryContinuation` specializes [Tate, Main Theorem 4.4.1](https://sites.math.rutgers.edu/~alexk/2023S572/Tate1950.pdf#page=50) and [Poonen, §5.10, Theorem 5.16](https://math.mit.edu/~poonen/786/notes.pdf#page=34) to the explicit tensor. It provides normalized regular Haar measure, integrability and equality to the actual integral on Re s > 1, and differentiability away from the two exceptional quasi-characters.
* `UnitaryFactorization` specializes [Tate, Theorem 3.3.1 and §§2.5, 4.5](https://sites.math.rutgers.edu/~alexk/2023S572/Tate1950.pdf#page=57) to this same integral. It includes restricted-product factorization and the local decomposition into unit-volume shells. The omitted integrals equal one. The input ends with a product of shell sums and archimedean integrals. Constructing the Haar measure, proving the general global integral theorem, and deriving those local integration formulas from measure theory remain external. Lean supplies the ordinary ideal-series identity, the comparison factor, both character comparisons and both limits.

A09 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1080 public theorems and checked 1629 references across 2060 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A10 · done · finite ramification

Read bootstrap `658a2c30119daab8dca179b1f0f2d8314dc9dd3e` under RUN with arithmetic parent `17e614f5b240113b66f055882f2d919333ad9e7b`.

In `UnitaryRamification.lean`, `unitary_tail_units` bounds the image of the whole product of local unit groups outside a finite set by the open unit ball around one. Otherwise the counterexamples indexed by finite sets converge to one by `narrow_idele_tendsto`, which checks the idèle and its inverse in the restricted product. Every natural power stays in the subgroup, so `unitary_small_powers` forces the image to equal one.

`unitary_finite_ramification` gives `NarrowUnramified` for every modulus whose support covers the same exceptional set. Only continuity and unit norm are needed for the multiplicative character. There is no finite order restriction or new literature input.

A10 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1082 public theorems and checked 1632 references across 2062 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A11 · done · common omitted primes

Read bootstrap `658a2c30119daab8dca179b1f0f2d8314dc9dd3e` under RUN with arithmetic parent `bda115425dde2f9246cf2d1c31a06712aaa04fb2`.

In `UnitaryCommon.lean`, `unitaryBelow_dvd` identifies the primes dividing a base-induced modulus by contraction. `unitary_modulus_mono` proves stability of support under enlargement. The finite union of the contractions of the A10 exceptional sets together with the prescribed base set works for all the characters and every further enlargement by `unitary_common_support`. With an empty family `unitary_common_empty` works with the initial set itself.

`unitary_common_cover` also covers the full supports of arbitrary individual moduli, including extra primes used for comparisons. The choices depend on the finite family. No new literature input is required.

A11 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1087 public theorems and checked 1636 references across 2072 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A12 · done · simultaneous norm windows

Read bootstrap `5384e8626a20ea475e8bde92be4b1233b291f083` under RUN with arithmetic parent `12dfd72b0e57a1706b2b0d58983b1054b599d2bd`.

In `UnitaryTrivial.lean`, `unitary_trivial_windows` uses `UnitaryFullZeta` and `SimplePoleTauberian` with the zero perturbation to count the actual norm windows. Both means equal the deleted residue in the limit. This needs neither a character comparison nor GRS.

In `UnitaryFamily.lean`, `unitary_enlarged_windows` transports the comparison for a nontrivial character and proves both limits. `unitary_family_windows` starts from individual admissible moduli, requiring `UnitaryTate` only for nontrivial characters. After a common enlargement every larger base set works, with the exact product of inverse extension factors in the ordinary residue. `UnitaryWindowResult` gives zero for both nontrivial means and the enlarged residue for the trivial character.

`unitary_family_global` chooses admissible moduli by continuity and applies A09 to continuous unitary characters trivial on principal idèles and the positive diagonal. Its explicit inputs are `UnitaryFullZeta`, `UnitaryLocalData`, `UnitaryMellin`, `UnitaryContinuation`, `UnitaryFactorization` and `SimplePoleTauberian` as documented at A09. The set depends on the family and the limits are pointwise.

A12 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1091 public theorems and checked 1653 references across 2078 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A13 · done · real Gaussian Mellin integral

Read bootstrap `5384e8626a20ea475e8bde92be4b1233b291f083` under RUN with arithmetic parent `fef6de2b8f267e2b06b60a402ded0caf9ae2fdd1`.

In `UnitaryReal.lean`, `unitary_half_gaussian` substitutes the square and scales the Gamma integral on the positive half-line. `unitary_real_mellin` uses reflection and evenness to recover the integral on the line. The half-lines are disjoint, with zero included on the nonpositive side. The integrand there has value zero at zero by division by zero in Lean, and the singleton is null. Combining powers only requires strictly positive arguments.

`unitary_real_integral` evaluates the actual signed test for both parities and all real shifts with dx/|x| when Re(s) > 1. `unitary_real_integrable` proves integrability from the nonzero value of the Bochner integral, since Mathlib assigns zero to a nonintegrable function. No literature hypothesis is required.

## A14 · done · complex Gaussian and joint evaluation

Read bootstrap `5384e8626a20ea475e8bde92be4b1233b291f083` under RUN with arithmetic parent `fef6de2b8f267e2b06b60a402ded0caf9ae2fdd1`.

In `UnitaryComplex.lean`, `unitary_complex_mellin` uses polar coordinates with angular length 2π, the Jacobian r and density 2/r². The radial substitution from A13 gives π times Deligne’s Γℂ at s + |m|/2 + it. `unitary_complex_integral` checks the angular factor for every integer m and handles zero separately. `unitary_complex_integrable` obtains integrability from nonvanishing as in A13.

`unitary_mellin_all` proves `UnitaryMellin` without hypotheses. `unitary_arch_integral` now identifies the full Gaussian product with `unitaryGamma` in Re(s) > 1. This removes the A09 and A12 Mellin premise without changing their interfaces.

A13 and A14 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1100 public theorems and checked 1665 references across 2094 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A15 · done · archimedean parameters

Read bootstrap `8a43bab472e25fc5e720364ca77a8d5a6de3e4c8` under RUN with arithmetic parent `5c05860bf960a47c622713401aaf089af53fe22b`.

In `UnitaryFrequency.lean`, `unitary_frequency` matches the argument of a continuous unitary character of the real line at a small positive number. Its agreement subgroup with the resulting exponential is dense. A least positive agreement point would have a smaller half with the same image under both characters, since their squares agree and the real parts select the same square root. Continuity extends agreement everywhere.

In `UnitaryParameters.lean`, `unitary_real_parameter` separates the sign at −1 from the positive line. `unitary_complex_parameter` obtains the integer angular frequency from periodicity at 2π and divides the radial frequency by two for the squared norm. In `UnitaryComponents.lean`, `unitary_matches_exists` splits the infinite idèle into individual components and proves the parameter clause of `UnitaryLocalData`. No character classification theorem remains as an assumption. The separate compactness clause is supplied by `Manin.valuation_integer_compact` in the coordinator’s `Manin/ValuationCompact.lean` at the above bootstrap revision.

## A16 · done · normalized comparison for the family

Read bootstrap `8a43bab472e25fc5e720364ca77a8d5a6de3e4c8` under RUN with arithmetic parent `5c05860bf960a47c622713401aaf089af53fe22b`.

In `UnitarySimultaneous.lean`, `unitary_simultaneous` chooses a common set after fixing the characters. For every further enlargement it proves unramifiedness and the exact ordinary residue with the inverse extension factors at precisely those omitted places. It supplies the comparison and both zero means in the nontrivial case, and both ordinary residue limits for the trivial character. There is no assertion of uniformity across characters.

The character hypotheses are continuity, unit modulus, and triviality on principal idèles and the positive archimedean diagonal. A13–A15 supply both Mellin evaluations and all archimedean parameters. The remaining analytic inputs are `UnitaryFullZeta`, `UnitaryContinuation` and `UnitaryFactorization` per field and `SimplePoleTauberian`, in the precise A09 normalizations. The explicit local compactness argument is the A15 coordinator interface. Neither `UnitaryTate` nor any cancellation limit is a premise.

A15 and A16 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1105 public theorems and checked 1672 references across 2118 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A17 · done · finite multiplicative integrals

Read bootstrap `3ec2e99956fa19c6d180b45b1222adf1a4457e95` under RUN with arithmetic parent `1e28693704b29e40d24a3fdca21e65a08e1ffbec`.

In `UnitaryStrata.lean`, `unitary_finite_haar` constructs a Haar measure giving the units mass one from compactness of the local integers (the A15 coordinator interface). The measurable strata in `unitaryStratum_union` are disjoint and by `unitaryStratum_image` are translates of that unit group by powers of any uniformizer.

In `UnitaryLayer.lean`, the local twist uses the actual character and norm on the single-place insertion. `unitary_local_norm_one` and `unitary_local_ratio` identify their values independently of uniformizer. At every prime dividing the modulus, regardless of multiplicity, `unitary_omitted_integral` reduces the inverse-character test to the unit indicator, with both integrals one. For Re(s) > 0, unramifiedness and unit modulus suffice for `unitary_away_integral`. It proves integrability by summing the integrals of the norms on the strata, the value `unitaryShell` and the absolute value integral 1/(1 − N(P)^(−Re(s))). There is no additional literature input.

A17 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1117 public theorems and checked 1699 references across 2151 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A18 · done · additive Schwartz tests

Read bootstrap `199b96538726a59f83f4cac7de3fb2f40e58e9e9` under RUN with arithmetic parent `604eb987d7e77eafd97c430c2ac9721ecc4175fe`.

In `UnitarySchwartz.lean`, `unitary_gaussian_schwartz` bounds every derivative by induction using the linear logarithmic derivative. `unitary_schwartz_mul_pow` permits polynomial factors from real-linear complex forms. `unitary_real_schwartz` and `unitary_complex_schwartz` treat both parities and every integer angular exponent on the underlying real vector spaces, using the original polynomial formulas even at zero.

In `UnitaryTensor.lean`, `unitary_tensor_schwartz` applies a real linear equivalence to the Euclidean product, scaling complex coordinates by √2 to recover the exponent −2π. The proof allows either finite index type to be empty. `unitary_gaussian_tensor` identifies the actual infinite test at every point in mixed coordinates. These additive Schwartz results use no analytic assumptions and are separate from the A13–A14 multiplicative integrals.

## A19 · done · finite cylinder transport and exhaustion

Read bootstrap `199b96538726a59f83f4cac7de3fb2f40e58e9e9` under RUN with arithmetic parent `604eb987d7e77eafd97c430c2ac9721ecc4175fe`.

In `UnitaryBox.lean` the annuli of radii 1 through exp(1) have mass 2 for dx/|x| and 4π for 2 dx dy/r². `unitary_box_mass` matches their product to the global normalization, with finite unit masses one by A17. In `UnitaryTail.lean`, `unitary_compact_tail` kills the entire subgroup of local units with identity omitted and infinite components. In `UnitaryExhaust.lean`, `unitary_exhaust` proves convergence of integrals over the increasing cylinders for any integrable function on the idèles. Each cylinder leaves the archimedean and omitted components free and requires unit valuation outside the finite set of additional primes.

In `UnitaryTransport.lean`, `unitary_local_L1` proves integrability of the true local factors. The remaining `UnitaryCylinderTransport` is a finite-coordinate change of variables for the global integral restricted to each cylinder. It requires factoring the tensor, character and norm in those coordinates and transporting regular Haar measure to the finite factors and compact unit tail with its probability measure. Its hypotheses include the proven tail identity, the individual integrability statements and the matching box normalization. Its conclusion contains only finite products of actual local integrals. See [Tate §§3.3 and 4.5](https://sites.math.rutgers.edu/~alexk/2023S572/Tate1950.pdf) for the restricted product method. The specialized transport statement is an explicit input.

`unitary_transport_factorization` uses A17 on the distinct divisors and the additional finite coordinates, then takes the limit by dominated convergence using the given global integrability. The A09 shell product uses full zeta convergence. The resulting `UnitaryFactorization` retains archimedean integrals for evaluation by A13–A14. No infinite product identity or local integral value is a transport premise.

A18 and A19 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1132 public theorems and checked 1724 references across 2193 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A20 · done · application to the simultaneous limits

Read bootstrap `f72b996727d2125e1b3c272abaa3f25c8acf1812` under RUN with arithmetic parent `04e9da648941329bc6aa70573f2dbd949702ea40`.

In `UnitaryApplication.lean`, `unitary_schwartz_continuation` supplies the actual additive test data from A18. `unitary_simultaneous_of_transport` combines it with A17–A19 and A16. For each fixed family, all further enlargements preserve the comparison for nontrivial characters, both zero limits, and the two trivial limits with the exact omitted residue. The character and its conjugate avoid the two exceptional quasi-characters 1 and the idèle norm by `tateLine_avoids_poles` and `tateLine_star_avoids_poles`. Restriction to the positive diagonal forces the putative exponent to be 0 or 1 respectively, contradicting nontriviality. The trivial character uses only the ordinary pole and Tauberian argument.

The remaining Tate inputs are precisely `UnitarySchwartzContinuation` and `UnitaryCylinderTransport` per field. The former specializes [Tate 4.4.1](https://sites.math.rutgers.edu/~alexk/2023S572/Tate1950.pdf#page=50) and [Poonen 5.16](https://math.mit.edu/~poonen/786/notes.pdf#page=34) to the test with compact locally constant finite factors, standard outside the omissions, and the mixed Schwartz tensor. One still needs the global regular Haar measure with box mass 2^r₁ (4π)^r₂, absolute convergence and agreement with the integral for Re(s) > 1, and differentiability away from the two exceptions. The latter is the finite change of variables described at A19. No shell formula, Schwartz membership, infinite product identity or cancellation is assumed. The ordinary inputs remain `UnitaryFullZeta` and `SimplePoleTauberian`. Local compactness is the explicit coordinator interface `valuation_integer_compact` from A15.

A20 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1134 public theorems and checked 1730 references across 2197 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A21 · done · topological cylinder coordinates

Read bootstrap `0cbba0007eb53808565c69549f89c53e243313fd` under RUN with arithmetic parent `d8e1c24b7029cae6d8972854a8ed89390c38e21a`.

In `UnitaryInfinity`, `UnitaryPack` and `UnitaryFront` the free coordinates are the real and complex unit groups, one local multiplicative group for each distinct prime dividing the modulus, and another block for S. `UnitaryKernel` proves openness of the actual A19 cylinder and compactness of its tail from the local integer compactness of A15. The tail consists of idèles with identity infinite and selected parts and unit valuation everywhere. It is a continuous image of the product of local unit groups.

In `UnitaryCoordinates`, `unitaryCoordinates S` is a continuous multiplicative equivalence to the cylinder subgroup. It uses the idèle topology with both value and inverse. The inverse reads off the free components and divides out their product to recover the tail. In `UnitaryRect`, `unitary_cylinder_coordinates` packages the equivalence, openness, compactness and box formula. `unitaryJoin_omitted`, `unitaryJoin_additional` and `unitaryJoin_infinity` identify the individual insertions. `unitaryJoin_box` gives exactly the two archimedean annuli, unit groups in both finite blocks and the whole compact tail. No further external premise is used.

A21 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1173 public theorems and checked 1779 references across 2357 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A22 · done · restriction of Haar measure

Read bootstrap `74c13334b03d79d8f0de137b3e67334d2fc51e9a` under RUN with arithmetic parent `d872bfab0b0c3e6a068a918ce7d37c43f3682bb7`.

In `UnitaryScaling` and `UnitaryDensity`, multiplication scales additive volume by the real absolute value or the square of the complex radius. The resulting measures on units from dx/|x| and 2 dx dy/‖z‖² are invariant and σ-finite, with annulus masses 2 and 4π. The value assigned by the lift at zero is immaterial by absolute continuity. `UnitaryCountable` supplies second countability for local groups and the idèles. `UnitaryUniqueness` compares an invariant measure on product coordinates to the pullback from an open subgroup using σ-finiteness and equality on one box of finite positive mass.

In `UnitaryProductMeasure`, `unitary_tail_probability` supplies invariant probability on the compact tail. `unitary_product_mass` uses unit mass on each finite unit group and the archimedean integrals. `unitary_cylinder_measure` proves equality to the restricted global measure under the A21 map for every normalized family and invariant tail probability. The finite local σ-finiteness instances follow from Haar measure and local compactness with second countability. The global restriction is σ-finite by σ-compactness of the coordinates. The common nonzero finite mass forces scalar one. The compactness argument remains the A15 coordinator interface. There is no new literature input.

A22 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1207 public theorems and checked 1829 references across 2421 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A23 · done · Fubini on the actual tensor

Read bootstrap `b54e068b57ebf1c9d4c8f74f6ff6791ec94ea1ec` under RUN with arithmetic parent `350ceab5c7372835fc28f05fed012b50306741f2`.

In `UnitaryFactors`, `unitaryJoin_factors` decomposes the finite test, character and norm. The compact tail has norm one and is killed by the A19 identity. Its finite test is one. Prime powers in the modulus still give one omitted coordinate per distinct prime. In `UnitaryInfiniteFactors`, `unitaryInfinity_factors` uses the actual archimedean parameters and squared complex radii.

In `UnitaryFubini`, `unitary_infinite_fubini` and `unitary_block_fubini` give the corresponding product integrals including empty products. Integrability of each finite block follows from local integrability. The mixed integral is nonzero by the Gaussian evaluations, giving `unitary_infinite_L1`. `unitary_cylinder_transport` applies A22, Fubini and probability of the unit tail. Only the local compactness argument is required to prove `UnitaryCylinderTransport`. Finally `unitary_factorization_of_full_zeta` applies A19 to take the limit under the global integrability in the statement. This removes both transport and factorization as assumptions. Full zeta and the coordinator compactness interface remain explicit.

A23 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1217 public theorems and checked 1869 references across 2453 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A24 · done · simultaneous limits from global continuation

Read bootstrap `f1ca3b43f7d8b87b85979e0b2f2c332c4685bc96` under RUN with arithmetic parent `494ec90e3820f75dd9e9c6f2808de896921e6184`.

Manin.unitary_simultaneous_of_continuation supplies A23 to A20. The character decomposition and finite-cylinder Fubini comparison are proved. There is no factorization, transport, finite-order or cancellation hypothesis. The local compactness input on valuation rings matches the coordinator's valuation_integer_compact. On every enlarged omitted set the limits use the original norm windows and both weights, with zero for nontrivial characters and the deleted Euler factors multiplying the ordinary residue otherwise.

The ordinary series input is UnitaryFullZeta (Voight §26.2, Thm 26.2.3). The separate positive-coefficient input is SimplePoleTauberian (Kato 2015, Thm 3.1). For UnitarySchwartzContinuation see [Tate, Main Theorem 4.4.1](https://sites.math.rutgers.edu/~alexk/2023S572/Tate1950.pdf#page=50) and the Schwartz–Bruhat formulation in [Poonen, Thm 5.16(a,b)](https://math.mit.edu/~poonen/786/notes.pdf#page=34). The global zeta integral converges absolutely for exponent greater than one and extends meromorphically in the character, holomorphically off the trivial and norm characters. On the principal quotient the line χ |·|^s has exponent Re s. The positive diagonal and its norm exp([K:ℚ] t) exclude both exceptions for nontrivial χ and its conjugate by tateLine_avoids_poles and tateLine_star_avoids_poles.

The specialization still requires identifying the adelic test, principal quotient, Haar convention and holomorphic parameter with the published theorem. A18 provides the additive Schwartz property of the mixed polynomial Gaussian including zero and empty factors. At finite places the locally constant compactly supported factors are integer-ring indicators except at omitted primes, where the inverse character on units is extended by zero. The global regular multiplicative measure is supplied in this input. A21–A23 compare its restrictions with finite units of mass one, real dx/|x| and complex 2 dx dy/|z|², giving box mass 2^r₁ (4π)^r₂. A positive constant change of Haar scales the integral and continuation together. No functional equation or Tate residue formula is needed.

A24 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1218 public theorems and checked 1871 references across 2454 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A25 · done · construct normalized global Haar measure

Read bootstrap `f1ca3b43f7d8b87b85979e0b2f2c332c4685bc96` under RUN with arithmetic parent `0be0befbf1ac7fa74407b75e719076bf4bcb3168`.

UnitaryNormalization uses compact valuation rings, independently of continuation. In the modulus-one cylinder with empty extra support both finite blocks are empty. The compact tail and the archimedean closed annuli with interior give unitaryBox_compact_interior by the open embedding. This proves unitaryIdele_locallyCompact and unitaryBox_mass for any Haar measure. In unitaryHaar_exists_unique the Haar measure attached to that positive compact has box mass one. Scaling by 2^r₁ (4π)^r₂ gives the unique regular UnitaryHaar. Only then does unitaryHaar_cylinders use A22 to identify its restrictions simultaneously for every normalized local system and invariant probability tail.

## A26 · done · global Schwartz–Bruhat test

Read bootstrap `f1ca3b43f7d8b87b85979e0b2f2c332c4685bc96` under RUN with arithmetic parent `0be0befbf1ac7fa74407b75e719076bf4bcb3168`.

UnitaryBruhat uses the elementary tensor criterion in [Poonen, Tate’s thesis, §5.4, p. 28](https://math.mit.edu/~poonen/786/notes.pdf#page=28). A single product is a one-term linear combination. UnitaryPureTest specifies local Schwartz functions, finite locally constant compactly supported tests and a uniform cofinite set of standard indicators. The separate finite multiplicative support at each argument ensures the product means the usual restricted tensor. Given UnitaryReady and UnitarySchwartzTest, unitary_pure_test proves the identity on additive adèles, including zero coordinates. In unitary_test_at_zero the value is zero at omitted places and one elsewhere. This criterion needs no additional hypothesis on the whole finite adèle ring.

A25 and A26 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1225 public theorems and checked 1884 references across 2471 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A27 · done · specialize the general Tate integral

Read bootstrap `4c8044e8c067c324ca4cd09f0ed77114beb7456b` under RUN with arithmetic parent `3a5f4c19c3abfca351d3cb6e90e979af513cd4c8`.

UnitaryGeneralTate states only the convergence and regularity part of [Poonen, Tate’s thesis, Thm 5.16(a,b), p. 34](https://math.mit.edu/~poonen/786/notes.pdf#page=34) on arbitrary elementary tensors and arbitrary unitary idèle-class lines, with a fixed regular multiplicative Haar measure. Its proof of convergence uses absolute values. [Tate, §4.4, definition and Main Theorem 4.4.1](https://sites.math.rutgers.edu/~alexk/2023S572/Tate1950.pdf#page=49) uses a test class with Fourier and convergence conditions. We use the published Schwartz–Bruhat formulation in Poonen, where [§5.4](https://math.mit.edu/~poonen/786/notes.pdf#page=28) gives the tensor criterion and Fourier stability. No independent Fourier admissibility assumption occurs in Theorem 5.16. Neither the ideal series nor the inverse character tensor enters the general input.

unitary_specialize_tate supplies A26 membership and uses the continuous descended character in UnitaryReady. unitary_class_module expands the quotient norm with archimedean multiplicities and finite negative-order exponents. unitary_class_line proves continuity and exponent Re s, so values never vanish. The two exceptional equality tests pull back to the trivial character and the idèle norm respectively. A25 constructs the desired measure and Haar uniqueness gives a finite scalar. Both the integral and its differentiable continuation scale by that scalar. This derives UnitarySchwartzContinuation for A24 from the general theorem and compact valuation rings. The remaining external identification is the literature theorem itself in these number-field adèle and quotient models, with holomorphy expressed as complex differentiability on each line. No functional equation or residue comparison is assumed.

A27 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1228 public theorems and checked 1892 references across 2481 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A28 · done · audit and apply the three analytic sources

Read bootstrap `386c07263792a53f9ea18554c32c9c70b1b33d50` under RUN with arithmetic parent `64966c6f4a1310c7380786ddab9766785356b586`.

[Voight, Quaternion Algebras, §26.2.1, Theorem 26.2.3 and (26.2.4)](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_26) gives convergence for Re s > 1 and continuation to Re s > 0 with a positive simple-pole residue. UnitaryVoight uses absolute summability on all nonzero integral ideals, since absolute values give the ordinary series at Re s. This justifies unordered summation. unitary_full_group separately proves grouping into the cardinalities of the finite norm fibers at modulus one. The pole-cleared function H is analytic and H(1) is the positive real residue from the class number formula. unitary_voight_residue restricts H to the real right-hand approach and identifies fullZetaScaled term by term, including the cast of the real sum. unitary_voight_apply uses the divided difference at one to obtain a holomorphic regular part on all of Re s > 0, an open neighborhood of the whole closed half-plane Re s ≥ 1.

[Kato, Thm 3.1, p. 5](https://arxiv.org/pdf/1406.0427#page=5) with d = m = ℓ = 1 has Γ(1) = 1 and no logarithmic factor. UnitaryKato uses the positive-index ratio to AX. In unitary_kato_apply positivity of A gives a genuine pole from the analytic extension of (s−1)L with value A. Nonnegative coefficients and absolute convergence pass to the positive indices after removing the zero padding. The real cutoff n ≤ X gives precisely the sum from 1 through the natural floor of X. Multiplication by A gives the limit after division by X. The existing Hecke argument supplies nonnegativity and absolute convergence for the three twists.

unitary_simultaneous_of_literature combines both specializations with A27 and A24. For the given continuous unitary characters trivial on principal idèles and the positive diagonal, the remaining analytic premises are UnitaryVoight in each extension, UnitaryGeneralTate in each extension and UnitaryKato. The geometric input is compactness of the valuation rings (coordinator valuation_integer_compact). No special continuation, factorization, cancellation, GRS or finite order is required.

A28 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1233 public theorems and checked 1901 references across 2490 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A29 · done · effective count for completely split primes

Read bootstrap `1e1c9a92c85a0feb05e8cacc9b151a9c2a5d134c` under RUN with arithmetic parent `8d0ae40bb121f4c288aae3c047cd8782b000fcd0`.

For §19, Marking prime divisors, UnitaryChebotarev uses [Thorner–Zaman, arXiv v3 (1.1)–(1.2)](https://arxiv.org/pdf/1803.02823#page=1) over ℚ, whose prime ideals are indexed by rational primes of norm p. The common positive constants c, B, A control the exponential, range and error respectively. With n the absolute degree and D the absolute discriminant, take x ≥ 3 and log x ≥ B((log D)²/n + n(log n)²). The error inside the class-density factor is bounded by A x exp(−c √(log x/n)). The exceptional term is θ Li(x^β), with fixed 0 < β < 1, θ in {−1,0,1} depending on the class and zero for no exceptional zero. A dummy β then suffices. Li integrates from 2. Changing its additive constant is harmless within this error. The rational base includes degree one in (1.2).

The external input packages the order of an unramified Frobenius representative as its residue degree by [Sutherland, §7.3](https://math.mit.edu/classes/18.785/2019fa/LectureNotes7.pdf#page=6). Only its conjugacy class enters. unitary_identity_primes proves via g e f = n that unramified identity is equivalent to exactly n primes above p. unitarySplit is definitionally the set in bootstrap Manin/NilSplitting.lean (nilSplitPrimes). unitary_degree_one_primes gives all primes when n = 1. unitary_identity_density uses the order of the Galois group to give 1/n.

unitary_split_estimate bounds the discrepancy from x/(n log x) by a constant times x/(log x)² for all sufficiently large real x. The threshold may depend on the field and its fixed exceptional zero. UnitaryLi proves the needed logarithmic integral estimates by differentiation and UnitaryDecay absorbs both errors. unitary_exclude_estimate loses at most the cardinality of an arbitrary fixed finite set, absorbed by the same scale. The counting convention includes the upper endpoint. Neither window formula is an input.

A29 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1243 public theorems and checked 1909 references across 2522 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A30 · done · fixed-ratio half-open prime counts

Read bootstrap `171d063f3b5d28fe240931f5b0e747531fd420ba` under RUN with arithmetic parent `ae695d34d9f4f3e02e89f2a59649913b943e45ca`.

UnitaryPrimeWindow defines the positive elements of a set strictly below a real cutoff and differences of these sets. unitary_mem_window proves that a lower-endpoint prime belongs while an upper-endpoint prime is omitted. unitary_boundary isolates at most one integer when passing from ≤ to <. In UnitaryRatio the estimate survives this change. For every fixed 0 < a < b, unitary_window_ratio gives the count in [aR,bR) times log R / R tending to δ(b−a). The positive constant for unitary_split_window_ratio is (b−a)/[E:ℚ] after deleting any given finite set. The only external input here is A29’s UnitaryChebotarev.

## A31 · done · uniform reciprocal sums on marked windows

Read bootstrap `171d063f3b5d28fe240931f5b0e747531fd420ba` under RUN with arithmetic parent `ae695d34d9f4f3e02e89f2a59649913b943e45ca`.

UnitaryError uses the quantitative estimate from A29. After division by x² the discrepancy has an integrable majorant C/(x log² x) near infinity, with primitive −C/log x. On the bounded initial range the count is monotone. The boundary term count(x)/x tends to zero. UnitaryAbel applies partial summation from 2 and changes ≤ to < with an error at most 1/x. unitary_reciprocal_limit gives convergence of the strict sum minus δ log log x to a constant depending on the set. unitary_window_mass subtracts two strict sums, so the constant cancels and the absolute error is less than ε for every V > U once U is sufficiently large. unitary_split_window_mass applies this to [U,V) after any fixed finite exclusions. The threshold depends on ε, the fixed field including any exceptional zero, and the exclusions. Only UnitaryChebotarev is external.

A30 and A31 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1255 public theorems and checked 1923 references across 2570 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A32 · done · disjoint marked prime windows

Read bootstrap `c17960baa87361af06f7534f0bb047749116cdf4` under RUN with arithmetic parent `00c0f01e8ccacfbc65a66123187febc07d215e92`.

Checked the bundled v1 source, §19 Marking prime divisors and §33 Choice of the windows including One marking for all rounds. Write L = log B and s = s₀ r^k with r = 1+γ. UnitaryBlocks uses γ = 1/(2000(N+1)²), index 0 for the last slot and N for the highest block (reverse the positive indices for manuscript order). unitary_block_bounds, unitary_block_gap and unitary_block_slots give the width, upper endpoint below 1/10, gap 20(N+1)γ and ordered interior subintervals with positive gaps for any finite slot count. Reflect [u,u′] to [1−u′,1−u]. Index the finite family by all pairs of factor and slot, retaining each slot’s label. Repeated initial intervals are allowed. unitary_centers normalizes each interval into a single period, chooses disjoint subintervals there and scales back. This chooses endpoints once for all rounds, even for translates of one slot against itself.

unitary_marked_windows applies to every such family in [9/10,1] and every fixed finite exclusion set. It gives disjoint windows for all distinct label-round pairs. For every ε > 0, for all sufficiently large s₀, simultaneously for every label, every k and all L ≥ 1 and β > 0 with s ≤ (1−β) log L, they are nonempty and their masses differ from δ(b−a)s by less than ε. Here a < b are the chosen reflected endpoints and δ is inverse absolute degree. unitary_split_slot_size gives the two-sided linear bounds. All primes have L^β ≤ log p < L exp(−0.9s), so for fixed β their minimum grows uniformly. unitary_dyadic_mass proves that keeping only full dyadic blocks costs a uniform vanishing error by the inner and outer window bounds. unitary_slot_base transfers the scale bounds to dyadic left endpoints. unitary_interval_lower and unitary_twice_uniform give the lower bound on choices in any fixed positive relative subinterval and the normalized reciprocal weight bound.

unitary_slot_gap and unitary_slot_power separate the ordered scales. unitary_last_scale bounds log Q between d(s) exp(γs) and d(s) exp(2γs), with 2d(s) negligible. unitary_depth_floor gives the other depth inequality. unitary_cost proves the small cost condition with the ceiling in T and multiplicities (1+T)^(i−b−1) for any block log bounds U satisfying the indicated gap with a fixed multiplier. unitary_round_reciprocal and unitary_slot_loss give vanishing inverse-round sum and negligible log loss from two choices per slot, uniformly in the number of rounds.

Only A29’s UnitaryChebotarev is external. The comparison application still supplies its concrete finite label list, contact measures, block log bounds from those contacts and the initial and final round selection. Neither the marked box replacement lemma nor the subsequent contact and cusp estimates are asserted here.

A32 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1288 public theorems and checked 1967 references across 2624 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A33 · done · distinguished primes and narrow reciprocity

Read bootstrap `69fef63e65416c9d20e7be217a8819a6665536b8` under RUN with arithmetic parent `1fd54877ae0fa4efe2048bfee56592e9f13d7a1f`.

The independent input UnitaryArtin is the integral-ideal restriction of the full ray field statement. See [Sutherland, Fall 2019, Definition 21.3 and Remark 21.5](https://math.mit.edu/classes/18.785/2019fa/LectureNotes21.pdf#page=4), [§22.5](https://math.mit.edu/classes/18.785/2019fa/LectureNotes22.pdf#page=11) and [§7.3](https://math.mit.edu/classes/18.785/2019fa/LectureNotes7.pdf#page=6). For the finite ideal q and every real place, the extension is abelian, the kernel is generated by principal elements positive at real embeddings and congruent to one at the full finite depths, and away from q primes are unramified with Artin order their relative residue degree. This input has no common splitting field or distinguished-prime conclusion. unitary_artin_class applies narrowClass_eq_iff_local at the unit ideal.

unitary_split_fiber and unitary_fiber_below use the Galois fundamental identity at the top and multiplicativity of residue degrees down the tower. unitary_distinguished works for any chosen base place over p. Lying over and unitary_rational_norm give norm p, the support condition gives coprimality, and the relative degree in the ray field is one. unitary_marking_primes makes all choices simultaneously, including the base choice. The application must supply its number fields, each full ray field with the above reciprocity input, the embeddings in a common finite Galois extension, and equality of the modulus support with the places above the excluded rational primes. No tower splitting or class comparison remains assumed.

## A34 · done · class counts, arbitrary intervals and exact division

Read bootstrap `69fef63e65416c9d20e7be217a8819a6665536b8` under RUN with arithmetic parent `1fd54877ae0fa4efe2048bfee56592e9f13d7a1f`.

For §19 (normclass), unitary_ray_estimate supplies a single constant over every narrow class and X ≥ 1 with error at most B X^(1−1/[K:ℚ]). It uses the existing NarrowGRS only for degree at least two. In degree one the reduced progression counts have error at most one per unit residue and the map onto the narrow classes has equal fibers. The coefficient unitaryRayDensity is the deleted full residue divided by Nat.card (NarrowClass q). Under UnitaryRaySupport, unitary_ray_residue groups each deleted prime ideal exactly once over S, giving the product of the inverse unitaryLocalZeta factors including ramified places. Positivity uses the full residue in higher degree as in A28. unitary_ray_linear and unitary_ray_class_linear are valid at every positive scale.

UnitaryInterval allows any set between the open and closed intervals with endpoints 1 ≤ a < b ≤ 2. unitary_ray_interval squeezes the box count between prefix differences using bX−1 and aX−1 to cover either endpoint convention, giving density times (b−a) after division by X. unitary_interval_uniform makes this simultaneous over classes. unitary_ray_division and unitary_ray_division_card give an exact bijection for a prescribed ideal D prime to the modulus, with scale X/N(D) and target class [D]⁻¹ c, even when the residual ideal is again divisible by D.

A33 and A34 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1313 public theorems and checked 2007 references across 2682 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A35 · done · Finite squarefree sieve

Read bootstrap `9e85735f4b301028890153556df5cc93783b974f` under RUN with arithmetic parent `609bf69aa9e0c5729420d4542e2df65a7eb707cd`.

Theorem `unitary_finite_sieve` works on actual tuples of integral ideals with separate labels even for repeated fields. Exact division changes the ray classes and scales. Successive removal gives the product of inverse local zeta factors. The disjoint alternatives of zero or one labeled degree-one divisor give the multiplier 1 + nₚ/p. Each prime ideal occurs once regardless of ramification. Omitted primes cannot divide the product. Inputs are the stated interval and support conditions and NarrowGRS only in degree at least two.

## A36 · done · Uniform tail and Euler density

Read bootstrap `9e85735f4b301028890153556df5cc93783b974f` under RUN with arithmetic parent `609bf69aa9e0c5729420d4542e2df65a7eb707cd`.

The classification `unitary_collision_iff` includes higher residue degree, repeated prime ideals and distinct divisors across labels. With D the sum of field degrees and C the box bound, `unitary_square_tail` bounds the normalized error by a finite subsum of D(D+1)C/p² uniformly in positive scales and classes. This uses the linear box bound available from the same higher-degree input. Independently `unitary_sieve_product` proves positive convergence from the actual local factors with discrepancy at most (D+D²)/p². No new literature input.

A35 and A36 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1359 public theorems and checked 2095 references across 2802 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A37 · done · Lemma 19.1 on actual ideal tuples

Read bootstrap `9e48d2aea80260515c3950e46e3bf656edee8d24` under RUN with arithmetic parent `85eb1c20c6bf71a12c89d4947217bd7fc9db4282`.

Theorem `unitary_scalar` divides the squarefree count by the product of scales. The limit `unitaryScalar` multiplies the product of interval lengths and ray densities by the Euler product over primes outside S. The omitted factors in each ray residue are given by `unitary_ray_residue`. Product order on the finite family of scales requires only that the minimum grows. The finite class argument `unitary_vary_classes` allows changing classes on any filter. Theorems `unitary_scalar_pos`, `unitary_scalar_lower` and `unitary_weight_one` give positivity, a uniform eventual lower bound and mass one for the ratio of counts. No further specialization to ideal tuples is needed. Inputs are fixed nondegenerate intervals, support, NarrowGRS for degrees at least two, and positive full residue in those degrees for positivity and normalization.

A37 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1364 public theorems and checked 2110 references across 2810 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A38 · done · Prescribed divisibility and logarithmic cost

Read bootstrap `9e48d2aea80260515c3950e46e3bf656edee8d24` under RUN with arithmetic parent `931f1c92d8ceccb36c034a62bc7c9db8d17811b6`.

Theorem `unitary_div_weights` proves convergence of the weight divided by the product of reciprocal primes to one on any filter. Lists, labels, ray classes and scales vary. Each finite set outside S prescribes one labeled ideal of norm p per prime. The hypotheses require divergence only after all divisions and a vanishing sum of reciprocals. The exact identity `unitary_prescription_population` leaves a squarefree residual tuple avoiding the prescribed primes. Theorem `unitary_residual_bound` bounds the normalized loss by the sum of reciprocals times the degree sum and box constant. The prime and norm conclusions of `unitary_marking_primes` feed `unitary_marking_linear` directly, including distinguished choices made above a common base prime.

Independently of the division hypotheses, `unitary_prime_weight` is uniform over all primes and classes for sufficiently large original scales. Theorem `unitary_log_weight` gives the bound by a constant times 1 + ν log B from the rational Chebyshev estimate proved via the primorial. Inputs remain those of A37. Artin reciprocity is only needed when obtaining the distinguished choices with trivial class from A33.

A38 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1379 public theorems and checked 2157 references across 2831 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A39 · done · Reciprocal sums and stability of margins

Read bootstrap `0528a1dfd72319bf53635e49169ce0bd08245a86` under RUN with arithmetic parent `1c5d2891bb498aded2c0bed4b156b45da814ea89`.

Theorem `unitary_disjoint_control` chooses fixed disjoint labeled slots for the completely split primes minus the finite exclusion set, using the explicit UnitaryChebotarev input. Take L = log B and r = 1 + γ. The bounds in `UnitarySlotControl` are simultaneous for every number of admissible rounds with sₖ ≤ (1−β) log L and exp sₖ ≤ L. The latter follows for L ≥ 1 and β ≥ 0. Theorem `unitary_least_slot` gives nonemptiness and log p ≥ L^β at the minimum. Both sums are bounded by C/s₀ with one constant for the fixed label family. Theorem `unitary_slot_margins` treats every coordinate and any fixed finite family of slope forms on log scales after up to two divisions per slot. Missing divisions use 1. Several labels may affect one coordinate.

## A40 · done · Deletion tail and dyadic endpoints

Read bootstrap `0528a1dfd72319bf53635e49169ce0bd08245a86` under RUN with arithmetic parent `1c5d2891bb498aded2c0bed4b156b45da814ea89`.

For actual marked primes `unitary_deletion_bound` gives the tail from k+h with constant twice the number of labels, including the empty range. Theorem `unitary_deletion_small` gives a uniform little-o estimate relative to dₖ₊₁ for 0.9 r^h > r. Theorem `unitary_endpoint_slot` extracts the upper endpoint 2Q of a complete dyadic block. With the actual ceiling T, `unitary_endpoint_round` bounds (1 + log(2Q)/T)/(d′/2) by 2(L^(−β) + exp(−3γs)). At the final endpoint β = 2γ, `unitary_endpoint_final` and `unitary_endpoint_vanish` bound log(2Q)/T by L^(−2γ+8γ²) and prove decay for 0 < γ < 1/4. No literature input or prime power or contact estimates enter these bounds.

A39 and A40 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1391 public theorems and checked 2174 references across 2853 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A41 · done · Relative mass of strips

Read bootstrap `ef5e5f7a230787ff1d50e8db75a58e73530021a9` under RUN with arithmetic parent `5758230e2c392f204465fc1804b9b8047070e595`.

Theorem `unitary_strip` bounds the two moving endpoint strips by fixed prefix estimates at uY and uX−1 for each endpoint u. It allows every interval convention and all ray classes. The product argument in `unitary_strip_relative` counts the other coordinates unrestrictedly and divides by the original squarefree count. For each ε > 0 the bound Cδ + ε holds once the minimum scale is large, simultaneously for 0 ≤ δ ≤ 1, X ≤ Y ≤ (1+δ)X and all classes. C is independent of ε. Inputs are A37's fixed interval, support, higher-degree GRS and residue positivity hypotheses. The coordinator handles test averages and mesh products.

## A42 · done · Full divided normalization

Read bootstrap `ef5e5f7a230787ff1d50e8db75a58e73530021a9` under RUN with arithmetic parent `5758230e2c392f204465fc1804b9b8047070e595`.

Theorem `unitary_ratio` compares full squarefree counts with unrelated changing classes on any filter. Divide their ratio by the product of reciprocal component norms. The limit is one as the minimum final scale diverges. No residual collision exclusion or small reciprocal sum is needed. Component ideals may group arbitrarily many insertions by multiplicativity of the absolute norm. Theorem `unitary_ratio_prior` starts from the translated classes and scales of any earlier tuple. Theorem `unitary_ratio_bound` gives eventual positivity of both counts and a factor two bound. Same inputs as A37.

## A43 · done · Enlarged residual boxes

Read bootstrap `ef5e5f7a230787ff1d50e8db75a58e73530021a9` under RUN with arithmetic parent `5758230e2c392f204465fc1804b9b8047070e595`.

Theorem `unitary_enlarged_prescription` embeds the exact divided box into unrestricted coordinate windows at twice the scales divided by the used lower endpoints. Labels can repeat. Theorem `unitary_enlarged_bound` divides by any additional tuple and bounds the result by C times the original volume divided by the endpoint product and the additional tuple norm. Theorems `unitary_enlarged_card` and `unitary_enlarged_unused` cover the empty case and unused lists of labeled primes. The constant is the product of twice each unrestricted linear constant, independent even of the number of used slots, classes and interval choices. All positive residual scales are allowed. Uses only higher-degree NarrowGRS for counting and the support and prime conditions for prescribed slots. List sums and local weights remain with the coordinator.

A41, A42, A43 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1404 public theorems and checked 2206 references across 2888 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A44 · done · Exact geometric rounds and vanishing total error

Read bootstrap `6425e787d84ce7b09b725c225caa5ea74d101a6d` under RUN with arithmetic parent `13018710c2a54c80b80f93e349a9ebc275031671`.

Given 0 < β < 1 and a diverging preliminary scale u = o(log L), `unitary_grid` chooses the first m with (1−β)log L ≤ u(L)r^m, r = 1+β/2. The resulting initial scale diverges in (u/r,u], the final scale is exact, and eventually m ≤ log(log L)/log r. Theorem `unitary_round_error` sends the sum of both power errors and the geometric round errors to zero. Theorems `unitary_grid_admissible` and `unitary_grid_slots` apply A39 and A40 on this grid with unchanged slot endpoints, using the fixed slot control provided by A39 under its explicit Chebotarev hypothesis. Selection of u from the preliminary depth estimate is left to bootstrap.

## A45 · done · Full dyadic scales and later block costs

Read bootstrap `6425e787d84ce7b09b725c225caa5ea74d101a6d` under RUN with arithmetic parent `13018710c2a54c80b80f93e349a9ebc275031671`.

Theorems `unitary_scale_of_slot`, `unitary_scale_bounds` and `unitary_scale_gap` retain both dyadic endpoints under shrinking. Index zero denotes the last slot and N+1−b denotes manuscript block b. Theorem `unitary_scale_cost` bounds the absolute ratio (log Q + TΔ_b)/log R by arbitrary ε uniformly for large s, with the ceiling T and nonnegative costs bounded by fixed multiples of the log upper endpoints in later blocks. Theorems `unitary_scale_power`, `unitary_scale_depth` and `unitary_scale_decay` give exp(L^γ) ≤ Q, log L ≤ 2d = o(log Q) and Q^(−δ) = o(L^(−1/2)) for each fixed δ > 0. No additional literature input. The counting, entropy and frame arguments remain separate.

## A46 · done · Prime weights for the last contact

Read bootstrap `6425e787d84ce7b09b725c225caa5ea74d101a6d` under RUN with arithmetic parent `13018710c2a54c80b80f93e349a9ebc275031671`.

Apply `unitary_split_contact` in §§32 and 34 to the fixed finite family of relative shapes for a fixed mesh and `unitary_full_contact` for [Q,2Q). With the explicit UnitaryChebotarev input and finite exclusions, one positive constant gives both the Q/log Q count and its L^(−1/4) weakening for L = log B ≥ 1. Before restriction, `unitary_contact_weights` normalizes reciprocals to mass one with pointwise bound 2/card. Theorem `unitary_contact_restrict` keeps the original denominator and proves domination for nonnegative tests. An arbitrary restriction need not preserve the count or mass one. The local contact laws and factorization in (LC) remain separate.

A44, A45, A46 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1420 public theorems and checked 2231 references across 2919 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A47 · done · Fixed labeled slots on the exact grid

Read bootstrap `ffbd9f93321939f5d51aea07f3ec8ec95ef083bc` under RUN with arithmetic parent `330944d0fb733ee745d9c675924678633f894a8a`.

Theorem `unitary_marked_rounds` selects one family before the preliminary scale and deletion offset are chosen. Use the finite disjoint union over factors of one last contact and the positions of each ordinary block. Assign block 0 to the last contact and N+1−b to block b. Use the position in its block, padded into a common fixed finite range. Equal positions across factors remain distinct labels. Reversing u to a = 1−u preserves the prescribed increasing prime order. The initial position intervals are shrunk once by `unitary_disjoint_control`.

The record `UnitaryFixed` stores disjointness separately from `UnitarySlotControl`. Theorem `unitary_fixed_grid` applies `unitary_grid_slots` to those very endpoints and the same finite exclusion set. With r = 1+β/2 the grid hits (1−β) log L exactly at m. For k < m the least prime belongs to its slot and has log at least L^β. The reciprocal sums and deletion bound hold simultaneously, with disjointness for distinct label and round pairs. Inputs are A39's UnitaryChebotarev, a diverging preliminary scale o(log L), and 0.9 r^h > r for the deletion estimate.

A47 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1424 public theorems and checked 2244 references across 2946 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A48 · done · Selected endpoints and the costs of later lists

Read bootstrap `c8bc94b4365aba11217b9bb23e0edf05777ec524` under RUN with arithmetic parent `2e9b7b0f434e9e17313bd121f361b7be72af0a83`.

For any marks in the A47 slots, `unitary_list_scales` extracts all dyadic endpoints simultaneously. Theorem `unitary_list_full` supplies the full scale witnesses, including every auxiliary list in those dyadic ranges. The two gap estimates retain the endpoints of the shrunken positions and the prescribed block spacing. For the fixed modulus exponent m, `unitaryListU` sums m log(2R) over the positions in the block. This bounds the actual log modulus of every copy by `unitary_list_modulus` and is at most (1 + m times the number of labels) times the largest log upper endpoint by `unitary_list_upper`.

Assuming each ordinary block has a position, `unitary_list_cost` applies the rounded T estimate uniformly over every round and each position, in particular the first. The auxiliary frame scale exp(C d_max) for fixed C ≥ 1 lies below every positive power of each selected endpoint by `unitary_frame_scale`. It is a frame bound, distinct from the dyadic prime intervals. Theorem `unitary_list_discard` covers both the last prime power and the inverse square root at each stage, uniformly through the final round. No new literature input.

## A49 · done · Fixed mesh on the selected slots

Read bootstrap `c8bc94b4365aba11217b9bb23e0edf05777ec524` under RUN with arithmetic parent `2e9b7b0f434e9e17313bd121f361b7be72af0a83`.

Theorem `unitary_mesh_contact` uses the same A47 endpoints and excluded set. For the finite positive-length cells [aⱼ,bⱼ) of the fixed partition of [1,2], take the eligible split primes in [aⱼQ,bⱼQ) before restricting. Theorem `unitary_final_mesh` applies this directly at s_f to the scales extracted in A48. One constant and one threshold work for every cell of the fixed mesh and every slot. The weight cap is (2/c) log Q/Q. Arbitrary restrictions retain the full cell normalization and the bound for nonnegative tests. The constant may depend on the fixed mesh. Uses UnitaryChebotarev. Bootstrap still supplies the local coset law, its factorization with the prime weights before restriction, and the test-average comparison.

A48 and A49 passed independent mathematical review, serial direct Lean checks and independent reruns on each new module, individual builds, the direct root check, `python3 check.py --plan`, full `python3 check.py` including Lake build and Audit.lean, and Git whitespace checks. The audit matched 1441 public theorems and checked 2272 references across 2973 distinct declarations. Only Quot.sound, propext and Classical.choice appeared.

## A50 · done · finite marked measure

Read remote bootstrap `8c089e240a3f641cb357533cdd7b77edc9ac6a9d` under RUN and remote arithmetic `e92dd196bfce6aab732d3175e8484e28da18bf1c`. The arithmetic checkout was clean. `UnitaryMarkChoices` supplies `UnitaryMarkWindows`, `unitary_mark_fixed`, `unitaryMarkN`, `unitaryMarkM`, `unitary_mark_scale` and the explicit labeled degree-one place selection. `UnitaryMarkMeasure` supplies `unitaryMarkedMeasure`, `unitary_marked_forget`, `unitary_marked_empty`, `unitary_mark_reinsert` and `unitary_marked_reinsert`. Its fixed-choice bijection retains inverse narrow classes, exact divided scales, squarefree residual tuples and avoidance of each selected rational prime across all labels; the test is zero on collisions. It handles empty lists and repeated field labels. The denominator is the original squarefree tuple count, and no count asymptotic or moment claim enters the finite identity.

The coordinating chat cannot change its own model setting to GPT-6 Sol Medium. New formalizers, mathematical auditor and Lean verifier use GPT-6 Sol Medium as requested by the queue protocol.

The remote bootstrap queue advanced to `68c7d5c62a547a41d2f62d99ea2eaee449b3f595` during verification, adding A60–A78. A50–A59 retain their statements. A60 now explicitly calls for the common-base-place and narrow-class-one chooser; the A50 finite identity is conditional on its labeled place data and does not claim that concrete manuscript application.

Before publication, remote bootstrap advanced again to `b6ff97201ab12853c38615d097b0857a9bf26f44`; the A50–A52 queue entries and worker protocol were rechecked and are unchanged. Remote arithmetic remained `e92dd196bfce6aab732d3175e8484e28da18bf1c`.

Independent source review compared both new modules with v1 §19, Lemma 19.2 and found no circular premise or scope defect. The independent Lean verifier reran direct checks of both modules and `UnitaryMarkMoments`, the full `lake build`, `python3 check.py --plan`, full `python3 check.py` including `Audit.lean`, and Git whitespace checks. The audit matched 1474 public theorems, 2321 direct references and 3067 distinct declarations. All 21 new A50 theorem axiom checks used only Quot.sound, propext and Classical.choice. The concrete common-base, narrow-class-one chooser is A60. Later moment, ratio, geometric local-law and manuscript application claims remain separate.

## A51 · done · growing-mark moments

`UnitaryMarkMoments` has finite first and second moment expansions, an exact first reciprocal model, a second reciprocal bound with repeated-prime diagonals, and an A38 varying-pair specialization under explicit divided-scale and reciprocal-sum hypotheses. These statements are not used to prove A50's finite identities.

The finite A51 module passed its direct Lean check and the full project build and audit in the A50 checkpoint. All 12 theorem axiom checks used only Quot.sound, propext and Classical.choice.

`UnitaryMarkMomentLimits` is checked. `unitary_mark_moments_uniform` combines the A38 prescription estimate with the exact finite expansions, counts diagonal primes once and proves first, second and L1 bounds uniformly in classes. `unitary_mark_grid_limits` uses the A47 fixed slots and A48 scale-margin machinery to supply nonempty windows, the two reciprocal controls and exact single/pair divided margins. `unitary_mark_moments_limit` derives total variation for growing lists; `unitary_mark_fixed_moments` discharges A52's prior-box L1 input under explicit postdivision scale and reciprocal hypotheses. The concrete common-base and narrow-class-one place choice remains A60, and deletion weights remain A57.

Independent mathematical review checked the diagonal, uniformity, grid margins and total variation against v1 §§19 and 33 and found no circular premise. The independent Lean verifier reran both new direct checks, the full `lake build`, `python3 check.py --plan`, full `python3 check.py` including Audit.lean and Git whitespace checks. The plan matched 1587 entries and 1497 theorem names. All 23 new A51/A52 theorem axiom reports used only Quot.sound, propext and Classical.choice.

Before this checkpoint, remote bootstrap advanced to `e16dc1f0138cd5a39dfe9fa0e2ca2b5e680d5eca`; A51–A54 and the worker protocol were rechecked and are unchanged. Remote arithmetic remained `6c02aa02d8aaf51a7b489b14f44a5721507de178`.

## A52 · done · fixed-window marking after prior division

Read remote bootstrap `b6ff97201ab12853c38615d097b0857a9bf26f44` under RUN and arithmetic parent `6c02aa02d8aaf51a7b489b14f44a5721507de178`. `UnitaryMarkFixed` proves the exact finite law after an arbitrary prior divisor, the class and scale composition, probability weights, a uniform count-ratio threshold for bounded tests depending on marked primes, and an unmarked inequality with the L1 density error explicit. `unitary_mark_fixed_limit` records the density-error interface; A51's `unitary_mark_fixed_moments` supplies it for fixed windows with diverging mass, least prime and postdivision scales. The marked estimate permits bounded prime-dependent tests; the unmarked average uses tuple tests, including dependence on any earlier fixed marks as parameters. The collision-zero and endpoint conventions remain exact. The module passed direct Lean and Lake checks, independent source review, and the full independent verification recorded above. A60 still supplies the concrete manuscript chooser.

## A54 · done · first positive domination bound

`UnitaryMarkDomination` proves the first inequality of v1 Lemma 19.2(2). `unitary_hit_forget` sums unused marks exactly on the half-hit event. `unitary_hit_marked_bound` drops the event only for nonnegative tests, and `unitary_hit_domination` reinserts the actual used prime ideals, drops residual collisions only for an upper bound, and compares exact divided counts with a constant fixed before the used and unused index types. The constant depends on a fixed bound for the number of used windows, not on the unused count. `unitary_used_empty` checks the empty used list. The geometric local probability law and dyadic enlarged measure remain A55.

## A53 · done · fixed mesh replacement

Read remote bootstrap `e16dc1f0138cd5a39dfe9fa0e2ca2b5e680d5eca` under RUN and arithmetic parent `4e637e79db4a5d21bc3c02985e8d66faabaf7c2d`. `UnitaryMarkMesh` uses a fixed half-open partition of [1,2), assigns each actual mark to a cell in its selected A47 slot, and retains exact prime ideals, classes and collision-zero reinsertion. `unitary_mark_mesh_strip`, `unitary_mark_mesh_law` and `unitary_mark_mesh_limit` bound the scale replacement error by a fixed-mark mesh term plus a vanishing strip error, uniformly in classes and bounded prime-dependent tests under the stated scale hypotheses. The exact prime remains in the test; only background scale parameters use cell left endpoints. The concrete §34 final-round application remains A59, and geometric contact laws are separate.

Independent mathematical review compared A53 and A54 to v1 §§19 and 34 and found no circular premise or scope defect. The independent Lean verifier reran direct checks and individual Lake targets for both modules, the full `lake build`, `python3 check.py --plan`, full `python3 check.py` including Audit.lean, and Git whitespace checks, then reran A54 after the EOF cleanup. The audit matched 1515 public theorems, 2413 direct references and 3193 distinct declarations. All 18 new axiom reports used only Quot.sound, propext and Classical.choice.

## A55 · done · dyadic enlarged measure

Read remote bootstrap `e16dc1f0138cd5a39dfe9fa0e2ca2b5e680d5eca` under RUN and arithmetic parent `94a11de78f60d84ea714b6d2f2178fea8cc09ea8`. `UnitaryMarkEnlarged` constructs nonempty dyadic block vectors, exact reciprocal masses and conditional prime laws. `unitary_enlarged_measure_bound` controls total outer mass independently of all window counts, `unitary_hit_enlarged_domination` proves the second positive domination bound with residual collisions set to zero, and `unitary_hit_enlarged_local` inserts arbitrary supplied product probability laws. Direct Lean and module checks, the full `lake build`, `python3 check.py --plan`, full `python3 check.py` and independent source review passed. The audit checked 1537 theorem names, 2459 direct references and 3246 distinct declarations. All 22 new axiom reports used only Quot.sound, propext and Classical.choice. Geometric identification of local probability laws remains separate.

## A56 · done · growing unused marks

`UnitaryMarkUnused` proves the exact used/unused expansion with residual collisions retained, uniform unrestricted unused-density bounds and positive domination with fixed used count and arbitrarily many unused windows. The supplied local probability law remains explicit. Independent source review found no scope or circularity defect.

## A57 · done · simultaneous round marking

`UnitaryMarkRounds` reindexes one marked measure by arbitrary deleted subsets, proves exact reinsertion with the translated class and collision filter, and gives the A47 grid with full-test variation, strict prime threshold, at most two divisions per slot, half margins, exact terminal scale and uniformly bounded deleted weights. The witness uses supplied labeled windows; A60 provides concrete coherence. The returned grid does not claim A47's separate bar-s bracketing property. Independent source review found no circular premise.

## A58 · done · deletion bookkeeping

`UnitaryMarkDeletion` normalizes initial and intervening deleted lists with exact divided weights, residual collisions and unused densities. `unitary_mark_transition_uniform` gives the uniform arithmetic outer mass and domination inputs, and `unitary_mark_deletion_limits` combines the actual mark tail and summed numerical errors. The local coset and depth comparison remain separate bootstrap inputs. Independent source review found no circular premise.

## A59 · done · final fixed mesh

`UnitaryMarkFinalMesh` extracts the final slots from the A47 grid, preserves all factor copies, labels and exact divided classes, and partitions the full eligible set by half-open dyadic cells with product weights. `unitary_mark_final_mesh` gives the fixed-subset marked and unmarked estimates under the stated postdivision margin; for prior omitted primes this requires a half margin before the final division. `unitary_mark_final_compare` keeps the geometric last-contact law and test-average comparison as independent inputs. Independent source review found no scope or circularity defect.

## A60 · done · coherent concrete place chooser

`UnitaryMarkCoherent` selects one base place per eligible split rational prime and a labeled degree-one, narrow-class-one place in every field, then applies the same choices to A47 slots and A50 prescriptions. The common tower, Artin reciprocity and ray support are explicit inputs. Independent source review found no circularity or scope defect.

Independent Lean verification reran direct checks of all five modules, the full `lake build`, `python3 check.py --plan`, full `python3 check.py`, source and dependency scans, and Git whitespace checks. The final audit matched 1584 public theorem names, checked 2599 direct references and audited 3408 distinct declarations in 3417 module entries. All 47 new individual axiom reports and the global declaration scan used only Quot.sound, propext and Classical.choice. Four generated `lcProof` helpers were removed by making the dependent definitions noncomputable; two missing `ideal-norm` dependency edges were added before the final successful audit.

## A61 · done · actual omitted support

Read remote bootstrap `e16dc1f0138cd5a39dfe9fa0e2ca2b5e680d5eca` under RUN and arithmetic parent `b5d3aece05616c142d03e67207498203cd0b14f1`. `UnitaryActualSupport` handles the active field labels and finite omitted places of the base field in v1 §3. Positive-exponent auxiliary moduli include every prime above each omitted place. `unitary_actual_support` proves their exact support, `unitary_actual_primeToIdeal` proves the nonzero ideal criterion, and `unitaryActualEquiv` preserves the underlying ideal when comparing with the canonical modulus. The manuscript's chosen labels, fields and omitted places still require geometric identification. Independent source review found no circular premise. Direct Lean and module build passed after making the equivalence's support inclusions explicit.

## A63 · done · actual residue descent

`UnitaryActualResidue` connects the supplied first-contact phase and reciprocity quotient to the checked finite-order ray character, including the trivial branch, uniformizer sign and a finite label family. The geometric lifts, Frobenius, quotient identification, narrow class comparison and `NarrowMilne` remain explicit inputs. Independent source review found no circular premise. Direct Lean and module build passed.

## A64 · done · actual prime indexing

`UnitaryActualPrimeIndex` indexes each labeled prime over a finite place of the manuscript's base field `F`, including repeated field labels and higher residue degrees. `unitary_actual_prime_data` records exact contraction, norm powers and Euler weight, and `unitary_actual_first_contact` isolates the equal-norm first-order term before geometric local mass input. In the manuscript application the full label set is `I`; the twisted term restricts to active `I′`, with inactive labels contributing zero. Independent source review found no circular premise. Direct Lean and module build passed.

Independent verification reran the full `lake build`, `python3 check.py --plan`, full `python3 check.py`, source and dependency scans, and Git whitespace checks. The final audit matched 1592 public theorem names, checked 2619 direct references and audited 3436 distinct declarations in 3445 module entries. All eight new individual theorem reports and the global declaration scan used only Quot.sound, propext and Classical.choice.

## A78 · done · marked-box arithmetic handoff

Read remote bootstrap `e16dc1f0138cd5a39dfe9fa0e2ca2b5e680d5eca` under RUN and arithmetic parent `cf74bfb365cd17b36677565f6b628836f83601fe`. `UnitaryMarkHandoff` uses the concrete A60 choice across one exact grid, proves class preservation and divided scales for every sliced mark list, carries the exact deletion law and bounded outer measure through initial and intervening rounds, and applies the final fixed mesh with the same cell parameter. The initial depth bound at the chosen `s L` and the geometric final contact and test comparison are independent inputs. A58's grid interface does not expose the separate A47 upper bracket `s L ≤ u L`; this theorem does not infer it. Independent source review identified and resolved the final comparison interface and found no circularity.

## A62 · done · actual finite-family narrow estimates

`UnitaryActualNarrow` specializes the checked narrow and ray estimates to one canonical conductor power for each active field label over the common omitted base places. It supplies one exceptional set and error bound for the finite family, including the trivial branch, deleted residue, character mean, interval variation and valid ideal row. The manuscript's chosen fields, omitted places and phase characters remain identification inputs; GRS and Milne stay independent. The bootstrap-only wrappers `ray_literature_limits` and `narrow_finite_valid_row` are not imported on this branch; their checked arithmetic ingredients are used directly. Independent source review found no circular premise.

Independent verification reran direct Lean and module checks, the full `lake build`, `python3 check.py --plan`, full `python3 check.py`, source and dependency scans, and Git whitespace checks. The final audit matched 1598 public theorem names, checked 2654 direct references and audited 3455 distinct declarations in 3464 module entries. All six new individual theorem reports and the global declaration scan used only Quot.sound, propext and Classical.choice.

## A65 · done · actual ideal Euler expansion

`UnitaryActualEuler` handles active coordinates with exact ideal exponents, residue degrees, strict contraction and finite-place convolution under supplied local atom and phase data. Inactive zero atoms and the geometric local identification remain separate; no volume limit is assumed. Independent source review found no circular premise. The first bounded Lean checks timed out in `unitary_actual_exponent_support` and `unitary_actual_euler_factors`; factoring the dependent equalities into smaller lemmas made the bounded and ordinary direct Lean checks pass. Four local notation macros generated `lcProof` helpers; notation-free noncomputable definitions removed them before the final audit.

## A66 · done · actual idèle family

`UnitaryActualIdele` takes A63's finite-order ray characters and proves continuity, unitarity, principal descent, positive-diagonal triviality, common omitted support and preservation of the original weights under further deletion. It applies the arithmetic branch's checked simultaneous literature interface with local compactness supplied explicitly. The bootstrap-only `literature_windows` wrapper fills that premise from `valuation_integer_compact`; independent source review found the two applications mathematically equivalent under this premise. Geometric residue extraction, reciprocity, Milne and the analytic literature input remain explicit.

## A67 · done · conditional torus quotient logarithm

`UnitaryActualTorusQuotient` constructs the characterwise norm-one kernel and continuous real logarithm from supplied geometric adelic and character-evaluation maps, proves product-formula descent and basis coordinates, and transfers a separately supplied LOYY compactness statement to the class-log kernel. The geometric torus, diagonal, cocharacter pairing and LOYY result remain independent inputs; no torus box limit is assumed. The bootstrap `TorusCompact`, `TorusSection`, `TorusSplit` and `TorusDegree` modules are not imported because they own geometric constructions outside this arithmetic branch. Independent source review found no circularity or formula defect.

## A73 · done · good-prime torus reference mass

`UnitaryActualTorusMass` derives exact normalized reference mass and a quadratic Frobenius trace remainder from separate geometric reduction-tube and finite-torus order premises, then groups the error by rational prime using the actual fiber bound. The order premise is pinned to [Bitan, arXiv:1105.3938v1, Definition 2.7 and Theorem 2.8, p. 7](https://arxiv.org/pdf/1105.3938v1#page=7), which attributes it to Voskresensky Theorem 14.3/3. The integral model, individual tube masses, Frobenius lattice and coverage of good places remain application inputs; geometric first contact is separate. Independent source review found no circularity or formula error.

Independent verification reran direct Lean and module checks, the full `lake build`, `python3 check.py --plan`, full `python3 check.py`, source and dependency scans, and Git whitespace checks. The final audit matched 1622 public theorem names, checked 2714 direct references and audited 3509 distinct declarations in 3518 module entries. All 24 new individual theorem reports and the global declaration scan used only Quot.sound, propext and Classical.choice. The missing `modulus-away` register edge and generated `lcProof` helpers were corrected before the final successful run.

## A69 · done · torus arithmetic lattice and covolume

Read remote bootstrap `e16dc1f0138cd5a39dfe9fa0e2ca2b5e680d5eca` under RUN and arithmetic parent `5548e895b72211e68f28d3ccabce5f2d9fbe7fcd`. `UnitaryActualTorusLattice` constructs invariant character and cocharacter lattices, restricts equivariant valuations, proves the integral boundary transpose, section and surjectivity, then states the covolume and Jacobian on A67 log coordinates under an explicit coordinate calculation and Picard–H¹ equivalence. The geometric boundary representatives and Picard exactness remain inputs. Bootstrap's torus coordinate files were not copied into the arithmetic branch. Independent source review found no circularity or sign error.

## A68 · done · torus measure normalization

`UnitaryActualTorusMeasure` tracks local multiplicative Haar, one discriminant factor, quotient counting charts and canonical section disintegration on A67's class logarithm. It identifies the finite norm-one mass with the LOYY/Ono factor `ρ_M i_T/s_T` under explicit canonical measure, finite Ono measure, Picard index and geometric chart inputs, including empty rank. Independent source review found the sign and normalization consistent after requiring finiteness of the same measure used throughout. The geometric torus and measure identification remain separate.

## A71 · done · torus boundary character lift

`UnitaryActualTorusDuality` normalizes the supplied boundary quotient, identifies pullback triviality with principal boundary characters, records a finite exponent and extends selected finite-order characters through the A67 class-log section. `unitary_boundary_lift` uses Loughran's lifting, injectivity and a separate functoriality square; it does not infer a Brauer-image statement. The geometric maps, section and duality premises remain explicit. Independent source review found no blocking gap; the converse for arbitrary evaluated norm-one characters is not claimed without torsion.

## A72 · done · torus finite groups and orthogonality

Read remote bootstrap `e16dc1f0138cd5a39dfe9fa0e2ca2b5e680d5eca` under RUN and arithmetic parent `3f24db78cf7ee5dd8fea84b212ad4a746de18802`. `UnitaryActualTorusFinite` computes the boundary kernel order from supplied exact cohomology, identifies the selected norm-one characters using A71, and obtains the conditional orders `s_T` and `β(X)/s_T` from explicit localization compatibility and Loughran duality. Its orthogonality locus is the simultaneous vanishing of the boundary-kernel evaluations on `[T]¹`; geometric restriction, purity and Brauer–Manin identification on `X(A)` remain separate bootstrap inputs. Independent source review found the cardinalities and normalization sound with no circular premise.

Independent verification reran direct Lean and module checks, the full `lake build`, `python3 check.py --plan`, full `python3 check.py`, source and dependency scans, and Git whitespace checks. The final audit matched 1653 public theorem names, checked 2736 direct references and audited 3614 distinct declarations in 3623 module entries. All 31 new individual theorem reports and the global declaration scan used only Quot.sound, propext and Classical.choice; three lattice proofs did not need Classical.choice.

## A70 · done · actual torus boundary norm

`UnitaryActualBoundaryNorm` proves the local negative-log pairing with finite orders, archimedean multiplicities and field-degree factors, then sums to the A67 class logarithm using A69's boundary transpose. It identifies the supplied positive archimedean cocharacter diagonal with the log section and proves selected boundary characters are trivial there, without declaring them globally trivial. The metric tensor isometry, geometric cocharacter and finite-support data remain explicit inputs. Independent source review found the signs and degrees sound.

Independent verification reran direct Lean and module checks, the full `lake build`, `python3 check.py --plan`, full `python3 check.py`, source and dependency scans, and Git whitespace checks. The final audit matched 1668 public theorem names, checked 2761 direct references and audited 3653 distinct declarations in 3662 module entries. All 15 new individual theorem reports and the global declaration scan used only Quot.sound, propext and Classical.choice.

## A74 · done · torus idèle characters and windows

Read remote bootstrap `60250623f1447339e27022612673fca0c45652cf` under RUN and arithmetic parent `cbea916369b88d987e2dd6f42b535d1c814e45ea`. `UnitaryActualTorusCharacters` pulls arbitrary norm-one quotient characters back to every labelled boundary field, applies A70 to the positive diagonal, preserves the exact equal-norm degree-one prime index and isolates the geometric contact ratio and local kernel inputs. `UnitaryActualTorusWindows` applies the simultaneous literature limit to finite families while preserving each supplied conductor modulus and local depth profile. The A72 selected family has unit ideal weights and deleted-residue limits; arbitrary characters outside it have a nontrivial coordinate and the cancellation branch. The full ideal series retains higher-degree primes, while first contact selects degree one. The geometric torus maps, local contact comparison, reference measure/error and analytic literature inputs remain explicit. Independent mathematical and source review found no circular premise.

Independent verification reran direct Lean checks, both module targets, the full `lake build`, `python3 check.py --plan`, full `python3 check.py`, source/dependency scans, elaborated-type review and Git whitespace checks. The audit matched 1681 public theorem names, checked 2801 direct references and audited 3686 distinct declarations in 3695 module entries. All 13 new individual axiom reports and the global declaration scan used only Quot.sound, propext and Classical.choice.

## A75 · done · torus twisted product boxes

Read remote bootstrap `b5ca04e3d70a87307f81cd21902f07ce4be0c6b8` under RUN and arithmetic parent `fa1ee38bb1d474c95db2b966b5791786e5cea3e7`. `UnitaryActualTorusRows` starts from an independent uniform measurable-set estimate for the actual local law, converts it to a first-contact local estimate, supplies the ordinary and twisted ideal rows, and separates the selected deleted-residue branch from the nonselected zero branch. The reference subset has mass one; the full zero fiber is controlled by the local error. `UnitaryActualTorusProduct` proves the product-test limit, exact `ρ_M dω_H` scalar, uniform translated-box bound and extension from coordinate products. The geometric local law, measure transport, selected character extension and Peyre factor identities remain explicit inputs. Independent mathematical and source review found no circular premise; the rational torus sum remains A77.

Independent verification reran direct Lean and module checks, the full `lake build`, `python3 check.py --plan`, full `python3 check.py`, source, dependency, elaborated-type, axiom and Git whitespace reviews. The first full audit found a missing `modulus-away` register edge in the local estimate; after correction the full rerun passed. The final audit matched 1688 public theorem names in 1789 entries, checked 2840 direct references and audited 3718 distinct declarations in 3727 module entries, with 103 inventory entries. All seven new individual axiom reports and the global declaration scan used only Quot.sound, propext and Classical.choice.

## A76 · done · torus quotient Fourier test

Read remote bootstrap `3d35cbf720c9e8357c397b879adb71ed3bbb3617` under RUN and arithmetic parent `2fb9aac292f767772f3824228c81a32ccca72326`. `UnitaryActualTorusFourier` proves Haar orthogonality, the conjugate coefficient on the A68 norm-one chart, left invariance of that factor and `i_Tρ_M = s_T mass([T]^1)` from the A68 Ono mass identity. A separate finite sum theorem retains the geometric Brauer evaluation and locus comparison as premises. `UnitaryActualTorusQuotientTest` proves the compactly supported smoothed limit from A75 product tests, a fixed logarithmic slab and character density. Its normalized wrapper applies the A68 measure theorem with the A69 Jacobian index. Character separation on the compact kernel, the geometric chart and the Brauer image remain explicit inputs. Independent mathematical source review found no circular premise.

Independent verification reran direct Lean checks, both module targets, the full `lake build`, `python3 check.py --plan`, full `python3 check.py`, source, dependency, elaborated-type, axiom and Git whitespace reviews. The audit matched 1696 public theorem names in 1797 entries, checked 2852 direct references and audited 3750 distinct declarations in 3759 module entries, with 103 inventory entries. All eight new individual axiom reports and the global declaration scan used only Quot.sound, propext and Classical.choice.

## A77 · done · partial torus sum unfolding

Read remote bootstrap `4e5da2b055cd271662abd5b4be1e45ff8866ef47` under RUN and arithmetic parent `516c475f11584d01ffb2d52d621dbd21563441cf`. `UnitaryActualTorusBump` proves a normalized periodized identity bump with coefficient one on the finite A72 selected group and exact rational unfolding under an independent counting chart. `UnitaryActualTorusUnfold` derives determinant modulus convergence, positive fixed-box domination, fiber integrability, absolute rational-point summability, uniform height/test perturbation and the partial-sum limit from A76's smoothed quotient conclusion. The geometric semidirect-product orbit, determinant/Haar identification, local metric ratios, Brauer image and actual height comparison remain explicit inputs. Independent mathematical source review found no circular premise.

Independent verification reran direct Lean checks, both module targets, the full `lake build`, `python3 check.py --plan`, full `python3 check.py`, source, dependency, elaborated-type, axiom and Git whitespace reviews. The audit matched 1704 public theorem names in 1805 entries, checked 2869 direct references and audited 3814 distinct declarations in 3823 module entries, with 103 inventory entries. All eight new individual axiom reports and the global declaration scan used only Quot.sound, propext and Classical.choice.

## Provisional A79 · done · inactive actual Euler row

Read remote bootstrap `4e5da2b055cd271662abd5b4be1e45ff8866ef47` under RUN and arithmetic parent `62a6846995337da89ed1150113d44e167e342fae`. All published queue IDs A05–A78 are done. Per the worker protocol, this is a provisional disjoint arithmetic obligation for the bootstrap coordinator to assign a canonical ID. Source: §3, v1 lines 1470–1560. Prerequisites: A62, A65, A66. `UnitaryActualInactive` proves the active ideal Euler rows and inactive singleton zero atoms have exact full-space tuple support, weights, means, expansions, strict slots, finite Euler series and convolution under arbitrary full-space shifts, including empty and full active sets. Its degree-one phase theorem keeps the local lift and original ray character explicit. Geometric local atom/phase identification, measure transport and the translated volume limit remain separate inputs. Independent mathematical source review found no circular premise.

## Provisional A80 · done · marked initial depth bracket

Read the same remote queue under RUN after A77. Source: §§33–34, v1 lines 7730–7885. Prerequisites: A47, A58, A78. `UnitaryMarkInitial` preserves A47's lower and upper scale brackets through the *same* selected grid, round, deletion and A78 handoff witness; it proves `L exp(-u L)/2 ≤ L exp(-s L)/2` and transfers a supplied geometric depth bound to the actual initial marked scale. The original theorem signatures remain available as projections. The geometric depth estimate remains an explicit input. Independent mathematical source review checked the shared witness and inequality direction. Its canonical queue ID is for the bootstrap coordinator to assign.

Independent verification reran direct Lean checks, both module targets, the full `lake build`, `python3 check.py --plan`, full `python3 check.py`, source, dependency, elaborated-type, axiom and Git whitespace reviews. The audit matched 1717 public theorem names in 1818 entries, checked 2925 direct references and audited 3863 distinct declarations in 3872 module entries, with 103 inventory entries. All 13 new individual axiom reports and the global declaration scan used only Quot.sound, propext and Classical.choice.

## Provisional A81 · done · actual cusp weight application

Read remote bootstrap `4e5da2b055cd271662abd5b4be1e45ff8866ef47` under RUN and arithmetic parent `5f083c07e7663bc23a031aba8019be3bf56dcfe4`; the `cusp-unitary-weight` dependency first appeared at bootstrap `3d35cbf`. Source: §19, v1 Lemma 19.1 application and §27 lines 6445–6454. Prerequisites: A37, A38, A41, A42, A43. `UnitaryActualCuspWeights` specializes squarefree counts, prescribed divisibility, translated classes, residual collision and unconditional `O(1/p)` costs to finite labelled ideal boxes at the fixed §19 modulus, allowing repeated labels. It proves the per-tuple reciprocal ideal count bound after finite deletion. The caller chooses the final enlarged modulus containing character conductors; this remains distinct from A62's §3 conductor powers. Geometric admissibility, cusp depth, partial summation and contact-weighted insertion savings remain separate. Independent source and elaborated-type review found no circularity. Its canonical queue ID is for the bootstrap coordinator to assign.

Independent verification reran the direct Lean check, module target, full `lake build`, `python3 check.py --plan`, full `python3 check.py`, source, dependency, elaborated-type, axiom and Git whitespace reviews. After adding the explicit `prime-below`, `prime-span`, `norm-mult`, `ideal-membership` and `ideal-norm` dependency links, the full audit exited 0 with 1728 public theorem names in 1829 entries, 2953 direct references and 3877 distinct declarations in 3886 module entries, with 103 inventory entries. All eleven new individual axiom reports and the global declaration scan used only Quot.sound, propext and Classical.choice.

## Provisional A82 · done · actual translated volume row

Read remote bootstrap `e9f561ba7d29f6cefba718569bb5ea5ca123ed3e` under RUN and arithmetic parent `0c0bcfda1b4f1593db71c784bb90ac8fe50d5afd`. Source: §3, Lemma 3.3 Step 3, v1 lines 1466–1499 and 1559–1571. Prerequisites: A62, A64, A66 and provisional A79. `UnitaryActualVolume` applies active and inactive ideal rows to one restricted product, proves a character-independent all-label box bound and twisted translated test limit, gives zero coefficient for an inactive or nontrivial label, and in the full trivial case identifies the residue with the exact conductor-power correction and exceptional local factors. The empty family is included. Both geometric local laws, reference and exceptional measure data, global transport and analytic/reciprocity literature inputs remain explicit or separate application obligations. Independent mathematical source and elaborated-type review found no circularity. Its canonical queue ID is for the bootstrap coordinator to assign.

Independent verification reran direct Lean, the module target, full `lake build`, `python3 check.py --plan`, full `python3 check.py`, source, dependency, elaborated-type, axiom and Git whitespace reviews. The audit exited 0 with 1736 public theorem names in 1837 register entries, 2993 direct source references and 3887 distinct declarations in 3896 module entries, with 103 inventory entries. This corrects the direct-reference figure in the prior checkpoint, which conflated it with dependency-table edges. All eight new individual axiom reports and the global declaration scan used only Quot.sound, propext and Classical.choice.

## Provisional A83 · done · cusp reciprocal partial summation

Read remote bootstrap `e9f561ba7d29f6cefba718569bb5ea5ca123ed3e` under RUN and arithmetic parent `b21637a80b35d519ded895da1d74e75951703568`. Source: §27, v1 lines 6450–6454, with the deletion setup at lines 6433–6454. Prerequisites: A81, the narrow linear count and the Lemma 3.3 partial-summation bound. `UnitaryActualCuspPartial` sums the residual reciprocal ideal count under the upper scale margin, losing one logarithm per label, then absorbs a supplied `B^(-δ)` insertion saving into `O(B^(-δ/2))` normalized bad mass under both scale margins. Its witness sum allows several, possibly overlapping deletion events per ideal tuple; unique reconstruction controls the aggregate. The contact/lattice deletion selection, event coverage, two insertion branches and contact-weight comparison remain explicit geometric inputs. Independent mathematical source and elaborated-type review found no circularity. Its canonical queue ID is for the bootstrap coordinator to assign.

Independent verification reran direct Lean, the module target, full `lake build`, `python3 check.py --plan`, full `python3 check.py`, source, dependency, elaborated-type, axiom and Git whitespace reviews. The audit exited 0 with 1738 public theorem names in 1839 register entries, 3000 direct references and 3895 distinct declarations in 3904 module entries, with 103 inventory entries. Both new individual axiom reports and the global declaration scan used only Quot.sound, propext and Classical.choice.

## Provisional A84 · done · small-product cusp insertion

Read remote bootstrap `e90fd18a891fca51f27b9c6d89a97ee027cdb892` under RUN and arithmetic parent `f0a6eab05c189a87916f9513d7d3707e0845703e`. Source: §27, Proposition 27.1, v1 lines 6465–6480. Prerequisites: A81 and the finite labelled-place count. `UnitaryActualCuspSmall` proves the uniform small-product Euler estimate and eventual `B^(-δ/4)` saving from `B^δ ≤ P(t) < B^(2δ)`, a common `1 ≤ E ≤ B^D` and the explicit contact cost `C` at primes dividing E and `C/p` elsewhere. Repeated labels and empty eligible sets are included. The fixed-plane/height construction, exceptional integer from Lemma 23.2, contact probability comparison and discarded charts remain geometric application inputs. The large-product branch and combined A83 application remain separate. Independent mathematical source and elaborated-type review found no circularity. Its canonical queue ID is for the bootstrap coordinator to assign.

Independent verification reran direct Lean, the module target, full `lake build`, `python3 check.py --plan`, full `python3 check.py`, source, dependency, elaborated-type, axiom and Git whitespace reviews. The audit exited 0 with 1740 public theorem names in 1841 register entries, 3001 direct references and 3910 distinct declarations in 3919 module entries, with 103 inventory entries. Both new individual axiom reports and the global declaration scan used only Quot.sound, propext and Classical.choice.

## Provisional A85 · done · large-prime cusp insertion

Read remote bootstrap `d47af59c98dc83dceb22b028c8dbea36f1bebbce` under RUN and arithmetic parent `bdb122fdf42bc25310c8edb76869d996a2c7b741`. Source: §27, Proposition 27.1, v1 lines 6456–6463. Prerequisites: A83's insertion type and the finite labelled-place and marked endpoint bounds; independent of provisional A84. `UnitaryActualCuspLarge` sums the dyadic tail for singleton insertions with `B^δ ≤ p ≤ 2B^(1/ζ)` under a per-label chart mean and `D/p` complementary contact bound, obtaining a uniform `B^(-δ min(ε,1)/2)` saving. Repeated labels and residual exclusions are included. The common residual lattice, index/gap transfer, qmodel, chart probability domination and averaged estimate remain separate geometric inputs. The A83 application must split witnesses by branch and absorb both constants at a common smaller exponent. Independent mathematical source and elaborated-type review found no circularity. Its canonical queue ID is for the bootstrap coordinator to assign.

Independent verification reran direct Lean, the module target, full `lake build`, `python3 check.py --plan`, full `python3 check.py`, source, dependency, elaborated-type, axiom and Git whitespace reviews. The first full audit caught a compiler-generated `lcProof` axiom from the computable singleton constructor. After making that constructor noncomputable, focused checks and the full audit exited 0 with 1741 public theorem names in 1842 register entries, 3002 direct references and 3920 distinct declarations in 3929 module entries, with 103 inventory entries. The new theorem and the global declaration scan used only Quot.sound, propext and Classical.choice.

## Provisional A86 · done · combine cusp insertion branches

Read remote bootstrap `d47af59c98dc83dceb22b028c8dbea36f1bebbce` under RUN and arithmetic parent `55cd5f35744e12b6f8d22395a90564e2075eb054`. Source: §27, Proposition 27.1, v1 lines 6433–6480. Prerequisites: A83 and provisional A84/A85. `UnitaryActualCuspCombine` builds eligible insertion candidates from actual deletion witnesses, splits them at the `B^δ` prime threshold, derives the singleton upper bound from the original norm window, combines both branch savings at any smaller common exponent and applies A83's multi-witness bad-mass bound. Geometric deletion choice, event coverage and contact domination, fixed-plane and residual lattice laws, full interval chart averages and discarded mass remain explicit. The manuscript's small-branch exceptional integer depends on residual contact cosets, so its pointwise tuple-level contact bound is a stronger input; applying A84 fiberwise and averaging remains a separate application step. Independent mathematical source and elaborated-type review found no circularity. Its canonical queue ID is for the bootstrap coordinator to assign.

Independent verification reran direct Lean, the module target, full `lake build`, `python3 check.py --plan`, full `python3 check.py`, source, dependency, elaborated-type, axiom and Git whitespace reviews. The audit exited 0 with 1742 public theorem names in 1843 register entries, 3005 direct references and 3926 distinct declarations in 3935 module entries, with 103 inventory entries. The new theorem, its module helpers and the global declaration scan used only Quot.sound, propext and Classical.choice.

## Provisional A87 · done · actual Peyre product-test coefficient

Read remote bootstrap `3fefff353bc69da535ed75040c9cb54f610d23f7` under RUN and arithmetic parent `1ace9d828a6066352fb8bf2f5a0a53e4406beed9`. Source: §§2–3, v1 lines 1170–1209 and 1574–1588. Prerequisites: provisional A82 and the published volume transport, local Artin and Peyre test lemmas. `Manin.unitary_actual_volume_peyre` applies A82's exact-conductor active/inactive volume theorem to the same restricted product, transports the bound and both zero/nonzero alternatives, and identifies the all-active trivial coefficient with the Peyre integral for finite product tests through local Artin identities, the mass product and `peyre_test_integral`, without assuming the final scalar equality. Geometric presentation and purity, phase/height pullbacks, place equivalence, test-specific enlargement of S and measure comparison remain explicit. The Y/D test correspondence is supplied through common raw local integrals; full test density and Proposition 3.1 remain separate. Its canonical queue ID is for the bootstrap coordinator to assign.

Independent verification reran direct Lean, the module target, full `lake build`, `python3 check.py --plan`, full `python3 check.py`, elaborated-type, source, dependency, axiom and Git whitespace reviews. All exited 0. The audit checked 1743 theorem names in 1844 register entries, 3014 direct references and 3927 distinct declarations in 3936 module entries, with 103 inventory entries. The new theorem and global declaration scan used only Quot.sound, propext and Classical.choice; no generated `lcProof` axiom appeared. Independent mathematical source review found no circularity.

## Provisional A88 · done · actual place-error corollary

Read remote bootstrap `3fefff353bc69da535ed75040c9cb54f610d23f7` under RUN and arithmetic parent `58291ae5783eff1e45542e6c7ecd4601b4264289`. Source: Corollary 3.4, v1 lines 1591–1616. Prerequisites: provisional A82 and the published generic place-box, nonintegral-mass, error and deletion-tail lemmas. `Manin.unitary_actual_place_errors` applies the actual untwisted all-label restricted-product bound to one unscaled product and returns six conclusions: uniform good-place `O(q⁻¹)` nonintegral and `O(q⁻²)` bad-reduction estimates, per-exceptional-place constants, absolute summability of reference deviations, the uniform deletion tail and arbitrary-event place-box estimates. Measured coordinate splittings, height additivity, first-contact local estimate, codimension-two local law and geometric model identification remain explicit inputs; applying to the paper's measure requires the global `ρ_{P_U}` scaling. It does not duplicate the generic bootstrap lemmas. Its canonical queue ID is for the bootstrap coordinator to assign.

Independent verification reran direct Lean, the module target, full `lake build`, `python3 check.py --plan`, full `python3 check.py`, elaborated-type, source, dependency, axiom and Git whitespace reviews. All exited 0. The audit checked 1744 theorem names in 1845 register entries, 3025 direct references and 3929 distinct declarations in 3938 module entries, with 103 inventory entries. The new theorem and global declaration scan used only Quot.sound, propext and Classical.choice; no generated `lcProof` axiom appeared. Independent mathematical source review found no circularity.

## Provisional A89 · done · reciprocal-weight mesh freeze

Read remote bootstrap `081119bd508687f6f54f2b04087209f857045956` under RUN and arithmetic parent `cb80d497b4ad9b731e185da1d3f3ce5c0a4f10a1`. Source: §35, proof of Proposition `prop:mix`, v1 lines 7925–7938. Prerequisites: A53's mesh cover and provisional A81's actual squarefree box. `Manin.unitary_actual_mix_cell` gives the literal norm ratio in `[1,(1+δ)^|ι|]`, frozen reciprocal identity even when C = 0, and logarithmic displacement at most δ. `Manin.unitary_actual_mix_mesh` sums the weight and test-freezing error over one squarefree ray-class parent box using a common mass input; `Manin.unitary_actual_mix_mesh_decay` sends its coefficient to zero. Repeated labels and the empty family are included. Support margins, cell-fibre identification, contact presentation, uniform mass over relevant boxes and frame cancellation remain application inputs. Its canonical queue ID is for the bootstrap coordinator to assign.

Independent verification reran direct Lean, the module target, full `lake build`, `python3 check.py --plan`, full `python3 check.py`, elaborated-type, source, dependency, axiom and Git whitespace reviews. The first full audit read the register before the `ideal-norm` edge was corrected and exited 1; the full rerun on final files exited 0. The audit checked 1747 theorem names in 1848 register entries, 3029 direct references and 3932 distinct declarations in 3941 module entries, with 103 inventory entries. All three new theorems and the global declaration scan used only Quot.sound, propext and Classical.choice; no generated `lcProof` axiom appeared. Independent mathematical source review found no circularity.

## Provisional A90 · done · fiberwise cusp insertion average

Read remote bootstrap `a4f6d00c17c217c73fd65a406d8decd18df68545` under RUN and arithmetic parent `c654235902d0e477ddf350bf5948fd13e2b66b46`. Source: §23, Theorem 23.1 and Lemma 23.2, v1 lines 6027–6060; §27, Proposition 27.1, lines 6439–6481, with normalized contact-coset weights at lines 5695–5699, 5828–5834 and chart/discard estimates at lines 5924–5954. Prerequisites: A83–A85 and the actual cusp witness construction in A86. `Manin.unitary_actual_cusp_fiber_average` averages the small and large insertion savings over one normalized finite residual contact-coset law for each residual ideal tuple, allowing the exceptional integer to depend on the coset, and feeds the averaged bound into A83's multi-witness bad-mass estimate. The product law, event comparison, fixed-plane construction, index/gap transfer and chart bounds remain explicit geometric application inputs. Its canonical queue ID is for the bootstrap coordinator to assign.

Independent verification reran direct Lean, the module target, full `lake build`, `python3 check.py --plan`, full `python3 check.py`, elaborated-type, source, dependency, axiom and Git whitespace reviews. All exited 0. The audit checked 1748 theorem names in 1849 register entries, 3032 direct references and 3937 distinct declarations in 3946 module entries, with 103 inventory entries. The new theorem, three private helpers and global declaration scan used only Quot.sound, propext and Classical.choice; no generated `lcProof` axiom appeared. Independent mathematical source review found no circularity.

## Provisional A91 · done · supported dyadic mixing parents

Read remote bootstrap `a4f6d00c17c217c73fd65a406d8decd18df68545` under RUN and arithmetic parent `3ce540d1e283df3e0fcdb8ba2b9f8750f93c3ed2`. Source: §35, v1 lines 7898–7907 and 7925–7947, with supporting §19 lines 5477–5487. Prerequisites: A81's actual squarefree boxes, A89's single-parent mesh estimate and the published linear box bound. `Manin.unitary_actual_mix_dyadic`, `unitary_actual_mix_parent_mem`, `unitary_actual_mix_disjoint` and `unitary_actual_mix_cover` cover compactly supported contributions by disjoint half-open dyadic parent boxes with a uniformly bounded offset set. `Manin.unitary_actual_mix_mass` bounds their total reciprocal mass independently of the target, classes and mesh size, with the offset count explicit. The fixed modulus covering bad primes, common contact factor, admissibility margins, cell-fibre identification, frame cancellation and cutoff removal remain application inputs. Its canonical queue ID is for the bootstrap coordinator to assign.

Independent verification reran direct Lean, the module target, full `lake build`, `python3 check.py --plan`, full `python3 check.py`, elaborated-type, source, dependency, axiom and Git whitespace reviews. All exited 0. The audit checked 1753 theorem names in 1854 register entries, 3040 direct references and 3948 distinct declarations in 3957 module entries, with 103 inventory entries. All five new theorems and global declaration scan used only Quot.sound, propext and Classical.choice; no generated `lcProof` axiom appeared. Independent mathematical source review found no circularity.

## Provisional A92 · done · frozen frame sum over actual mesh

Read remote bootstrap `14a8e7a7e2c4cd6e4f3b175773f8fecbe19ac1ce` under RUN and arithmetic parent `8df222adeeabf2625b373dead0a9cc9ff904b5ec`. Source: §35, proof of Proposition `prop:mix`, v1 lines 7925–7947, using the frame statement at lines 7825–7833. Prerequisites: A89's single-parent reciprocal/test freezing and A91's disjoint finite dyadic cover and reciprocal mass bound. `Manin.unitary_actual_mix_frames` groups the frozen terms by mesh cell across all actual squarefree ray-class parents and derives a fixed-mesh bound independent of the number of cells from a uniform centered frame-average input; it combines A89's freezing error with A91's total mass. The two-stage limit, contact factor and coset law, admissibility margins, cell-fibre/frame identification, translated mean, uniform frame convergence, archimedean finite-net control and cutoff removal remain application inputs. Its canonical queue ID is for the bootstrap coordinator to assign.

Independent verification reran direct Lean, the module target, full `lake build`, `python3 check.py --plan`, full `python3 check.py`, elaborated-type, source, dependency, axiom and Git whitespace reviews. All exited 0. The audit checked 1754 theorem names in 1855 register entries, 3044 direct references and 3952 distinct declarations in 3961 module entries, with 103 inventory entries. The new theorem, private helper, cell definition, generated equation and global declaration scan used only Quot.sound, propext and Classical.choice; no generated `lcProof` axiom appeared. Independent mathematical source review found no circularity.

## Provisional A93 · done · local contact-mass variation

Read remote bootstrap `804581779aecf9d1e3937139a010a02005d8e130` under RUN and arithmetic parent `109ba6b5baf98017d824dc70b7ce901c2294d47c`. Source: §20, v1 lines 5673–5689 and §35 lines 7915–7918. Prerequisites: the published branch exponent estimates. `Manin.unitary_contact_variation` encodes the unchanged integral block, discarded omitted block and each transverse contact type on common tags at one good rational prime and bounds the full sum of absolute mass changes by `(E + d(C+D))p^(-3/2)` from a uniform type count, `k_p = 1 + O(p^(-2))`, omitted `O(p^(-2))`, and contact `p^(-1)(1 + O(p^(-1/2)))` inputs. The common normalized conditional laws, nonnegative measure interpretation, type-count geometry, finite product expansion, complementary-box estimate and exhaustion remain separate application obligations. Its canonical queue ID is for the bootstrap coordinator to assign.

Independent verification reran direct Lean, the module target, full `lake build`, `python3 check.py --plan`, full `python3 check.py`, elaborated-type, source, dependency, axiom and Git whitespace reviews. All exited 0. The audit checked 1755 theorem names in 1856 register entries and 3971 distinct declarations in 3980 module entries, with 103 inventory entries. The two new direct references give 3046 in total from the prior 3044. The new theorem, generated declarations and global declaration scan used only Quot.sound, propext and Classical.choice; no generated `lcProof` axiom appeared. Independent mathematical source review found no circularity.

## Provisional A94 · done · finite contact replacement expansion

Read remote bootstrap `f60f4497a30e4a8fbb1958ad7e92c9ddba03d1f2` under RUN and arithmetic parent `cc01a4201f5d80b65fdf83fa12271c93c24b4e8f`. Source: §35, v1 lines 7910–7923, with local inputs from §20 lines 5673–5689. Prerequisites: A93's one-prime variation and prime-power summability. `Manin.unitary_contact_expansion` and `unitary_contact_term_bound` expand the difference between finitely many new and original local blocks over nonempty changed sets, keeping original masses on every complementary block. `Manin.unitary_contact_product_bound`, `unitary_contact_prime_tail` and `unitary_contact_replacement` derive the product error and a uniform `O(∑_{p>R}p^(-3/2))` tail under a common absolute complementary-box bound; `unitary_contact_power_summable` supplies the global majorant. Common conditional laws, measured finite-product splittings, simultaneous integral-block reinsertion, a uniform lower bound for their mass product and exhaustion to the full product remain explicit application inputs. Its canonical queue ID is for the bootstrap coordinator to assign.

Independent verification reran direct Lean, the module target, full `lake build`, `python3 check.py --plan`, full `python3 check.py`, elaborated-type, source, dependency, axiom and Git whitespace reviews. All exited 0. The audit checked 1761 theorem names in 1862 register entries, 3052 direct references and 3985 distinct declarations in 3994 module entries, with 103 inventory entries. All six new theorems, four definitions and four generated declarations used only Quot.sound, propext and Classical.choice; no generated `lcProof` axiom appeared. Independent mathematical source review found no circularity.

## Provisional A95 · in progress · simultaneous contact complementary boxes

Read remote bootstrap `f60f4497a30e4a8fbb1958ad7e92c9ddba03d1f2` under RUN after A94. Source: §35, v1 lines 7910–7923. Prerequisites: A82's actual full-product translated volume bound, A88's summable reference deviations and A94's `UnitaryContactBox` interface. Exact arithmetic target: derive one uniform absolute complementary-box bound for every finite changed set by inserting all joint integral blocks at height zero and bounding their mass product below through summable log deviations; average the remaining conditional tests over changed coordinates so omitted tags may carry varying height. Keep the measured finite-block splitting, joint integral mass formula, disjoint tag cells, conditional test identity and probability law as explicit geometric application inputs. Apply a common `ρ_{P_U}` scalar once through the same scaled product. `UnitaryContactBox` is an uncompiled, independently source-reviewed draft. Its canonical queue ID is for the bootstrap coordinator to assign.

## Queue replenishment proposals · for bootstrap coordinator

- §3, v1 lines 1470–1560; prerequisites A62, A65, A66. Insert the inactive `I \ I′` zero atoms into the actual full finite row using the checked `validRow_missing` construction, preserving the active ideal series and its exact Euler convolution. Require the geometric local atom and phase identification as separate inputs; do not infer a volume limit. This is disjoint from A70–A77.
- §§33–34, v1 lines 7730–7885; prerequisites A47, A58, A78. Preserve both A47 brackets through the *same* `unitary_fixed_grid` witness used by A58/A78; the current `unitary_mark_grid_limits` projection drops them, and a separate A47 witness need not have the same round count. Derive the initial threshold comparison `L exp(-u L)/2 ≤ L exp(-s L)/2` on that grid, with the geometric depth estimate as an input. This closes the arithmetic bracket omitted by the current A78 handoff and is disjoint from the torus assignments.
- §19, v1 Lemma 19.1 application and §27 lines 6445–6454; prerequisites A37, A38, A41, A42 and A43. Specialize the squarefree and prescribed-divisibility weights to the actual finite labelled admissible ideal boxes at their fixed modulus, including repeated labels, translated classes, residual collision and unconditional `O(1/p)` costs. Prove the per-tuple reciprocal count bound after a finite deletion. The application uses the final enlarged modulus containing conductors; partial summation and insertion savings remain separate. This addresses the `cusp-unitary-weight` application gap first listed at bootstrap `3d35cbf`.
- §3, v1 lines 1466–1499 and 1559–1571; prerequisites A62, A64, A66 and provisional A79. Apply the full inactive actual row to the same restricted product as the untwisted volume estimate. Prove the translated bound and limit, nontrivial mean vanishing, and exact conductor-power correction in the all-active trivial case. Keep geometric local laws, measure transport and literature inputs explicit. This follows the finite Euler identity without importing the volume limit into it.
- §27, v1 lines 6433–6454; prerequisites A81 and the checked Lemma 3.3 partial-summation and narrow linear bounds. Sum reciprocal residual ideal norms for scales between `B^ζ` and `B^(1/ζ)`, then combine an independent insertion saving with the resulting logarithmic loss. State the geometric contact and deletion witnesses separately, allowing their multiplicity per ideal tuple.
- §27, v1 Proposition 27.1 lines 6465–6480; prerequisites A81 and finite labelled-place count. Given the source's small-product threshold, a bounded exceptional integer and explicit contact cost, prove the uniform Euler insertion saving, including repeated labels and the exceptional primes dividing E. Keep geometric contact and fixed-plane construction, discarded charts and the large-product branch separate.
- §27, v1 Proposition 27.1 lines 6456–6463; prerequisites A83 insertion types and finite labelled-place count. Given per-label chart means and complementary `D/p` costs for singleton eligible insertions, sum the dyadic large-prime tail uniformly in the residual tuple. Keep the geometric lattice, gap, qmodel and probability inputs separate and combine branches only after the witness split is supplied.
- §27, v1 Proposition 27.1 lines 6433–6480; prerequisites A83 and provisional A84/A85. Split actual deletion witnesses by prime threshold, derive the singleton norm-window upper bound and combine both uniform insertion savings into A83's normalized bad-mass bound. Require geometric witness coverage, contact estimates and fiberwise small-branch averaging separately.
- §§2–3, v1 lines 1170–1209 and 1574–1588; prerequisites provisional A82 and volume transport, local Artin and Peyre test lemmas. Transport the actual active/inactive translated volume alternatives to finite Peyre product tests and derive the nonzero coefficient from independent local factor and residue identities. Leave purity, geometric measure/height identification and full test density separate.
- §3, v1 Corollary 3.4 lines 1591–1616; prerequisites provisional A82 and published place-box, nonintegral and deletion-tail lemmas. Apply the actual untwisted all-label volume bound to one unscaled product and derive uniform good-place `O(q⁻¹)` and codimension-two `O(q⁻²)` rates and the uniform tail. Require measured splittings, additive heights and local geometric laws as independent inputs.
- §35, v1 Proposition `prop:mix` lines 7925–7938; prerequisites A53 and provisional A81. Freeze reciprocal tuple weights and logarithmic test shifts on each actual squarefree ray-class mesh cell, prove a uniform summed error and its decay as the mesh shrinks. Keep contact/frame and multi-box support controls separate.
- §23, v1 lines 6027–6060 and §27, Proposition 27.1 lines 6439–6481; prerequisites A83–A86. Average insertion bounds over the normalized residual contact-coset law at each residual ideal tuple, with an exceptional integer allowed to vary by coset. Require the geometric law, event domination, plane and chart estimates separately.
- §35, v1 lines 7898–7907 and 7925–7947; prerequisites A81, A89 and the linear box bound. Cover supported tuples by a bounded set of disjoint dyadic parents and bound total reciprocal mass uniformly in target and mesh size. Leave admissibility margins, contact/frame identity and cutoff removal separate.
- §35, v1 lines 7925–7947 and frame estimate lines 7825–7833; prerequisites A89 and A91. Sum frozen centered frame terms over the actual mesh cells and dyadic parents with a bound independent of the number of cells, given a uniform cellwise centered frame estimate. Keep the geometric cell identification, admissibility margins and cutoff removal separate.
- §20, v1 lines 5673–5689 and §35 lines 7915–7918; prerequisites published branch exponent estimates. Derive the one-prime full mass variation `O(p^(-3/2))` on common integral, omitted and contact tags from explicit local estimates and a uniform type count. Keep conditional probability laws and product replacement separate.
- §35, v1 lines 7910–7923 and 7947; prerequisites A93, A82, A88 and prime-power summability. Expand finite sets of local contact replacements against one common complementary-box bound, derive a uniform `O(∑_{p>R}p^(-3/2))` tail and pass through an explicit exhaustion. Require measured product splittings, nonnegative conditional laws and the geometric complementary-box comparison as inputs.
