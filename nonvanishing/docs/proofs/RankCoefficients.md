## The coefficient limits (21.4)–(21.5), §21.1

`SimpleZeroBridge.lean` states the two remaining coefficient obligations of §21 as `FirstCoefficients δ` and `MixedCoefficients δ`. They are the Taylor coefficients at zero, through every fixed order, of the two mollifier generating functions F_g and F_{g,G} of the manuscript, normalized by c_Q T. `SimpleZeroExpansion.lean` begins their proof. Nothing here is a hypothesis: the identities are exact and the one limit proved is unconditional given the prime-sum premise `PrimeEstimates` already recorded in [External.md](../External.md).

**The exact splitting.** At a prime p ∤ Q the local factor of the shifted mollifier product is (2−b_p)/(p−1) with b_p = p^{−s/T}. `local_split` writes it as 1/(p−1) + (1−b_p)/(p−1); the second part has no constant term in the shift. `prod_split` expands the product over the chosen divisor by summing over a second divisor recording which primes take that second part, and `pick_prod` together with `gate` factorizes each term into the product over the shifted primes, which vanishes unless every shifted prime is chosen, and the product of 1/(p−1) over the remaining chosen primes. `flat_prod` identifies the latter with `Squarefree.weight`. The result is `single_regroup`: the first generating function is an exact double sum whose outer index carries the primes of positive order in the shift and whose inner index is the common squarefree integer weighted by 1/φ. This is the regrouping the manuscript performs before passing to the limit, and it holds for every shift, every profile and the empty set of primes.

**The zero coefficient.** `single_mass` evaluates the expansion at zero shift, where every local factor is 1/(p−1), so the mass of the first coefficient test is the common squarefree sum. `mass_eval` identifies that sum with the atomic evaluation of the profile against `commonAtoms`, the measure placing mass weight(d)·cut(d)/(c_Q T) at log d/T; the identification uses `argument` to cancel the two normalizations of the profile variable. `first_coefficient_zero` then concludes, from `common_regular` and `Atoms.Regular.fixed` in [RankQuadrature](../../QuadraticTwists/RankQuadratureApprox.lean), that the mass converges to the integral of the profile on [0,a]. This is the degree-zero case of (21.4), uniformly in the discriminants allowed by the hypotheses, with no restriction on the profile beyond smoothness.

**The first coefficient, exactly.** `shifted_deriv` differentiates one local factor in the shift, `gateProd_deriv` differentiates the product over the shifted primes by the finite product rule, and `shifted_zero` records that each such factor vanishes at zero shift. `gate_zero` and `gate_collapse` then collapse the outer sum: at the first derivative only the divisor consisting of a single shifted prime survives, because every other term carries a second vanishing factor. `single_gate_cond` identifies the surviving gate with the condition that the common squarefree index contain that prime. `first_numerator` and `single_first` assemble this into an exact formula for the first moment of the coefficient test: a sum over single primes p of l_p/(p−1) against the common squarefree sum restricted to indices divisible by p, with the prime removed from the weight. This is exactly the step the manuscript takes before the two measures converge, and it is an identity, not an estimate.

**Towards the limit at order one.** `SimpleZeroPrimeSum.lean` carries out the three steps the manuscript needs between `single_first` and the limit, leaving only the assembly.

`flipAt` inserts or deletes one prime from a squarefree index and is an involution, so `sum_flip` reindexes the inner sum of `single_first` by it; `prod_flip` gives the resulting factorizations `index_flip`, `weight_flip` and `drop_flip`, and `inner_flip` moves the distinguished prime out of the index. `profile_flip` then evaluates the profile at the shifted argument.

`cut_flip_profile` removes the cutoff discrepancy outright rather than estimating it: where `cut` before and after the insertion differ, the index satisfies index(d) ≤ X < p·index(d), so the profile argument exceeds a, and the test already vanishes there because `Rank.Test a g` makes g vanish above some c < a. `inner_shifted` combines these into an exact formula.

`inner_div` splits the normalized inner sum into the shifted evaluation against `commonAtoms` and a correction `corrAt` over the common indices that already contain the prime. `mass_with_prime` bounds that correction's mass by a 1/(p−1) share of the total — again by the insertion involution, using only that `cut` is monotone under insertion — and `corr_le` turns this into |corrAt| ≤ G·(1/(p−1))·totalMass for any sup bound G of the test.

`share_tendsto` supplies the decay. Splitting the prime measure at a fixed natural N, the primes below N contribute at most (N+1)·log N / T by `share_small` and `place_card_le`, which tends to zero because T → ∞, while those above contribute at most a 1/(N−1) fraction of the mass by `share_large` and `Atoms.Regular.mass`. Choosing N after ε gives Σ_p l_p/(p−1)² → 0, which is the manuscript's Σ l_p/(p(p−1)) ≪ 1/T in the form needed here.

**The limit at order one, complete.** `shift_integral` evaluates the shifted window: because the test vanishes above a point below a, ∫₀ᵃ g(s+y) dy = ∫_s^a g = J a g s for every s ≥ 0, with no boundary term. `inner_uniform` then applies `Atoms.Regular.uniform` to the two-variable family (s,y) ↦ g(s+y), whose y-derivative is the smooth deriv g, so the inner evaluation against `commonAtoms` approaches J a g uniformly for s in [0,a]. `nested_limit` feeds that into `Atoms.perturb` against the prime mass bound and then `Atoms.Regular.fixed` on the smooth J a g, giving the double window integral.

`test_bound` supplies the sup bound the correction needs: a test of `Rank.Test` type is bounded on [0,∞), being continuous on a compact initial segment and zero beyond it. `corr_le_half` is `corr_le` with that weaker hypothesis — the correction is only ever evaluated at nonnegative arguments, since the shift and log(index)/T are both nonnegative — and needs no positivity of the box constant, only `Bc_nonneg`. `corr_tendsto` then sums the per-prime bound against `share_tendsto` and the common mass bound.

`first_divided` restates `single_first` with the prime weight and the normalization separated, `first_split` combines it with `inner_shifted` and `inner_div` into

  singleMoment = −(primeAtoms.eval (s ↦ commonAtoms.eval (x ↦ g(s+x)))) + Σ_p w_p · corrAt_p,

and `source_one` computes `DiffTrace.sourceTest a g 1 = −∫₀ᵃ J a g`. Putting these together, `first_coefficient_one` proves

  singleMoment (boxAt (J k) P a) (extension a g) 1 → DiffTrace.sourceTest a g 1,

which is the order one input of Theorem 21.1.

**Orders two and above: the structure, and the first step.** The target value is zero, since `DiffTrace.sourceTest a g m` vanishes for m ≥ 2, but the vanishing is a cancellation. `moment_tuples` is the entry point and needs no derivatives at all: `singleMoment B w n` is by definition Σ_d firstWeight(d)·coordLog(ix d)^n, `coordLog_ix` splits coordLog(ix d) into Σ_p [p | d] l_p, and `sum_pow_tuples` expands the n-th power over n-tuples of places, giving

  singleMoment B w n = Σ_{t : Fin n → places} Σ_d firstWeight(d)·∏_i [t(i) | d] l_{t(i)}.

Grouping the tuples by the set partition of Fin n that they induce sorts the terms by the size k of the image. The n = 1 work shows what each group becomes: restricted to the divisors containing a given place, firstWeight carries a factor −1/(p−1), so a group with image of size k contributes with sign (−1)^k, and the prime measure l_p/(p−1) has limiting density dt on [0,a] while l_p^m/(p−1) has density t^(m−1) dt.

At n = 2 that gives exactly two groups. The diagonal tuples (p,p) contribute −Σ_p l_p²/(p−1)·F(l_p) → −∫₀ᵃ t·J a g(t) dt, and the off-diagonal tuples (p,q) with p ≠ q contribute +Σ l_p l_q/((p−1)(q−1))·F(l_p+l_q) → +∫₀ᵃ∫₀ᵃ J a g(t+u) dt du. Since J a g vanishes above a, the double integral is ∫₀ᵃ J²g, and integrating the first by parts against (J²g)' = −J a g gives −∫₀ᵃ J²g. The two cancel exactly [likely: the agent has checked the densities and the integration by parts, not formalized them].

**The local factorization, proved.** `mult` counts how often a place occurs in a tuple, and `tuple_local` shows the tuple factor of `moment_tuples` is local in the places: it equals ∏_p (if p | d then l_p^{c_p} else [c_p = 0]). `alpha_sq` shows the character factor is local too, alpha(ix d)² = ∏_p (if p | d then 1/p else 1), which comes from `single_product` at s = 0 together with `num_univ`. `tensorG` combines them into the single local product `tupleF`.

`applyTo_transpose` observes that summing `tensor A m d` over the first index is `Squarefree.applyTo` for the transposed blocks, since `tensor (transpose ∘ A) d m = tensor A m d` definitionally. `moment_separable` then applies `Squarefree.separable` and gives, for each fixed tuple,

  Σ_d firstWeight(d)·∏_i [t(i) | d] l_{t(i)} = (Σ_d profileOf(d)·∏_p localFactor(p, d_p)) / (c·T),

where `localFactor` is the two-term local sum over the `Squarefree.inv` block. `localFactor_out` and `localFactor_in` evaluate it: at a place outside the tuple's support it is the ordinary `Squarefree.mass`, and at a place inside it is −[p | d]·l_p^{c_p}/(p−1), which is the manuscript's −1/(p−1) already visible in `single_first`.

**The exact n-th coefficient.** `localFactor_prod` collects the local factors: the product over places splits into the factors on the tuple's support — each zero unless the place divides the index, and otherwise −l_p^{c_p}/(p−1) — times `Squarefree.weight` of the index restricted to the complement. `moment_exact` then combines `moment_tuples`, `moment_separable` and `localFactor_prod` into the exact n-th Taylor coefficient of (21.4), for every n and with no derivative anywhere in the chain.

**The analytic input, for every multiplicity.** An earlier note here said that the prime measures of weight l_p^{m+1}/(p−1) would need a new regular family, since `Atoms.Regular` asks the counting function to converge to the identity and theirs converges to t^{m+1}/(m+1). That is unnecessary: those measures are the measure of `primeAtoms` tested against x^m·f(x), so `prime_power_limit` obtains Σ_p l_p^{m+1}/(p−1)·f(l_p) → ∫₀ᵃ t^m f(t) dt from `Atoms.Regular.fixed` alone, for every m and every smooth f.

**The multi-prime insertion.** `flipSet` inserts or deletes a whole set of places at once and is again an involution, so `sum_flipSet` reindexes the divisors containing a set S by those avoiding it, exactly as `sum_flip` does for one place. `prod_flipSet` splits a local product across S and its complement, giving `index_flipSet` and `weight_flipSet`: insertion multiplies the index by ∏_{p ∈ S} p and the weight by ∏_{p ∈ S} 1/(p−1). `log_index_flipSet` turns the shifted argument Σ_{p ∈ S} l_p + log(index c)/T into log(index of the inserted divisor)/T, and `cut_flipSet_profile` removes the cutoff discrepancy outright, as at one place: where the cutoff changes under the insertion the argument exceeds a, and `Rank.Test` makes the test vanish there.

**The multi-prime inner identity.** `support` is the set of places a tuple touches and `mult` the multiplicity of each. `prod_gate` turns a product of gates into the gate of a product, and `gate_prod` applies it to the local factors of `moment_exact`: they vanish unless every place of the support divides the index, and there they contribute ∏_{p ∈ S} −l_p^{c_p}/(p−1). `drop_flipSet` shows that inserting the support leaves the complementary weight alone, so the divisor sum is reindexed by `sum_flipSet` onto the indices avoiding S, and `profile_flipSet` together with `cut_flipSet_profile` evaluates the profile at the shifted argument with the cutoff taken before the insertion. `inner_shiftedSet` is the assembled identity:

> the divisor sum of `moment_exact` equals ∏_{p ∈ S} −l_p^{c_p}/(p−1) times the common sum, over indices avoiding S, of weight(c)·cut(c)·g(Σ_{p ∈ S} l_p + log(index c)/T).

At |S| = 1 this is `inner_shifted`. As there, the cutoff discrepancy is removed exactly rather than estimated.

**The correction from a set of primes.** `inner_shiftedSet` leaves the common sum restricted to the indices avoiding S. `corrSet` is the difference from the unrestricted sum and `inner_div_set` records the identity; `corr_set_le` bounds it by G·(Σ_{p ∈ S} 1/(p−1))·(total mass). The bound goes through `mass_meets_set`, a union bound over S: the summands of the correction have no sign, so the mass of the indices meeting S cannot be compared term by term with the sum of the single-prime masses, but it is at most that sum because every index meeting S is counted at least once.

Note what this does *not* say. For a fixed S the factor Σ_{p ∈ S} 1/(p−1) is a constant, not a small quantity: the smallness comes only after summing over tuples, where the extra 1/(p−1) turns a prime sum of l_p^n/(p−1) — which has a positive limit — into one of l_p^n/(p−1)², which vanishes. `share_pow_tendsto` is that statement, for every n ≥ 1: the case n = 1 is `share_tendsto`, and the rest follows from `coordLog_le`, every place of the box sitting below the cutoff so that l_p ≤ a.

**The coefficient in limit-ready form.** `moment_shifted` puts the three identities together. For every n,

> A_n = Σ over tuples t of (prime factor of the support of t) · ( common evaluation at the argument shifted by Σ_{p ∈ S(t)} l_p − correction from the indices meeting S(t) ),

exactly, with no derivative and no estimate anywhere in the derivation. `primeFactor_eq` rewrites the prime factor as a sign (−1)^{|S|}, the product of the coordinates along the tuple, and one 1/(p−1) for each *distinct* place; `prod_mult_pow` is the identity ∏_{p ∈ S} l_p^{c_p} = ∏_i l_{t(i)} behind it, and `mult_sum` records that the multiplicities partition the index set. The asymmetry between the two products is the whole difficulty of the orders above one: a repeated place carries l_p^{c_p} but only one 1/(p−1), so its prime sum has a positive limit and the repeated tuples are not suppressed. They cancel against the distinct ones instead.

**Grouping by support.** `moment_grouped` regroups the tuple sum of `moment_shifted` over the fibres of `t ↦ support t`, which is the grouping the limit needs and is lighter than a grouping by partitions of Fin n: for each subset S of the places,

> contribution of S = (−1)^{|S|} · ∏_{p ∈ S} 1/(p−1) · surjSum(S, n) · ( common evaluation at the argument shifted by Σ_{p ∈ S} l_p − correction ),

where `surjSum B S n` is the sum of ∏_i l_{t(i)} over the tuples whose support is exactly S, that is over the surjections of Fin n onto S. `support_card_le` bounds |S| by n, so only the subsets of size at most n contribute.

**The combinatorial weight.** `subset_pow` is the forward identity behind the inclusion-exclusion for `surjSum`: every tuple into S has its support somewhere in the powerset of S, so (Σ_{p ∈ S} l_p)^n = Σ_{R ⊆ S} surjSum(R, n). `mem_support_self` and `support_subset_of_mem` are its two set-theoretic inputs.

**Uniformity over a parameter.** `regular_uniform_on` is `Atoms.Regular.uniform` with the parameter in an arbitrary compact set of an arbitrary topological space instead of `Icc 0 a`; the proof is the same, since it only ever needed compactness of the parameter set to bound the family and its derivative. The iterated prime limits need exactly this, because the parameter there is the accumulated shift Σ_{r < s} t_r, which leaves [0,a]. `prime_power_uniform` is `prime_power_limit` in that uniform form: the prime measures of weight l_p^{m+1}/(p−1) test a smooth family against ∫₀ᵃ t^m f(x,t) dt with an error uniform over the parameter set.

**The shift integral is smooth.** This was the isolated obstacle, and it is now proved without differentiating under the integral sign. `antideriv F y = ∫₀^y F` is smooth when F is, by the fundamental theorem of calculus together with `contDiff_infty_iff_deriv`. For the operator `shiftPow a m F x = ∫₀ᵃ t^m F(x+t) dt`, `shiftPow_zero` evaluates the case m = 0 as antideriv F(x+a) − antideriv F(x) after the substitution u = x+t, and `shiftPow_succ` is one integration by parts:

> shiftPow a (m+1) F x = a^{m+1}·antideriv F(x+a) − (m+1)·shiftPow a m (antideriv F) x.

The weight drops and the function is replaced by an antiderivative, so `shiftPow_smooth` follows by induction on m: at each step the only new object is an antiderivative of a smooth function.

**The s-fold prime limit.** `nestedPrime C cs F` is the nested prime sum indexed by a list cs of multiplicities, each level carrying weight l_p^{c+1}/(p−1) and shifting its argument by l_p; `nestedInt a cs F` is the corresponding iterated shift integral, smooth by `nestedInt_smooth`. `nested_prime_limit` proves

> for every list of multiplicities and every smooth F, nestedPrime → nestedInt uniformly on every bounded range of the accumulated shift,

by induction on the list. The step replaces the inner sum by its limit, at a cost of the total prime weight times the inner uniform error — the weight is bounded by `prime_weight_bound`, which uses `coordLog_le` — and then turns the outer sum into one more shift integral by `prime_power_uniform`. The parameter of that uniformity is the accumulated shift, which is why `regular_uniform_on` had to be generalized away from `Icc 0 a`.

**The repeated places are negligible.** `nestedPrime_abs_le` bounds a nested prime sum by the product of its levels' total weights times a bound on the test, by induction on the list. `nestedPrime_defect_le` is the same bound with one extra factor 1/(p−1) at the outer level, so its prefactor is the sum of `share_pow_tendsto`, which tends to zero. Together these say that a tuple of places with a repeat contributes nothing in the limit: identifying two levels merges their weights into l_p^{c+c'+2}/(p−1)², and the rest of the nest is bounded.

**The multinomial expansion of a group.** `surjSum_multinomial` writes `surjSum(S,n)`, the sum over the tuples with support exactly S, as `multiTerm(S,n)`: the sum over the compositions of n into positive parts indexed by S, each weighted by its multinomial coefficient. The route avoids inverting anything over the subset lattice. Mathlib's multinomial theorem `Finset.sum_pow_eq_sum_piAntidiag` expands the power (Σ_{p ∈ S} l_p)^n over all compositions supported anywhere in S; splitting that by the exact support of the composition gives Σ_{R ⊆ S} multiTerm(R,n), while `subset_pow` gives Σ_{R ⊆ S} surjSum(R,n) for the same power. `subset_sum_unique` — two functions on subsets with equal sums over every powerset are equal, by strong induction on the subset — then identifies the terms. `multinomial_restrict` and `prod_restrict` say that neither the multinomial coefficient nor the monomial sees the places where the exponent vanishes, which is what makes the support splitting an identity.

**The subset-to-tuple bridge.** `card_injective_fiber` counts the injective tuples lying over a subset S of size s: they are exactly the increasing enumeration `Finset.orderEmbOfFin` of S composed with a permutation of `Fin s`, so there are s! of them. The two inclusions are the content: a permutation gives an injective tuple whose image is S by cardinality, and an injective tuple with image S gives a permutation because `Finset.range_orderEmbOfFin` makes the enumeration surjective onto S, with `Equiv.ofBijective` turning the resulting injective self-map of `Fin s` into a permutation. `sum_injective_image` then fibres a sum over the injective tuples by `t ↦ image t` and reads off the constant on each fibre: a symmetric sum over the subsets of size s is the sum over the injective tuples, divided by s!.

**The composition reindexed.** `multiTerm_reindex` carries the group over the image of an injective tuple to a sum over the compositions of n on `Fin s` with every part positive, which is the shape a `nestedPrime` has. The bijection is `k ↦ k ∘ t` with inverse `extend`, the choice-free extension `extend t c j = Σ_r [t r = j] c r`; `extend_apply` and `extend_zero` give its two values, and `multinomial_reindex` says the multinomial coefficient does not see the reindexing, again by cancelling `Nat.multinomial_spec` against itself.

**The nested sum as a tuple sum.** `nestedPrime_tuple` writes a nested prime sum, indexed by the composition `c : Fin s → ℕ` through `List.ofFn c`, as one sum over the tuples `t : Fin s → Place` of the product of the levels' weights against `F` at the accumulated shift. The induction peels the head with `List.ofFn_succ` on one side and the `consEquiv` of this file on the other; `Fin.prod_univ_succ` and `Fin.sum_univ_succ` then match the two. This is the form in which the injective tuples left by the assembly can be compared with the nested sum, whose limit `nested_prime_tendsto` gives.

**The constrained product-sum.** `tuple_prod_sum` is the plain identity: a sum over tuples of a product over the coordinates is the product of the coordinates' own sums. `sum_tuple_remove` splits a tuple at one coordinate, through the `removeEquiv` built here from `Fin.insertNth` and `Fin.removeNth`, and `pinned_prod_sum` is the identity with one coordinate pinned: the pinned level contributes its own weight, the others their sums. `pair_prod_bound` is the piece the negligibility of repeats needs: with two coordinates forced to agree, the sum is at most (Σ_j w_r' j · w_r j) · W^s, where W bounds every level's total. The trick that gets it from one pinning rather than two is to absorb the second constraint into the weights: for a fixed value j at the repeated place, replacing the weight at r by its restriction to j turns the indicator into a product, after which `pinned_prod_sum` applies at r' and `Fin.exists_succAbove_eq` locates the surviving r-level in the remaining product.

For our prime weights the factor Σ_j w_r' j · w_r j carries the double 1/(p−1), so `share_pow_tendsto` sends it to zero while `nestedPrime_abs_le` keeps the rest bounded.

**The non-injective tuples.** `non_injective_bound` collects the previous paragraph into the statement the assembly uses: the tuples that repeat a coordinate contribute at most the number of pairs of coordinates times D·W^s, where D bounds every merged level's sum and W every single level's. Each non-injective tuple is counted by at least one pair, through `Function.not_injective_iff` and `Finset.single_le_sum`, and the sum over pairs is then bounded term by term by `pair_prod_bound`.

For our prime weights D is the sum of `share_pow_tendsto`, which tends to zero, and W the bound of `prime_weight_bound`, so the whole non-injective contribution vanishes in the limit while the number of pairs stays fixed.

**The shape of the cancellation.** Reading §21 of the manuscript settled what the orders two and above must come to, and the formalization now has the first half of it.

`shiftPow_succ_avg` is one integration by parts: with `VanishPast a F` saying that F vanishes from a on, a power weight at a level costs one more plain average and a factor, the boundary term vanishing because `shiftPow_vanishPast` carries the vanishing through an average. Iterating, `shiftPow_eq_iterAvg` says a power weight t^c is exactly c! times c+1 plain averages, and `nestedInt_factorial` lifts this to a whole composition: for cs with every part positive,

  nestedInt a (cs.map (·−1)) F x = (∏_{c ∈ cs} (c−1)!) · iterAvg a (Σ cs) F x   (x ≥ 0).

So every composition of n into positive parts lands on the *same* n-fold average, whatever its shape; only the factorials tell the compositions apart. The limit of the n-th moment is therefore that one average times a pure number,

  Σ_{s} ((−1)^s/s!) Σ_{c compositions of n into s positive parts} (n!/∏ c_r!)·∏_r (c_r−1)!
    = n! · [x^n] Σ_s ((−1)^s/s!)(Σ_{m ≥ 1} x^m/m)^s
    = n! · [x^n] exp(log(1−x)) = n! · [x^n] (1−x),

which is 1 at n = 0, −1 at n = 1 and **zero at every n ≥ 2** — exactly `sourceTest`. The cancellation at n = 2 checked by hand above is this identity's first nontrivial case, and the n = 3 case (−2 + 3 − 1 = 0) was checked by hand too.

**The cancellation, proved.** `compSum s n` is the sum over compositions of n into s positive parts of the product of the reciprocals of the parts. Two facts settle it:

* `comp_peel_at` peels one coordinate of a composition: the part removed is free between 1 and n, and the rest is a composition of what is left. The index set is reorganized as a sigma over that free part, by an explicit bijection with `Fin.insertNth` and `Fin.removeNth`.
* `comp_mul` multiplies by n. Since n is the sum of the parts, the factor can be distributed over the coordinates, each coordinate's own reciprocal cancels against it, and `comp_peel_at` applies at every coordinate at once:

      n · compSum (s+1) n = (s+1) · Σ_{j < n} compSum s j.

The `(s+1)` is what matters: in the alternating sum `cancelSeq n = Σ_s ((−1)^s/s!)·compSum s n` it cancels the `1/(s+1)!` down to `1/s!`, and `cancelSeq_mul` gets

      n · cancelSeq n = − Σ_{j < n} cancelSeq j,

the coefficient form of the differential equation satisfied by exp(log(1−x)). With `cancelSeq 0 = 1` the induction `cancelSeq_eq` closes:

      cancelSeq n = 1 (n = 0), −1 (n = 1), 0 (n ≥ 2),

which is exactly `DiffTrace.sourceTest a g n` read against `Jg(0)` and `J²g(0)`. No premise was added: this is a theorem about numbers, proved from the definitions.

**The first coefficients, proved.** `first_coefficients_limit` is the whole
`FirstCoefficients` obligation of Theorem 21.1: for every order n, every
finite set P of excluded primes and every test g of `Rank.Test` type, the
n-th coefficient of (21.4) converges to `DiffTrace.sourceTest a g n`.
`first_coefficients_hold` in `SimpleZeroResults` discharges the obligation
itself; the bridge's cutoff `a < Residue.length δ` is not needed.

The assembly from `moment_grouped`:

* `powerset_to_sizes` cuts the sum over all supports down to the sizes
  s ≤ n. A support of more than n places carries no composition of n with
  every part positive, so `multiTerm_eq_zero_of_card_lt` kills it; the
  sizes above the number of places are empty.
* `group_to_nested` rewrites one size as nested prime sums over the
  compositions of n, up to the tuples that repeat a place.
* `nested_prime_inner` replaces the moving inner average by its iterated
  integral, `non_injective_group_tendsto` discards the repeated places,
  and `nestedInt_factorial` evaluates every composition as the same
  n-fold average. This is `main_group_tendsto`: the size s contributes
  n!·compSum s n times the average.
* `corr_group_tendsto` kills the correction of that size (below).
* Summing the sizes, `cancelSeq_range` turns the numbers into
  `cancelSeq n`, and `source_value` identifies n!·cancelSeq n times the
  n-fold average of `J a g` with the source jet: the average of g at
  n = 0, minus the average of `J a g` at n = 1, and zero at every n ≥ 2.

**The correction.** `corr_set_le_half` bounds the correction at a support
S by a 1/(p−1) share of the total mass -- the half-line form of
`corr_set_le`, since a test of `Rank.Test` type is bounded only from 0 on.
`corr_group_to_tuples` then reads the subsets of size s as tuples: an
identity on the injective ones, where the s! copies of a subset are its
enumerations, and an inequality on the rest, every term being
nonnegative. `pinned_defect_bound` factors the resulting tuple sum so
that one distinguished coordinate carries the extra factor 1/(p−1) and
the others only contribute their mass, and `share_pow_tendsto` sends that
coordinate to zero. Nothing of the paper's estimate is weakened: the
bound holds at every k past the point where the mass and the level sums
are under control, and the limit is zero at every order and every size.

**A deviation in the formalization's favour.** Where the manuscript
estimates the cutoff discrepancy of a prime insertion, the Lean proof
eliminates it identically: where `cut` changes, the shifted argument
exceeds a and `Rank.Test` makes the test vanish.

**The mixed coefficients (21.5): the exact expansion.** The second
obligation is a Taylor coefficient in *two* shifts of the pair generating
function F_{g,G}, and the route taken is not the one of (21.4). Each
local block of the pair form depends on the two shifts only through
b_p = e^{-s l_p} and d_p = e^{-t l_p}, so every partial derivative of a
block is again an explicit combination of exponentials.

`SimpleZeroLeibniz.lean` proves the combinatorial half.
`iteratedDeriv_sum_prod` differentiates a finite linear combination of
products over the places any number of times, expanding the result over
tuples of places: the tuple records which place each derivative hits, and
`multi` counts the hits. The induction step is the finite product rule
`hasDerivAt_prod` followed by the head-tail reindexing `sum_tuple_succ`
of the tuples, with `multi_cons` matching the multiplicities.
`iteratedDeriv_sum_prod₂` applies this twice, once in each shift, and
gives a pair of tuples: one for each shift. Both are stated for an
arbitrary finite index type and an arbitrary derivative family, so no
smoothness side conditions enter.

`SimpleZeroMixedTuples.lean` supplies the analytic half. `dOne`, `dS`,
`dT` and `dST` are the partial derivatives of the four kinds of term that
occur in a block, and `blockD` assembles them into the (a,b)-th partial
derivative of the local block at the four index patterns of
`after`. `blockD_derivS` and `blockD_derivT` verify the two derivative
recursions, and `blockD_zero` identifies the order (0,0) member with
`after` itself. `mixed_generating_blocks` then rewrites `pair_tensor` as
a sum over pairs of squarefree indices of a product of local blocks, and
`pair_power_tuples` concludes:

  pairFunctional B w v (power M N) = (−1)^{M+N} Σ_{(u,v)} profiles ·
      Σ_{c,e} ∏_p blockVal(multi c p, multi e p)(u_p, v_p),

an exact identity at every order, for every profile and every box. This
is the mixed analogue of `moment_exact`, reached through the generating
function rather than through a second combinatorial expansion of the
divisor sums.

**The mixed block table.** `blockVal` is the block at zero shifts.
`blockVal_none` and `blockVal_none_zero`: a place in neither index
contributes only when no derivative hits it. `blockVal_left_zero` and
`blockVal_right_zero`: with no derivative the off-diagonal blocks
*vanish*, which is the structural difference with (21.4), where the entry
at exponent one has the constant term 1/(p−1). `blockVal_both_zero`: with
no derivative the diagonal block is the squarefree mass 1/(p−1), so the
places carrying no derivative form the common squarefree index exactly as
in the manuscript. `blockVal_left_pure` and `blockVal_right_pure`: a
place of one index hit in one shift only contributes −(−l_p)^{a+b}/(p−1);
`blockVal_left_mixed` and `blockVal_right_mixed`: hit in both shifts it
contributes zero. `blockVal_both_mixed`, `blockVal_both_left` and
`blockVal_both_right` give the diagonal corrections, all of them with the
smaller factor 1/(p−1)^2, which is the manuscript's O(l_p/p^2).

### The decomposition of (21.5)

`mixed_exact` puts the exact coefficient of `pair_power_tuples` into the
shape the limit needs.  Fix a pair of tuples `c : Fin M -> Place`,
`e : Fin N -> Place` and let `S = jointSupport c e` be the places either
tuple touches.  Away from `S` both local orders are zero, so the local
block is exactly the squarefree weight of the common index
(`block_off`); inside `S` the block vanishes unless both indices are
split there (`block_gate`).  The sum over the two divisors therefore
splits -- `split_divisor`, `gated_divisor` and `split_flip` -- into a
subset `Tu` of `S` carried by the first index, a subset `Tv` of `S`
carried by the second, and a common squarefree index `D` avoiding `S`
(`pair_decompose`).  Writing `sigma_T` for the sum of `l_p` over `T`:

    pairFunctional B (ext g) (ext f) (power M N)
      = (-1)^(M+N) * sum over c, e, Tu subset S, Tv subset S of
          (prod over j in S of blockVal ...) *
            (eval_B (x |-> g (sigma_Tu + x) * f (sigma_Tv + x))
              - corrPairSet B g f sigma_Tu sigma_Tv S)

The two profiles are evaluated by `pair_profiles`: both cutoff
discrepancies are removed exactly, as at one place, and the normalized
index sum is the common evaluation of the product of the two shifted
tests minus the correction (`inner_div_pair`).  Nothing is estimated
here; the identity holds at every order and for every box.

### The configurations that survive

The block table is packaged for the limit in three statements.  At a
place whose derivatives all come from one side, carried by exactly one
of the two indices, the block is `-(-l)^(A+C)/(p-1)` and does not depend
on which index carries it (`blockVal_pure`): the mixed kernel
`2 - b - d` is a sum, so the place contributes either an `s`-derivative
or a `t`-derivative in either index state.  This is the main
configuration, and it is the reason the manuscript's
`log(1+sJ) + log(1+tJ)` exponentiates to `(1+sJ)(1+tJ)` on each index
separately.  A place hit by both tuples contributes nothing unless both
indices are split there (`blockVal_cross`), and a place where both
indices are split carries two inverse factors, with
`|blockVal| <= ((2|l|)^(A+C) + 3|l|^(A+C))/(p-1)^2`
(`blockVal_tt_bound`).  The two-sided correction obeys the same bound as
at one index: `corr_pair_le` makes it at most
`G*F*(sum of 1/(p-1) over S)*totalMass`.

### The configurations, place by place

For the limit the product over the joint support is read off
configuration by configuration.  `block_prod_gate`: a pair of index sets
that leaves a place of the support untouched contributes nothing.
`block_prod_cross`: a place hit by both tuples and split in only one
index contributes nothing.  `block_prod_overlap`: a place where both
indices are split costs one further `1/(p-1)`, which is what sends the
overlapping configurations to zero.  `block_prod_main`: in the remaining
configuration -- every place hit by one tuple only and carried by
exactly one index -- the product is the pure value at every place,
`prod -(-l)^(A+C)/(p-1)`.  Throughout, `blockVal_bound` and
`block_prod_bound` give the one uniform bound
`((2l)^(A+C) + 3 l^(A+C))/(p-1)` per place, valid in every
configuration, since `1/(p-1) <= 1`.

### The main configuration isolated

`pair_inner_split` splits the sum over the two index sets into the main
configuration -- no place of the joint support split in both indices,
every place covered -- and the overlapping one, the pairs that leave a
place untouched contributing nothing.  On the main part,
`pair_main_cross_zero` kills every pair of tuples whose supports meet,
so only disjoint supports contribute, and `pair_main_value` replaces the
block product by the pure product `prod -(-l)^(A+C)/(p-1)`, which no
longer depends on the index sets and comes out of the sum.  What is left
of the index sets is `main_pairs_reindex`: the main configurations are
exactly the ways of splitting the joint support between the two indices,
a sum over subsets `T` of `S` with the second index carrying `S \ T`.

### The four groups of places

With the supports disjoint, both halves of the main term factor over the
two tuples.  `pure_prod_split` splits the pure product: each place
carries the multiplicity of the tuple that touches it.
`split_subsets_disjoint` splits the sum over the ways of dividing the
joint support between the two indices into independent choices inside
each support, and `sdiff_union_split` says the complement splits too.
`pair_main_factored` combines them: the main term for one pair of tuples
is a sum over four groups of places -- the `s`-derivatives and the
`t`-derivatives of each index -- with the product of the pure factors of
the two tuples in front.  `pure_prod_sign` puts each pure product in the
form the grouping needs: a sign `(-1)^(n + |S|)`, the inverse factors of
the places, and the powers of their logarithms; the sign is the source
of the cancellation, exactly as at (21.4).

### From places to coordinates

The last reindexing turns the splitting of the support into a splitting
of the coordinates.  `sum_split_tuple` reads a tuple as a pair of
tuples once its coordinates are divided in two.
`split_tuple_subsets` is the bijection behind it: for a fixed tuple, the
subsets of its support correspond exactly to the sets of coordinates
whose places are kept apart from the places of the rest -- a subset `T`
gives the coordinates landing in `T`, a separated set `K` of coordinates
gives the places it covers.  `sum_tuple_subsets_swap` puts the sum in
that form, over splittings of the coordinates with the separation
condition carried as a gate.  What the gate excludes, a place shared by
the two halves, is a configuration with two inverse factors at one
prime, the same remainder that `block_prod_overlap` controls.

### The two halves as tuples of their own

Each half of the coordinates is a tuple in its own right, and the
factors of (21.5) are read off from it.  `multi_restrict` computes the
multiplicities of that tuple: the number of coordinates of the half that
carry a given place.  `support_restrict` identifies its support with the
places the half covers.  `multi_split` says that at a place covered by a
separated half the multiplicity of the whole tuple is already the
multiplicity of that half, since no coordinate outside it reaches that
place.  `support_union_split` and `images_disjoint` cut the support of
the tuple into the two halves' places, disjointly, and
`pure_prod_coords` concludes: the pure product of a tuple is the product
of the pure products of the two tuples its coordinates form.  With
`pair_main_factored` this writes the main term of (21.5) as a product of
objects of one index each, which is where the single case of (21.4)
takes over.

### One index at a time

`pureProd` and `shiftOf` name the two things a tuple contributes: the
product of its pure factors and the shift its places add to the
argument of the test function.  `sideFun` is one index of (21.5): the
sum over a tuple of `s`-derivatives and a tuple of `t`-derivatives of
the pure factors times the test function at their joint shift; its
nested form is `sideFun_nested`.  `eval_sum` and `eval_const_mul` are the
linearity of the common evaluation -- it is a finite sum of point
evaluations, so it passes through finite sums and constants -- and
`side_prod_eval` is the identity the factorization aims at: the common
evaluation of the product of the two indices is exactly the sum over the
four groups of places of the four pure products times the common
evaluation of the product of the two shifted test functions.  Read from
right to left it assembles the main term of (21.5); read from left to
right it is the point where the limit of each index can be taken
separately, by the machinery of the single case.

### Each index is an object of (21.4)

`pure_tuple_grouped` is the grouping of (21.4) in tuple form and for an
arbitrary function of the shift: summing the pure products of all tuples
of length `n` and grouping by the support gives the sign `(-1)^n`, and
for each support the sign of its cardinality, one inverse factor for
each of its primes, the combinatorial weight `surjSum` of the tuples it
carries, and the function at the shift the support produces.  Comparing
it with `moment_grouped` identifies the object of one index with the
coefficient of (21.4) at the total order, up to that sign.

The two tuples inside one index are then read as one.
`multi_append` and `support_append` say that concatenation adds the
multiplicities and unites the supports, and with disjoint supports
`shiftOf_append` and `pureProd_append` say that the shifts add and the
pure products multiply -- the reason the `s`- and `t`-derivatives inside
one index are interchangeable, which is where the factors `(1+sJ)` and
`(1+tJ)` of the manuscript come from.  `sum_append` reindexes the sum
and `side_eq_tuple` concludes: one index of (21.5) is the object of
(21.4) at the total order, up to the pairs of tuples that share a place.

**A correction.**  An earlier version of this section claimed that the
pairs sharing a place vanish in the limit, and that is wrong.  The
remainder of `side_eq_tuple` is a difference of two sums over those
pairs.  The first, with the pure products of the two tuples multiplied,
does vanish: the shared prime contributes an inverse factor from each
tuple, two at one prime, which is the configuration `share_pow_tendsto`
kills.  The second, with the pure product of the concatenation, keeps
only one inverse factor at that prime, and it does not vanish: already
for one `s`-derivative and one `t`-derivative at the same prime the sum
is `Σ_p l_p^2/(p-1)`, whose limit is `∫_0^a y g(y+x) dy`, not zero.  So
the object of one index is the object of (21.4) at the total order less
that diagonal part, and `side_eq_tuple` is an identity, not a limit
statement.  What the surviving configurations of (21.5) actually
require is the gated object, where the places of the `s`-derivatives and
of the `t`-derivatives of one index are kept apart -- which `mixed_exact`
and `pair_main_value` already guarantee, a place hit by both tuples
surviving only in the overlap configurations, which do vanish.  The
clean route to its limit is therefore the double grouping, by the
support of each of the two tuples separately: the `s`-levels and the
`t`-levels stay apart, coincidences across the two groups carry two
inverse factors at one prime and vanish, and the limit splits into
independent sums over the two support sizes -- which is exactly the
shape of the factors `(1+sJ)` and `(1+tJ)` of the manuscript.
`tuple_nested` and `tuple_uniform` remain correct as statements about
the object of (21.4) at the total order, and the remainder they control
is the one of `group_to_nested`, where every level carries its own
inverse factor; it is only the passage from one index of (21.5) to that
object which the diagonal part obstructs.

### The nested prime sums of (21.5)

`nestedPrime_shift` and `nestedInt_shift` say that shifting the function
of a nested sum is the same as shifting its base point, which is what
lets the external argument of (21.5) be carried as the base point of the
nested sums of (21.4) -- and the limit of those is uniform in the base
point, by `nested_prime_limit`.  `tuple_nested` carries out
`group_to_nested` at every support size: the object of one index of
(21.5) is, at base point `x`, the alternating sum over support sizes of
the nested prime sums over the compositions, less the tuples with a
repeated place.  Each nested sum converges, uniformly in `x` on a
window, to the iterated shift integral, and the repeated places are
bounded by the same sums with the function replaced by one, which tend
to zero; so the convergence of one index is uniform in `x`, which is
what the product of the two indices needs.

### The limit of one index, uniformly in the base point

Three statements make the convergence of one index uniform in the
external argument.  `non_inj_abs_le` bounds the tuples with a repeated
place by the same sums with the test function replaced by its bound,
which no longer depends on the base point -- the bound on a test
function being `test_bound`, and the arguments staying non-negative
because the logarithms and the base point are.
`rest_dominating_tendsto` is the limit of those bounding sums: zero, by
`non_injective_group_tendsto` with the constant function one.
`size_nested_uniform` is the nested part at one support size: finitely
many compositions, each converging uniformly on a window by
`nested_prime_limit`, so their weighted sum converges uniformly as
well.  Together they give the convergence of one index of (21.5),
uniformly in the base point, which is what the product of the two
indices needs.

### One index converges, uniformly in the base point

`tupleInt` is the limit of one index: the alternating sum over support
sizes of the iterated shift integrals over the compositions.
`size_rest_uniform` makes the remainder of one size uniformly small, by
`non_inj_abs_le` and `rest_dominating_tendsto`; `size_diff_bound` is the
arithmetic of one size, a factor of absolute value at most one against a
nested part near its limit and a small remainder.  `tuple_uniform`
assembles them over the `n+1` sizes: on a window of the base point, one
index of (21.5) converges uniformly to `tupleInt`.  That uniformity is
what the product of the two indices needs, since the common evaluation
can then be moved from the two converging objects to their limits at the
cost of the total mass.

### The double grouping

`pure_pair_grouped` is the grouping the gated index object needs: the
sum over pairs of tuples of the pure products, grouped by the support of
each tuple separately.  It is `pure_tuple_grouped` applied twice, once
inside the other, the inner application carrying the outer shift in its
function -- which is legitimate because that grouping holds for an
arbitrary function of the shift.  The result is a double sum over the
two supports, each with its own sign, its own inverse factors and its
own combinatorial weight, and the test function at the sum of the two
shifts.  The `s`-levels and the `t`-levels are thereby kept apart, so
the limit will split into independent sums over the two support sizes,
which is the shape of the factors `(1+sJ)` and `(1+tJ)` of the
manuscript.  The configurations where a prime appears in both supports
carry an inverse factor from each and vanish, so the gate costs nothing
in the limit.

### One index as an object applied to an object

`side_eq_tuple_tuple` is the form the limit is actually taken in: one
index of (21.5) is the object of (21.4) at the order of its
`s`-derivatives, applied to the object of its `t`-derivatives shifted by
the base point.  No grouping is needed for it, only the two definitions.
Its value is that both factors are already understood: the inner object
converges uniformly in its base point by `tuple_uniform`, and the outer
one is, after `tuple_nested`, a sum of nested prime sums, which
`nestedPrime_abs_le` bounds by the total weight of their levels times
the supremum of the function and which `nestedPrime_sub` makes linear in
that function.  So the inner object may be replaced by its limit at a
cost that vanishes, and the fixed limit function, smooth by
`nestedInt_smooth`, is then a legitimate argument for
`nested_prime_limit`.

### The object of (21.4) as an operator

Three lemmas make the outer object of `side_eq_tuple_base` usable.
`tupleFun_sub` is its linearity in the function.  `tuple_weight_le`
bounds the total weight of the tuples of one size by `w^s`, where `w`
bounds the weight of each level: it is `tuple_term_sum` read through
`nestedPrime_abs_le_nonneg` with the constant function one.
`tuple_size_abs_le` then bounds one size of the expansion by twice that
weight times the supremum of the function -- the main part through
`nestedPrime_abs_le_nonneg`, the part with a repeated place through
`non_inj_abs_le` and the weight bound.  Summing the sizes,
`tuple_abs_le` gives a constant `C`, depending only on the order, the
window and the shape of the expansion, with

  `|tupleFun_k n F x| ≤ C · sup |F|`

for every function and every base point, once `k` is large: the level
weights are eventually bounded by `(a^n+1)(a+1)` by `prime_weight_bound`,
and nothing else about the function is used.  This is the operator bound
that lets the inner object of one index be replaced by its limit at a
cost that vanishes.

### One index of (21.5) converges

`side_uniform` is the limit of one index, uniformly in the base point on
any window: the object of (21.4) at the order of the `s`-derivatives
applied to the object at the order of the `t`-derivatives, which is the
pair of factors the manuscript writes as `(1+sJ)` and `(1+tJ)`.  The
proof splits the difference in two.  The inner object is replaced by its
limit; the cost is the operator bound `tuple_abs_le` times the uniform
error of `tuple_uniform`, and the window needed for that error is only
the support of the test function, because beyond it both the object and
its limit vanish -- `tupleFun_vanish` since every shift is nonnegative,
`tupleInt_vanish` since the integration variable only moves the point up.
What is left is `tuple_uniform` once more, for the limit function, which
`tupleInt_test` shows to be a test function on the same window: smooth
by `nestedInt_smooth` and supported where the original is.

### The two indices together

`side_bounded` records that one index is eventually bounded on a window:
it is within one of its limit, and that limit is continuous, so bounded
on the compact window.  `side_prod_uniform` then has the product of the
two indices converge to the product of the limits, uniformly in the base
point: write the difference as `(A_k-A)·B_k + A·(B_k-B)`, bound the first
factor of each term by `side_uniform` and the second by `side_bounded`
and by continuity of the limit.  The product is what the common
evaluation averages, one base point at a time, so this is the last step
before the evaluation itself is passed to the limit.

### The common evaluation passes to the integral

`side_eval_limit` is the analytic end of one configuration of (21.5):
the common evaluation of the product of the two indices converges to the
window integral of the product of their limits.  The evaluation is moved
to the limit by `Atoms.perturb`, which costs the mass of the common
measure times the uniform error of `side_prod_uniform`; what remains is a
fixed smooth function, the product of the two limit objects, and
`Atoms.Regular.fixed` integrates it.  This is the same route as
`nested_limit` in the single case, with the product of two indices in
place of one inner average.

### One configuration, split into its four groups

`config_split` is the algebraic heart of the passage from the surviving
configurations to the two indices.  For one pair of tuples it turns the
division of the two supports between the two indices into a division of
the coordinates of the two tuples: `split_tuple_subsets` twice, then
`pureProd_coords` for each tuple, with `shiftOf_restrict` and
`support_sdiff_image` matching the shifts.  The result is a double sum
over separated sets of coordinates, each term the product of the pure
products of four tuples -- the `s`- and `t`-derivatives of each of the
two indices -- at the two shifts they produce.  The gate, which keeps the
two halves of one tuple from sharing a place, is what makes the inverse
factors split evenly; the configurations it excludes carry two inverse
factors at one prime, as elsewhere in (21.5).

### The configurations gathered into the four groups

`tuple_gate_split` says that a tuple separated along a set of its
coordinates is the same thing as a pair of tuples, one on each part,
with no place in common; the bijection is the obvious restriction, and
its inverse glues two tuples by the membership test.
`sum_filter_comm` swaps a sum with a sum gated by a condition on both
indices.  With these, `config_sum_split` sums `config_split` over the
two tuples and moves the sums over the divisions of the coordinates
outside: each division of the coordinates of the `s`-tuple and of the
`t`-tuple contributes the pure products of four tuples, two for each
index, gated so that the two halves of one tuple keep their places
apart.  The summand is already the summand of `side_prod_eval`, which is
the evaluation of the product of the two indices; what separates them is
exactly that gate.

### How much the pure products weigh

`pureProd_abs` records that in absolute value a pure product is just the
inverse factors times the logarithms, the signs of `pure_prod_sign`
cancelling; `pure_abs_grouped` groups those absolute values by the
support, as `pure_tuple_grouped` does the signed ones but with no signs
left.  `pure_abs_sum_le` then bounds the whole weight of one order by a
constant: `powerset_to_sizes` splits the supports by size,
`group_to_nested` with the constant function one turns each size into
nested prime sums less a nonnegative part with a repeated place, which
may be dropped, and `nestedPrime_abs_le_nonneg` bounds each nested sum by
the total weight of its levels.  This is the bound the gate of
`config_sum_split` needs: the configurations it excludes have a prime in
two of the four groups, and there the weight of the remaining groups is
what has to be bounded while the shared prime supplies two inverse
factors.

### The pairs that share a prime

The gate of `config_sum_split` keeps the two halves of each index on
disjoint sets of primes, while `side_prod_eval` has no such restriction;
the difference is the pairs of tuples with a prime in common.
`tuple_fiber_split` cuts away the coordinates of a tuple that land on a
given place, leaving a tuple on the other coordinates that avoids it, and
`pureProd_fiber` factors the weight accordingly: the place takes one
inverse factor and a power of its logarithm.  `place_weight_le` sums
this over the tuples that meet the place: the higher powers of the
logarithm go into a constant (`placeWeightConst`), the weight of what is
left is bounded by `pure_abs_sum_le`, and one factor of the logarithm
over `p-1` survives.  Counting each pair at one of its shared places,
`share_pair_le` bounds the whole shared sum by the square of that share,
summed over the places, times a constant; `share_pair_tendsto` then sends
it to zero, the shared prime carrying one inverse factor from each half,
which is exactly the hypothesis of `share_pow_tendsto`.

### What the gate costs

`gate_iff_disjoint` records that the gate of `config_sum_split` says
exactly that the two halves of a tuple occupy disjoint sets of places.
`gate_four_le` then measures what dropping it costs: the gated and the
free sum over the four groups differ only in the configurations where one
of the two tuples meets its partner, and there the other pair contributes
no more than its whole weight, so the difference is at most the weight of
the sharing pairs of one side times the total weight of the other, in
either order, times a bound for the evaluation.  The factoring is
`sum_pair_factor` and `sum_pair_factor'`, stated for any gated or free
pair of double sums.  With `share_pair_tendsto` for the sharing pairs and
`pure_abs_sum_le` for the totals, this bound tends to zero.

### One block of configurations converges

`gate_pair_to_four` and `side_pair_to_four` write the gated sum of
`config_sum_split` and the free sum of `side_prod_eval` as the same
four-fold sum over the four tuples -- grouped by tuple in the first,
by index in the second -- so that `gate_four_le` applies to their
difference.  `shift_eval_bound` supplies the uniform bound for the
evaluation (`eval_abs_le` against the bounded mass of the common measure
and `test_bound` for each test function), `share_pair_tendsto` sends the
sharing pairs to zero, and `pair_abs_total_le` keeps the whole weight of
the other side bounded.  `gate_block_limit` puts these together: one
block of the configurations of (21.5), that is one pair of subsets of the
two orders, converges to the window integral of the product of the two
limiting objects -- the object of (21.4) at the orders of that block
applied to `g`, times the one applied to `f`.

### The blocks collapse into binomial counts

`sum_card_choose` records that a sum over the subsets of a finite index
set whose summand depends only on the size collapses into binomial
coefficients, and `card_sdiff_univ` gives the size of a complement.
`config_limit` uses them: each block of configurations converges by
`gate_block_limit`, a finite sum of convergent sequences converges to the
sum of the limits, and the limit of a block depends on its two subsets
only through their sizes, so the two sums over subsets become the
binomial counts of the manuscript.  What is left for (21.5) is the
passage from the coefficient itself to these configurations -- the
overlap configurations and the correction of `mixed_exact` -- and the
identification of the limit with `coeffTest`.

### The pairs whose supports meet

The main term of `mixed_exact` keeps only the pairs with disjoint
supports -- those where each prime carries derivatives of one factor
alone -- the others being killed by `pair_main_cross_zero`; but the
configuration sum of `config_sum_split` runs over all pairs.  The
difference is the pairs whose supports meet.  `nonpure_config_le` bounds
one such pair by its weight times the evaluation's bound, a pair of
orders having at most `2^M 2^N` configurations, and
`nonpure_config_tendsto` sends the whole of it to zero by
`share_pair_tendsto`.

### The tuples charged the inverse factors of their own places

The overlap configurations of (21.5) -- those where a prime lies in both
subsets -- carry one inverse factor beyond the one their place already
has.  `place_sum_weight_le` charges the place rather than the tuple: by
`place_weight_le` each place pays one inverse factor and one logarithm,
so what is left is the logarithm against the square of the inverse
factor, and `place_sum_weight_tendsto` sends that to zero by
`share_pow_tendsto`.

### What the overlap configurations cost

`pureProd_abs_multi` writes the weight of a tuple place by place, and
`multi_support_sum` gives its total multiplicity, so `block_weight_le`
identifies the block weight of `block_prod_overlap` with the weight of
the concatenated tuple up to a bounded combinatorial factor.
`overlap_config_le` then bounds a whole overlap sum: a configuration
whose two subsets share a prime loses an inverse factor there, that
factor is no larger than the sum of the inverse factors over the joint
support, and a pair of subsets of the joint support has at most
`4^(M+N)` configurations.  What is left of (21.5) is the sum of this
bound over the pairs, which `place_sum_weight_tendsto` sends to zero, the
same majorant serving for the correction of `mixed_exact`.

### The overlap configurations and the correction vanish

`corr_config_le` bounds the correction of `mixed_exact` at a pair: the
correction is already small at each configuration (`corr_pair_le`: the
sum of the inverse factors over the joint support, against the mass of
the box), the block product is the weight of the concatenated tuple up to
a bounded factor, and there are at most `4^(M+N)` configurations.  Both
this and `overlap_config_le` leave the same majorant -- the weight of the
pairs, each charged the inverse factors of the primes of its joint
support -- which `pair_place_sum_tendsto` identifies, through
`sum_append`, with the tuples of length `M+N` and sends to zero.
`overlap_tendsto` and `corr_pairs_tendsto` are the two limits.

What is left of (21.5) is the assembly: the inner sum of `mixed_exact`
splits into the main configurations of the pure pairs, which
`config_sum_split` and `config_limit` carry to the binomial counts, and
the three error terms above, together with the identification of the
limit with `coeffTest`.

### The object of (21.4) collapses, and so do the binomial counts

Every composition of an order into positive parts lands on one and the
same iterated average (`nestedInt_factorial` of the first coefficients),
the factorials telling the compositions apart, so `tupleInt_collapse`
writes the object of (21.4) as that average against the numbers of
`cancelSeq`.  Since `cancelSeq` is `1, -1, 0, 0, ...`, the object is the
test itself at order zero (`tupleInt_zero_eq`), its average over the
window at order one (`tupleInt_one_eq`), and nothing at all beyond
(`tupleInt_two_le`).  This is why only the first two derivatives survive
in the coefficients of (21.5): in the limit of `config_limit` a block
contributes only when both of its orders, and both of their complements,
are zero or one.

### The residue pairing against a monomial

`xx_pow`, `xxy_pow` and `xxyy_pow` complete the derivatives of the power
basis that `Bi.pair` calls for, and `pair_power_eval` reads all eight of
them off at the origin.  Each is a power of zero, so a monomial of degree
three or more in either variable pairs to nothing: the coefficient
`coeffTest a g f M N` vanishes once `M` or `N` exceeds two, matching the
vanishing of the object of (21.4) beyond order one.  What is left for
(21.5) is the assembly of `mixed_exact` -- main configurations against
the three error terms -- and the comparison of the surviving nine cases
with this pairing.

### The blocks of (21.5), evaluated

On the window the average of a test over the shifted window is its tail
integral, because the part beyond the window carries nothing
(`shiftPow_zero_eq_J`, with `J_vanishPast` and the twofold form
`iterAvg_two_eq_J`).  Together with the collapse of the object of (21.4)
this evaluates a block of the limit of `config_limit`:
`tupleInt_pair_value` says that `tupleInt a m (tupleInt a n g)` is `g` at
orders `(0,0)`, the tail integral `J a g` at `(0,1)` and `(1,0)`, the
twofold tail integral at `(1,1)`, and zero otherwise -- the very entries
of `rankB`.  What is left for (21.5) is the assembly of `mixed_exact` and
the comparison of the surviving nine cases with `pair_power_eval`.

### The limit value is the test coefficient

`rank_pair_pointwise` compares the two integrands at every point of the
window: the residue pairing of `rankB` with a monomial is the alternating
binomial sum of the blocks of (21.4).  Both sides vanish beyond the
second order -- the pairing by `pair_power_eval`, the sum because one of
the two factors of every block then has an order of at least two -- and
on the nine surviving orders the entries match term by term.
`integral_double_sum` takes the finite sums outside the window integral,
so `config_value` reads

    coeffTest a g f M N = (-1)^(M+N) * ∑_{s≤M} ∑_{t≤N} C(M,s) C(N,t)
      ∫₀^a tupleInt a s (tupleInt a t g) · tupleInt a (M-s) (tupleInt a (N-t) f),

which is exactly the limit of `config_limit` against the sign of
`mixed_exact`.  What is left for (21.5) is the assembly: the inner sum of
`mixed_exact` against the three error terms.

### The regrouping of the exact sum

`main_config_value` evaluates the main configurations of a pair whose
supports are disjoint: `pair_main_value`, `main_pairs_reindex` and
`pair_main_factored` turn the gated sum over the joint support into the
two pure products against the double subset sum, the shifts of a disjoint
union adding by `Finset.sum_union`.  `cross_of_not_disjoint` supplies the
other case: a pair whose supports meet carries a prime charged on both
sides, so `pair_main_cross_zero` kills its main configurations.

`mixed_regroup` then rewrites the exact inner sum of `mixed_exact`, for
abstract `Φ` and `Ψ`, as

    (pure pairs, all of them) - (pairs whose supports meet)
      + (configurations with a shared prime) - (the correction),

the first group being the left-hand side of `config_sum_split` and the
last three exactly the three objects already proved to vanish in the
limit.  What is left is to instantiate `Φ` and `Ψ` at the window
evaluation and the correction and take the limit of the four groups.

### (21.5) is proved

`mixed_coefficients_limit` assembles the four groups.  Instantiating
`mixed_regroup` at the window evaluation and at `corrPairSet`, the exact
sum of `mixed_exact` becomes the pure pairs minus the pairs whose
supports meet, plus the shared-prime configurations, minus the
correction.  The pure pairs are the left-hand side of
`config_sum_split`, so `config_limit` carries them to the alternating
binomial sum; the other three groups tend to zero by
`nonpure_config_tendsto`, `overlap_tendsto` and `corr_pairs_tendsto`; and
`config_value` identifies the limit value, against the sign of
`mixed_exact`, with `coeffTest a g f M N`.  `mixed_coefficients_hold` in
`SimpleZeroResults` therefore discharges the obligation
`MixedCoefficients J δ` of §21.1 outright, for every finite set of
excluded primes, every window and every pair of tests, with no cutoff
on `a`.

**What remains for (21.5).** Four steps.  The corrections `corrPairSet`
vanish in the limit, as in the single case.  The pairs of tuples that
repeat a place, or that put both indices on one place, are negligible,
so the two sides separate.  Each side is then a one-variable nested
prime sum, and `nested_prime_limit` applies inside the common evaluation
because the evaluation is linear and the test is a product of two
one-variable nested sums.  Finally the cancellation: the mixed kernel
(2 - e^{-su} - e^{-tu})/u exponentiates to (1+sJ)(1+tJ) on each index
separately, so each side carries its own copy of the (21.4)
cancellation, and the result is identified with `coeffTest`.  Then
`MixedTrace`.  For Sections 22–30 see the separate [Hilbert modular
development](../../../hilbert/README.md).
