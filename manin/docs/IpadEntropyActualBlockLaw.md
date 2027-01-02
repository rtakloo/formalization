# Unrestricted §28 block weights and the §30 sample (issue #62)

**Checked conditional reduction.** [EntropyActualBlockLaw.lean](../Manin/EntropyActualBlockLaw.lean)
constructs the finite coset law from local Haar data and proves normalization
through the common and raw samples. The actual §20 contact data, their
identification with the §28 choices, and Proposition 30.2 remain open.

## Source and hypotheses

I used the [arXiv:2612.37749v1 PDF](https://arxiv.org/pdf/2612.37749v1),
with printed page numbers. The local definition is in **§20, “First
contacts”, p. 94**, immediately after (20.1). The prime marking argument
is in §19.

* **§19, pp. 92–93.** For a nonempty finite window `W`, put
  `m(W) = ∑_{p∈W} 1/p`. The mass of a choice is `1/(p m(W))`.
  `UnitaryMarkFixed.lean` proves finite product normalization.
  Lemma 19.2(1) compares averages under additional asymptotic hypotheses,
  including a fixed number of disjoint windows, minimum window mass
  tending to infinity and uniform growth of the scales after up to two
  divisions per window. A single dyadic interval of split primes has
  reciprocal mass tending to zero by the estimate on p. 92. The finite
  normalization argument uses none of the asymptotic comparison.
* **§20, p. 94.** Start with `ω_p = ∏_{v|p} ω_{H,v}`. At a good prime use
  the type `C` with one transverse order-one contact at the specified
  degree-one place for label `j`, integral elsewhere above `p`. The
  simultaneous and higher residue degree contacts are omitted. Equation
  (20.1) gives mass `p⁻¹(1 + O(p⁻¹/²))` for the type. Restrict to the
  type and normalize to mass one. The paper identifies the result with
  normalized Haar on the type because the local height is constant there.
  It uses the image under `g_v ↦ g_v K_v`. Neither equal coset weights
  nor saturation of the type by cosets is assumed.
* **§28, p. 108.** With `n = dim G`, take one slot per label at each of
  `n(n²+1)` positions. The paper's `S` consists of
  primes completely split in the fixed Galois extension outside fixed
  exclusions. For each slot use `S ∩ [R_{k,j}, 2R_{k,j})`, the
  prescribed ideal and the §20 coset weights.
  The prime weights `ξ` are nonnegative, sum to one and have maximum
  `R_{k,j}^{−1+o(1)}`. Only the first two conditions enter normalization.
  Keep the original weights even on excluded support.
* **§30, pp. 114–115.** Use disjoint block ranges above the test primes
  and the product before restrictions. In (30.1) a collision within a
  block or with excluded support leaves the state unchanged and sets
  `h_b = 1`. It leaves the sample weight unchanged too. Each tagged copy
  in the auxiliary lists has its own block factor. At every stage average
  the integer from 0 through `T−1` with mass `1/T`.

## What the Lean file proves

All names below are in `Manin.Contact62`. A `Contact` supplies a
topological group with Borel measurable space, open subgroup `K`, Haar
measure `μ` and measurable set `C` with compact closure and positive
measure. Relative compactness is a sufficient hypothesis used here.
The paper's fixed-scale finiteness statement alone does not supply a
Lean proof of this hypothesis.

1. `Contact.proj_eq` fixes the convention `gK = hK ↔ g⁻¹h ∈ K`.
   No normality is required. The quotient is discrete, so the continuous
   image of the compact closure is finite. `Contact.Coset` keeps the
   entire image of `C`, even a point of mass zero. `Contact.pushed` maps
   `ProbabilityTheory.cond μ C` to that quotient. For every quotient set
   `A`, `Contact.pushed_apply` gives the real mass
   `μ(C ∩ proj⁻¹(A))/μ(C)`. The pushforward vanishes off the image by
   `pushed_outside`. The measurable singleton fibers intersected with
   `C` partition it, giving `mass_nonneg` and `mass_one`.
2. At stage `d`, let `P d a` be the finite prime choices in slot `a`
   and `D d a p` the contact data for a choice. `Block D d` is the
   dependent sum over prime tuples of the product of their coset types.
   For any prime-tuple weight `π`, `prime_marginal` recovers `π d p`
   by summing over cosets, without dividing by `π d p`. For arbitrary
   normalized nonnegative slot weights, `slot_product` gives exactly
   `∏ₐ ξ(d,a,pₐ) κ(d,a,pₐ,cₐ)`, with `κ` the singleton mass above.
   `slot_prime_laws` and `slot_laws` derive the prime and joint
   `Replay.Canonical.Laws` for `T > 0`. There is no disjointness test,
   collision filter or renormalization.
3. Take #56's `W = Block D`, `w = weight D (primes ξ)` and the unit seed
   `primeStageSeed`. `common_nonneg` and `common_one` apply with
   `slot_prime_laws`. For any real observable, `raw_marginal` applies
   #58's `marginal58` to project away precisely the stage-zero dummy
   integer and extra trees. `rawEquiv` flattens the direct tree and
   retains the chronological integers. `raw_product` identifies
   `rawMass58` pointwise with one joint factor per enumerated leaf
   times `(1/T)^B`, where `B` counts stages. Equal values at distinct
   tags remain distinct coordinates. `slot_raw_law` proves nonnegativity
   and mass one from the slot hypotheses.
4. The **separated-window specialization** reuses bootstrap's
   [EntropyPrimeWindowLaw.lean](https://github.com/rtakloo/formalization/blob/20a66cc2827e45b89990a9f23a050fb3e161d856/manin/Manin/EntropyPrimeWindowLaw.lean).
   For `B > 0`, `T > 0`, nonempty grid windows and local data `L`,
   `grid_laws` and `grid_raw_law` use `prime_stage_laws`.
   `grid_marginal` recovers exactly `primeStageWeight` on
   `PrimeStageBlock`. The grid's `UnitaryMarkWindows.separate` requires
   disjointness across **all** stage-slot pairs, including slots in
   the same block. So this specialization cannot model arbitrary
   overlapping §28 windows. Use the general slot result in that case.

## Outstanding manuscript application

* Construct `D` from the actual local group, compact opens and good
  models. Prove measurability, compact closure (or supply weaker
  finiteness hypotheses), positivity and equality of the conditioned
  Haar measure with the normalized restriction of `ω_p`. If working
  with the full local product at `p`, identify its quotient on this
  type with the selected place's quotient using integrality at every
  other place. The inspected `UnitaryContactWeight.lean` normalizes
  **prime** weights and supplies no local coset measure.
* Instantiate the slots, eligible ranges, chosen places and `ξ`, prove
  the maximum bound and the separation used for later blocks. For the
  reciprocal grid route also prove the weight identification and its
  stronger disjointness. The finite excluded set `S` in
  `UnitaryMarkWindows` differs from the paper's set of split primes.
* For #49–#50 and #56–#59, identify the raw slots with the arithmetic
  list in `Replay.Arithmetic.Data`. Supply the excluded-support test,
  coset action, reductions and depth kernel condition. Match
  `n_b = ∏_{slots} p^e` with depth `e * count(p)` at each prime, retaining
  multiplicities even on collision outcomes. Verify `log n_b ≤ U_b`,
  the reduction bound `m^(N²)` and the list bound (30.2). The new law
  supplies no insertion frames, passive accuracy or record comparison
  for those concrete data.

## Verification and review

The iPad prerequisites were #49 `a055b92`, #50 `4823617`, #56 `c4738c7`,
#57 `0eb0a0a`, #58 `2e54835` and #59 `9ed6e0a`. Arithmetic was inspected
at `ae1c3723f934a9f68dfd34af60d0764fbb0947bb`. Bootstrap supplied
`EntropyPrimeWindowLaw` and missing imports at
`20a66cc2827e45b89990a9f23a050fb3e161d856`. All 201 dependency sources
and the project pins were unchanged at `2872ed47892783b7774089ff5b2b6d8394235507`.
The check used a scratch directory with those dependency sources,
including the #59 check, and required every overlapping iPad source to
match byte for byte. This branch alone lacks some bootstrap imports.

* Lean 4.19.0 (`6caaee842e94`) matched `lean-toolchain`. Mathlib HEAD
  matched the manifest revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
  All 6,641 uploaded archive names matched the cache hashes recomputed
  from the pinned sources. Offline `lake exe cache unpack` succeeded.
* The 201 modules compiled individually with `lean -j2 -o` under
  `lake env`. With that directory on `LEAN_PATH`,
  `lake env lean Manin/EntropyActualBlockLaw.lean` passed. A second
  compile to a scratch object and an importing Lean file with `#check`
  and `#print axioms` for all 23 theorems passed. The only reported
  axioms were `propext`, `Classical.choice` and `Quot.sound`.
* `python3 check.py --plan` stopped at the shared import check.
  Twelve iPad modules including this one are outside the library import
  closure here. Shared imports, register and library audit are reserved
  for bootstrap integration. No full project build was run.
* Two separate reviewers checked the draft in parallel. One compared
  the v1 passages with the contact and slot hypotheses. The other
  checked the Lean interfaces against the pinned prime and sample
  modules. Their scope warnings about relative compactness, separated
  grids and the missing concrete instance are reflected above.
