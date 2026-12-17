# Handover, 16 December 2026, 23:40 CST

Written by the agent. Claims are rated [certain] when a Lean build or an
audit log supports them, [likely] when the agent has checked the
mathematics but not formalized it, [guessing] otherwise.

## State of the repository

`main` is at `5ed90f0`. The three commits of this session are

- `7723e72` exact splitting of the coefficient limits and the zero
  Taylor coefficient of (21.4);
- `e8b95f6` the first Taylor coefficient of (21.4), exactly;
- `a652b64` the prime-sum reduction of that coefficient;
- `5ed90f0` the order one coefficient limit of (21.4), proved.

The last recorded audit (at `5ed90f0`) reports 4552 indexed public
theorems, 7926 theorem declarations scanned, transitive axiom union
`{propext, Classical.choice, Quot.sound}`, `check.sh --record` exit 0 and
no `sorry` [certain]. `SHA256SUMS` verifies 965 files [certain]. The only
trust assumption beyond cited premises is still
`Exceptions.Ratio.Hadamard`; no premise was added this session [certain].

The manuscript `Quadratic_Twists_2026-12-13_18-02-00_CST.tex`, one level
above the repository and not committed, still hashes to
`0df8d62c4ac05a088b90b023aab2f1190eb265af470ef0161aa775663ab456d9`
[certain].

## What §21 owes

`SimpleZeroBridge.lean` states four obligations. Their state:

1. `FirstTrace` — discharged by `RankFirst.first_bound` [certain].
2. `FirstCoefficients δ` — the coefficient limits for the single
   generating function (21.4). Orders zero and one are proved
   (`first_coefficient_zero`, `first_coefficient_one`); orders two and
   above are open.
3. `MixedTrace` — untouched.
4. `MixedCoefficients δ` — the coefficient limits for the mixed
   generating function (21.5). Untouched.

`docs/proofs/RankCoefficients.md` records the route in full.

## Where the open work starts

### Orders two and above of (21.4)

`single_coeff B w m` relates `singleMoment B w m` to the m-th derivative
of `singleGenerating B w` at zero. The route of order one generalizes
but the combinatorics grow: differentiating the local product m times
distinguishes m primes, so

- `sum_flip` becomes an m-fold insertion. The cleanest form is likely an
  induction on m with `flipAt` applied to an m-element subset of the
  places, i.e. reindexing by `Finset B.Place` of card m rather than by a
  single place [likely].
- The correction splits not only over indices already divisible by one
  of the m primes but also over coincidences among the m primes. The
  diagonal terms are the ones the manuscript drops; they are bounded by
  the same Σ_p l_p/(p−1)² estimate that `share_tendsto` supplies
  [likely].
- The target value `DiffTrace.sourceTest a g m` for m ≥ 2 is
  `∫₀ᵃ (0^m g − m·0^(m−1) J a g) = 0`, because both `0^m` and `0^(m−1)`
  vanish for m ≥ 2 [certain]. So every coefficient of order two or more
  has limit **zero**.

  The agent first guessed that this makes those orders easy — a termwise
  bound on the m-fold prime sum — and then checked it. **That guess is
  wrong**, and the next agent should not spend time on it. The m-th
  derivative of one shifted factor `(1 − exp(−s·l_p))/(p−1)` at zero is
  `±l_p^m/(p−1)`, and

      Σ_{p ≤ X} (log p)^m / (p−1) ≈ (log X)^m / m = (aT)^m / m,

  so after the `T^{-m}` normalization the one-prime terms alone
  contribute about `a^m/m`, which does not vanish [likely]. The terms
  with two or more shifted primes contribute at the same order with the
  opposite sign: for m = 2 the one-prime terms give about `−a²/2` and
  the two-prime terms about `+a²`, and the vanishing of the coefficient
  is a genuine **cancellation** between them, not a size estimate
  [likely].

  This is the analytic content of (21.4): the limit of the generating
  function is affine in s. A workable route is therefore to prove the
  generating function identity itself — that
  `singleGenerating B (extension a g) s` converges to `∫₀ᵃ (g + s h)`
  with enough uniformity in s to pass to derivatives (convergence on a
  disc plus Cauchy estimates, or the exact combinatorial expansion of the
  full product summed against the squarefree measure) — rather than to
  attack each coefficient separately [likely].
  `DiffTrace.Operator.exponential_eq` is the matching continuous-side
  tool; the arithmetic side of that expansion has not been written.

### (21.5)

`MixedCoefficients` needs the two-variable analogue. `bivariate` in
`DiffTrace.Operator` already gives the `(1+sJ)(1+tJ)` structure; the
arithmetic side needs a `doubleGenerating` with two shifted local
factors, and the splitting is the same insertion argument applied twice.
Nothing has been written.

## Lean traps met this session

Added to the four in the 22:00 handover:

5. `Finset.sum_sub_distrib` will not match across `Atoms.eval`, whose
   sum is over `(commonAtoms B).ι` rather than over `Divisor B.Place`
   syntactically. Fix: a `rfl` lemma (`commonAtoms_eval`, `totalMass_eq`)
   that restates the evaluation as a sum over the explicit index type,
   then rewrite with it first.
6. `Finset.card_le_card_of_injOn` cannot infer `s` from a lambda
   hypothesis. State the whole inequality as a `have` with both finsets
   written out, then `refine`.
7. `prime_regular` carries `omit hp in`, so it takes
   `J P a E hd hm hw hq` — one argument fewer than `common_regular`.
   The error is an application type mismatch at `hp`.
8. `PrimeSum.c_bounds` gives only `0 ≤ B.c`, never positivity. Write the
   correction bounds so they need only `Bc_nonneg`; with `B.c = 0` every
   weight is zero and the bounds hold trivially.
9. `Rank.Test` gives no global sup bound on the test — g need not be
   bounded below on `(-∞,0)`. Use `test_bound`, which bounds it on
   `[0,∞)`, and check that every evaluation point is nonnegative.
10. A background `check.sh` launched as `( … ) &` inside the Bash tool is
   orphaned and killed; the log stops mid-build with no `exit=` line.
   Launch it with the tool's own background flag and no inner `&`.
11. BSD `xargs` has no `-a`. Use `xargs … < file`, and note that a
   failed `xargs` still truncates the redirect target — regenerate
   `SHA256SUMS` before trusting a count.

## Before each commit

Unchanged: `tools/index.py`, `PATH="$HOME/.elan/bin:$PATH" bash check.sh
--record`, `tools/coverage.py` with checks for the new endpoints,
`tools/index.py --check`, a dated `verification/*.lean` with its log,
`SHA256SUMS` regenerated from `git ls-files` excluding itself, and
`shasum -a 256 -c SHA256SUMS`.

## Addendum, 17 December 2026, 00:55 CST: the local factorization

`moment_tuples` is now proved, and the next step is mechanical rather
than exploratory. For a **fixed** tuple `t : Fin n → places`, let
`c_j = #{i : t i = j}`. Then

    ∏_i (if m (t i) then l_{t i} else 0) = ∏_j f_j (m j)

with `f_j true = l_j^{c_j}` and `f_j false = (if c_j = 0 then 1 else 0)`
— the tuple factor is local in the places, which is what makes the whole
sum factorize [certain].

`firstWeight B w m = Squarefree.coeff B.p (profileOf B w) m ·
alpha(ix m)² / (c·T)` and `coeff = applyTo (fun i => inv (p i))`, where
`applyTo A w m = Σ_d tensor A m d · w d` and
`tensor A m d = ∏ i, A i (m i) (d i)`. So

    Σ_m firstWeight(m) · ∏_j f_j (m j)
      = (1/(c·T)) · Σ_d profileOf(d) · [Σ_m tensor (inv ∘ p) m d · G m]

with `G m = alpha(ix m)² ∏_j f_j (m j)`, and the inner bracket is
`applyTo (fun i => transpose (inv (p i))) G d`, because
`tensor (transpose ∘ A) d m = tensor A m d` [certain]. `Squarefree.separable`
then turns it into `∏_i Σ_{b : Bool} inv (p i) b (d i) · (local factor at i)`.

Two inputs make `G` multiplicative:

- `alpha (ix B m)² = ∏ j, if m j then 1/B.p j else 1`. This should fall
  out of `single_product B 0 m univ` together with `z_zero`, since
  `partialNum B m univ = ix B m` [likely — check the last equality].
- the tuple factor above.

The local sums are then immediate from the table of `Squarefree.inv`
(`inv false false = 1`, `inv false true = 2/(p-1)`, `inv true false = 0`,
`inv true true = -p/(p-1)`):

- `c_j = 0`: the sum is the one `single_mass` already uses, and
  contributes `Squarefree.mass (p_j) (d_j)`;
- `c_j ≥ 1`: only `b = true` survives, and the factor is
  `-[d_j] · l_j^{c_j} / (p_j - 1)`, the `-1/(p-1)` already visible in
  `single_first`.

So, for each tuple t with support S,

    Σ_m firstWeight(m) ∏_i [t i | m] l_{t i}
      = (-1)^{|S|} (∏_{j ∈ S} l_j^{c_j}/(p_j-1))
        · (Σ_{d ⊇ S} weight(d ∖ S) profileOf(d)) / (c·T)

[likely]. With `moment_tuples` that is the exact n-th coefficient. The
n = 1 case is `single_first`, which can serve as the sanity check.

## Addendum, 17 December 2026, 01:55 CST: what is now proved

Everything the two addenda above describe as mechanical has been carried
out, and one claim in them was wrong.

Proved since: `localFactor_prod` collects the local factors;
`moment_exact` is the exact n-th Taylor coefficient of (21.4) for every n,
reached with no derivative anywhere in the chain; `flipSet`,
`sum_flipSet`, `prod_flipSet`, `index_flipSet`, `weight_flipSet`,
`log_index_flipSet` and `cut_flipSet_profile` generalize the order one
insertion argument, cutoff removal included, from one place to a set of
places. Commits `716ed09`, `61ef555`, `778311b`.

**Correction.** The first addendum said the prime measures of weight
`l_p^(m+1)/(p-1)` would need a regular family of their own, since
`Atoms.Regular` asks the counting function to converge to the identity
while theirs converges to `t^(m+1)/(m+1)`. That is unnecessary: those
measures are the measure of `primeAtoms` tested against `x^m f x`, so
`Atoms.Regular.fixed` gives the limit directly. `prime_power_limit`
proves Σ_p l_p^(m+1)/(p-1)·f(l_p) → ∫₀ᵃ t^m f for every m and every
smooth f [certain].

What remains for orders two and above, in order:

1. The analogue of `inner_shifted` for a general support: combine
   `sum_flipSet`, `weight_flipSet` and `cut_flipSet_profile` to turn the
   gated divisor sum of `moment_exact` into the common evaluation at the
   shifted argument Σ_{p ∈ S} l_p. At |S| = 1 this is `inner_shifted`,
   which is the template.
2. Grouping the tuple sum by the partition of `Fin n` that the tuple
   induces, so that each group has a fixed support size and fixed
   multiplicities.
3. The limit of each group, from `prime_power_limit` together with the
   nested evaluation of `nested_limit`, as an iterated integral of
   `Rank.J a g`.
4. The combinatorial cancellation, checked by hand at n = 2 in
   `docs/proofs/RankCoefficients.md`.

All of (21.5) — `MixedCoefficients` and `MixedTrace` — is untouched.
