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
  vanish for m ≥ 2. So the whole content at order m ≥ 2 is that the
  coefficient tends to **zero**, which should be strictly easier than
  order one: no nested limit is needed, only that the m-fold prime sum
  Σ l_{p₁}···l_{p_m}/((p₁−1)···(p_m−1)) times the common mass stays
  bounded while the normalization T^{-m} wins [likely — the agent has
  not checked the exponent bookkeeping against (21.4)].

That last point is worth checking first: if it holds, orders two and
above are a single lemma, not m lemmas.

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
