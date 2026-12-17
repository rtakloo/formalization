# Handover — §21 coefficient limits, 16 December 2026

## State of the repository

`main` is at **e8b95f6**. Audit: **600 modules, 4507 indexed public theorems, 7878 declarations scanned, transitive axiom union `Classical.choice, Quot.sound, propext`**. `tools/coverage.py` passes, including three new checks. `SHA256SUMS` verified over all 959 files. No `sorry`, no `admit`, no project axiom. The only external input reached by the new work is `PrimeEstimates`, already recorded in [External.md](../External.md); **no premise was added**.

Two commits were pushed in this session, both after a full `bash check.sh --record`:

- **7723e72** — the exact local splitting of the coefficient limits, and the zero Taylor coefficient of (21.4).
- **e8b95f6** — the first Taylor coefficient of (21.4), exactly.

Everything new lives in one file, `QuadraticTwists/SimpleZeroExpansion.lean` (21 theorems), documented in [RankCoefficients.md](../proofs/RankCoefficients.md). Verification records: `verification/RankCoefficients_2026-12-16_21-14-35_CST.lean` with `rank-coefficients.log`, and `verification/RankFirstCoefficient_2026-12-16_21-51-50_CST.lean` with `rank-first-coefficient.log`.

## What §21 still owes

`SimpleZeroResults.lean` discharges Theorem 21.1 and Proposition 21.2 from **three** obligations, stated in `SimpleZeroBridge.lean`. `FirstTrace` was already discharged by `first_all` through `RankFirst.first_bound`. The three are:

1. **`MixedTrace J n`** — the unmollified two-variable trace estimate. **Untouched.** It needs the differentiated double Poisson expansion, the Bessel identity at the zero frequency (manuscript: the exact integral of `V_S(y)J_{K-1}(4π√(vxy)/q)/√y`), Euler–Maclaurin on the diagonal, and the aggregate bound of `RankSaddle.lean`. This is the larger of the three.
2. **`FirstCoefficients δ`**, i.e. (21.4) — **orders 0 and 1 are now proved**, order ≥ 2 is open.
3. **`MixedCoefficients δ`**, i.e. (21.5) — **untouched**.

## Where (21.4) stands, precisely

`single_regroup` is an exact identity, valid for every shift, every profile and the empty prime set: the first generating function equals a double sum whose outer index is the set of primes taking the part of positive order in the shift and whose inner index is the common squarefree integer weighted by 1/φ. It is the manuscript's regrouping, and everything below is extraction from it.

- **Order 0.** `single_mass` evaluates at zero shift; `mass_eval` identifies the mass with `(commonAtoms B).eval g`; `first_coefficient_zero` concludes from `common_regular` and `Atoms.Regular.fixed` that it tends to ∫₀ᵃ g. Uniform in q ≤ M·K^δ, for every a > 0, δ ≥ 0, M > 0 and smooth g.
- **Order 1.** `single_first` is an exact formula, not an estimate: the first moment equals −(1/c_QT)·Σ_p l_p/(p−1) · Σ_{d ∋ p} weight(d/p)·profileOf(d), the outer sum collapsing to single primes because every divisor with two shifted primes carries two factors vanishing at zero shift (`gate_zero`, `gate_collapse`).

**The next step is the limit of `single_first`, and it is the step where the real analysis starts.** The two measures are already built and already proved regular: `primeAtoms` places mass l_p/(p−1) at l_p and `commonAtoms` places weight(d)·cut(d)/(c_QT) at log d/T, and `prime_regular` and `common_regular` in `RankQuadratureMeasures.lean` give uniform CDF convergence to Lebesgue measure on [0,a]. `Atoms.Regular.uniform` is already stated in exactly the form needed for the shifted family f x t = g(t+x), and ∫₀ᵃ∫₀ᵃ g(x+u) du dx = ∫₀ᵃ J a g because `Rank.Test a g` makes g vanish above some c < a. The target value is `DiffTrace.sourceTest a g 1 = −∫₀ᵃ J a g`.

Three estimates stand between `single_first` and that limit, and the manuscript bounds each:

- dropping the requirement that the shifted prime be coprime to the common index, at cost at most H_Q(X)/(p−1) in the d-sum, with Σ_{p≤X} l_p/(p(p−1)) ≪ 1/T;
- the cutoff shift between index(d) and index(d)·p inside `cut`;
- for order ≥ 2 only, dropping distinctness of the shifted primes, with Σ_{p≤X}(l_p/p)² ≪ T^{−2}, and the O(l_p/p²) part of the diagonal entry, of total size O(H_Q(X)/T).

The continuous side is finished already: `DiffTraceVolterra.lean` proves `exponential_eq` and `bivariate`, giving the operator exponential (1+sJ)(1+tJ) on each index, so once the discrete insertion sums are matched to `paths` the identification of the limit with ∫₀ᵃ(g+sh) is mechanical.

## Traps that cost time here

1. **`omit [X] in theorem` cannot follow a docstring.** The `unusedSectionVars` linter suggests that exact form, but a `/-- … -/` must sit immediately before the declaration. Scope the instance in the theorem's own binders instead (`theorem prod_split [DecidableEq ι] …`).
2. **`ring` sees `T I` and `T (boxAt I P a).J` as different atoms** even though they are definitionally equal. Insert `simp only [boxAt]` first.
3. **`congr 1` does not reliably strip a common denominator** from `A / c = B / c`; `refine congrArg (· / c) ?_` failed to unify as well. State the numerator identity as its own theorem (`first_numerator`) and rewrite with it.
4. **`rw` with a lemma whose implicit function arguments are `_` gets stuck on the `Decidable` instance** inside an `if`. Either give the arguments explicitly, or apply with `refine (lemma …).trans ?_` so the goal drives unification.
5. Everything in [HANDOVER_2026-12-16.md](../../../HANDOVER_2026-12-16.md) at the repository root still applies, in particular the macOS `cache` workaround, the PATH trap for background audits, and never running two `lake build` processes in one checkout.
