# The separated leading sum of §8

`Reduction.Separated`, `MixedReduction.Separated` and `RankSeparated` are the
one premise of §§6-9 and §21 that the manuscript proves itself: the finite sum
of stationary terms is bounded by the lattice estimate of §§3 and 7. This note
records the route now in place.

## What was already proved

* `SaddleMellin.separation`, `main_split`, `cost_transfer` and
  `uniform_bound` — the Mellin separation of the two saddle weights
  (§8, after `lem:saddle`): the weights become a double integral with a
  common density, and the factorization-dependent factors are the powers
  `(A/B)^{(s-t)/2}` and `(D/c)^{(s+t)/2}`.
* `SaddleMellin.square_transfer` — the dual sum of the square moment is
  reduced, at the cost of one Mellin norm `constant * (1+log log K)^2`, to a
  bound for the *contracted* finite sum `contract K i j v f g` with arbitrary
  bounded coefficients `f` on `(|a|,|b|)` and `g` on `(c,d)`.
* `Scaled.lemma_7_1` — the finite separation of the Poisson coefficient with
  at most `4096 * 4^⌈4^(1/ε)⌉ * g * q^ε` pieces.
* `Scaled.reindex` — the candidate triples are reindexed by a divisor `g` of
  the common period, a sign, and a row `((A,B),(C,L),v)` of `domain (Q/g) N`;
  off that image the coefficient vanishes (`Scaled.covered`).
* `MobiusBox.equation_8_1` — the Möbius insertion for `(B,C)=1`, the change of
  variables `B=eB'`, `C=eC'`, `v=ew` and the grouping of the two
  factorizations into `x'=AB'`, `y'=C'L`, giving the grouped lattice weight.
* `MobiusBox.dual_bound` — the dyadic decomposition, the transposition to
  `U ≤ V`, `Lattice.lemma_7_1` on each box, and the summation over `u` and `e`,
  at cost `boxCount K * price K C T l R 1 1 / g * Z^2`.
* `Scaled.atom_bound` — all of the above at one divisor and one sign, with the
  factorization loss `B*g` paid by the `1/g` of the scaled kernel.

## What this commit adds

* `Scaled.total_bound` — the sum over the `tau Q` divisors and the two signs:
  for arbitrary bounded `f`, `h` and any dual weight `γ` with
  `‖γ u v‖ ≤ 8π/(u√v)`,

      ‖∑_{u ∈ indices R} ∑_{v ∈ indices (R/u)} ∑_{t ∈ candidates (Q²v)}
         coefficient i j v t * summand K i j f h γ u v t‖ ≤ bill K C T l R B.

* `Scaled.contract_eq_sum` — that sum is `γ u v * SaddleMellin.contract`, so
  `total_bound` is exactly the hypothesis of `square_transfer`.
* `Scaled.dual_estimate` — combining the two: for an instance `J` in the
  range (2.1),

      |∑_u ∑_v β(uv) * entry u v (κ u) ω (main J J (K J) i j u v)|
        ≤ constant * (1+log log (K J))^2 * bill (K J) C T q R B.

* `Scaled.factors` — `Factors (individual (Gauss.data D)) (individual (Gauss.data D)) B`
  with `B = 4096 * 4^⌈4^(1/ε)⌉ * q^ε`, obtained from `Scaled.lemma_7_1` by the
  reindexing of signed coordinates (`signed_mul`, `signed_coprime`). This was
  the last hypothesis of `atom_bound` with no proof attached.

## What this completes

`Reduction.logs_small` absorbs `(1+log log K)^2 (1+log K/log 2)^2 √(log 2K)`,
and any constant, into `K^(ε/2)`; `Reduction.bill_small` then compares the bill
with `Aggregate.scale K q R = K^(-1/3) q^(2/3) √R`. Since
`price K C T l R 1 1` carries `K^(1/6) √(log 2K) l^(2/3) √R` and the Mellin
norm carries `(2π(K-1))^(-1/2)`, the weight enters only as
`K^(1/6-1/2) = K^(-1/3)`; the divisor bound `T = D K^(ε/7)` enters cubed and
the separation cost `B = B₀ q^(ε/7)` once, and `q^(ε/7) ≤ K^(ε/14)` because
`q² R ≤ K^(1-η)`, so the total loss is exactly `K^(ε/2) · K^(ε/2) = K^ε`.

`Aggregate.weighted_bound_of_leading` replaces the `split`, `count`, `moduli`
and `boxes` fields of `Aggregate.Estimates` by a direct bound on the leading
functional, keeping the diagonal and saddle summations unchanged, so the
packet representation of `Aggregate` is never instantiated.

`Reduction.equation_2_1_free` assembles these with `Reduction.diagonal_estimate`
and `Reduction.remainder_estimate_of_expansion`, and
`StationaryPhase.equation_2_1_free` states (2.1) for the square moment with no
internal obligation: its only hypotheses are `SquareTrace.External`,
`Active.Fourier` and `Cost.DivisorBound`.

## What remains

The same route has to be run twice more.

* §9 (`MixedReduction.Separated`) needs a mixed form of
  `SaddleMellin.square_transfer` — `uniform_bound` is already stated for two
  instances and a common period — and, more substantially, `Factors` for the
  two lifted periods `firstPeriod P` and `secondPeriod P`, which
  `Scaled.lemma_7_1` supplies only for `individual (Gauss.data D)`. The scalar
  `w` of `Factors` was put there for exactly this fixed-period expansion.
* §21 (`RankSeparated`) needs the separation for the differentiated stationary
  terms `StationWeight.Rank.rankMain`, that is the Mellin separation of the two
  differentiated weights in place of `SaddleMellin.separation`.
