### §21.1 • The lattice counting for the differentiated terms

Source: R. Takloo-Bighash, *Quadratic twists of modular and Hilbert
modular forms in a single weight*, §21.1, read against §§6-8. Namespaces
`QuadraticTwists.SaddleMellin` (`gen_*`), `QuadraticTwists.SaddleMellin.Rank`,
`QuadraticTwists.Scaled.Rank` and `QuadraticTwists.Arithmetic.RankReduction`.

**What this replaces.** `RankConstruction.Separated j l η δ` asked for a
packet representation of the differentiated leading sum together with
box estimates, and `RankMixedBound.RankSeparated` asked for it at every
pair of orders and every pair of exponents. Nothing produced
`RankConstruction.Packets`, so Theorem 21.1 carried the premise. It is
now proved, by the route §§6-9 already use: the leading sum is bounded
directly and the packet representation is never built.

**The observation.** The differentiated profile of §21 is the smooth
profile of §6 against the same vertical line, times a bounded factor.
Precisely, `RankKernel.V J j x = DiffTrace.weighted J (T J) j 2 x` and
`DiffTrace.twisted I S j a d u t = modifier S j (line a t) * scaled I a d u t`,
where `scaled` is the §6 integrand. So the two developments differ by
the modifier alone.

* `DiffTrace.move_line`, under `GaussianShift`, moves the differentiated
  profile from the line `Re = 2` to any positive line; `Rank.V_eq` reads
  off the representation on the line `1/log K` of §6, and
  `Rank.vertical_real` says the vertical integral is real, as
  `SmoothMellin.moment_real` does in §6.
* The line is admissible: `Scaled.Rank.tilt_ge` gives `log (K J) ≤ T J`,
  because `T J = log (K J · q)` and the conductor is at least one, so
  `1/T J ≤ 1/log (K J)` and `DiffTrace.line_modifier` applies. The
  modifier is therefore bounded by `cap j` on the whole line.
* `Rank.separated_eq` factors the separated integrand as the modifier at
  each of the two lines times the §6 integrand, so `Rank.separation`
  follows from `SaddleMellin.separated_eq` with no new algebra.
* `Rank.common_mass` bounds the Mellin mass by `cap j · cap l` times the
  mass of §6. The orders are fixed before the constant is chosen, so
  these two caps are constants.

**The transfer.** `SaddleMellin.gen_uniform` is the chain
`main_split → cost_transfer → weighted_transfer → uniform_bound` of §6
with the density and the weights as parameters: it uses the density only
through integrability, mass, and the pointwise factorization. The
contracted finite sum, the clipped families and the insertion factor
carry no weight, so they are shared verbatim. `Scaled.Rank.transfer` is
the instance at the differentiated density, and `Scaled.Rank.main_bound`
adds `Scaled.contract_bound`, the lattice estimate of §8, and
`Scaled.absorb`, the cost absorption of §6 — both independent of the
weights — to reach `W · K^(-1/3+ε) · q^(2/3) · √R`.

**The assembly.** `RankReduction.rank_main` instantiates it at the twist's
own period with `Scaled.square_factors`, the separation of §7, exactly as
`DualFinal.square_main` does for §6. `equation_rank_free` then combines
the differentiated diagonal (`diagonal_bound`), the residual estimate
(`remainder_estimate_of_expansion`), the uniform split (`split_uniform`)
and that leading bound through `DualFinal.sum_bound`, giving
`RankConclusion` with no separation premise;
`equation_rank_of_inputs_free` supplies the expansion as well.
`mixed_all_free` carries it to the sequence, and `rank_theorem_free` and
`derivative_theorem_free` state Theorem 21.1 and its rank-one
application with the premises of §§5-8 and 20-21 and the Mellin contour
input of §§6-9, and no separation premise.

**What is not claimed.** The packet representation of
`RankConstruction.Packets` is still not built, and `Separated` and
`RankSeparated` are still unproved as stated; they are simply not used.
The weight of the two instances is the same on both sides here, as in
the square case of §6, so `Scaled.mixed_factors` is not needed.
