# The differentiated mixed trace of §21.1

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular
forms in a single weight*, §21.1, the second display in the proof of
Proposition 21.3: for the two differentiated statistics `A_R`, `A_S`,

    E_K[λ_f(r) A_R A_S] = 4 c_q T χ_D(r)/√r
      · Σ_{uv=r} D_{R,S,K}(log u/T, log v/T) + O(K^(-1/2+ε) q √r).

Summed with the harmonic weights over the Hecke indices of a window this
is the obligation `MixedTrace J n` of §21.1, that is `TraceBound J` for
`tracePair (J k) (derivativeStat J j k) (derivativeStat J i k) r -
mixedDiagonal (J k) j i r`.  It is the last of the four obligations of
§21.1 that is still open; `FirstTrace`, `FirstCoefficients` and
`MixedCoefficients` are discharged (see
[RankCoefficients](RankCoefficients.md)).

## What is proved here

[RankMixedAFE](../../QuadraticTwists/RankMixedAFE.lean) starts the
expansion, as the pair analogue of `RankFirst.first_series`.

* `tripleTrace J r m n` is the harmonic mean of the Hecke eigenvalue at
  the trace index against the two eigenvalues of the double series.
* `pair_series` proves that the mixed trace *is* that double series:
  given the two approximate functional equations of `RankFirst.Data`,
  the family `p ↦ coeffV V p.1 · coeffV W p.2 · tripleTrace J r p.1 p.2`
  has sum `tracePair J (value J j) (value J l) r`.  The two series are
  unconditionally, hence absolutely, summable, so the product family is
  summable and `HasSum.mul` applies.
* `triple_hecke` reduces an atom: by Hecke multiplication
  `tripleTrace J r m n = Σ_{b | m, b | n} trace J r (m/b · (n/b))`, the
  first-moment atoms at the reduced indices.

[RankMixedDiagonal](../../QuadraticTwists/RankMixedDiagonal.lean) isolates
the diagonal of that series.

* `pair_inj` and `pair_inj_all`: a diagonal representation `m = b·u`,
  `n = b·v` with `u·v = r` is unique.  Multiplying the two equations
  gives `b²r = b'²r`, so `b` is determined, and cancelling `b` determines
  `u` and `v`.
* `diagonal_mem`: a common divisor `b` of the two indices reduces them to
  the trace index exactly when the pair is `b` times a divisor pair of
  that index.
* `diagonal_subsingleton` and `diagonal_indicator`: the diagonal weight
  `diagWeight r m n`, the number of divisors of the first index that
  reduce the pair, is therefore an indicator.
* `diagonal_series`: against any pair of coefficient sequences whose
  first vanishes at zero, the diagonal weights sum to
  `Σ_{uv=r} Σ_b F(bu)·G(bv)` -- a sum over the divisor pairs of the
  trace index and one free variable, which is the shape of the
  manuscript's display.  The proof pushes each inner series forward along
  the injection `b ↦ (bu, bv)` and uses the uniqueness above to see that
  the finitely many images meet only at the origin, where the first
  coefficient vanishes.
* `triple_split`: each reduced atom is its diagonal indicator plus the
  first-moment off-diagonal term `off J r ·`.
* `diagonal_factor`: on a divisor pair the twist characters multiply to
  the one at the trace index, `α(u)·α(v) = α(r)`, so the diagonal carries
  the factor `4·α(r)` of the manuscript's display, that is
  `4 c_q χ_D(r)/√r` in its normalization.
* `pair_decomposition`: given the two approximate functional equations,
  the Hecke input, and the summability of the two parts, the mixed trace
  is

      4·α(r)·Σ_{uv=r} Σ_b α(b)²·V(bu)·W(bv)  +  (the off-diagonal series).

  The first summand is the finite model; the manuscript evaluates its
  inner series as `D_{R,S}(log u/T, log v/T)` and bounds the second in
  aggregate.
* `alpha_sq` and `inner_coprime`: the character is quadratic, so
  `α(b)² = 1/b` on the residues prime to the conductor and vanishes
  elsewhere.  The inner series of the finite model is therefore the
  manuscript's `Σ_{(b,q)=1} V(bu) W(bv)/b` exactly, and
  `pair_split_coprime` is the split in that form.
* `offWeight_le`, `off_summable` and `mixed_split`: each reduced atom has
  first-moment size and there are `τ(m)` of them, so the off-diagonal
  terms are bounded by `τ(m)·C·√(mn)` over the two squares of the weight
  bound.  The divisor bound of `Cost.divisorBound` costs an arbitrarily
  small power -- a quarter is taken -- and the square root costs a half,
  leaving the exponents `5/4` and `3/2`, both summable.  `mixed_split` is
  therefore the split of the mixed trace with no summability hypothesis
  left: on the range `1 ≤ r ≤ K` the two approximate functional equations
  and the Hecke relation give

      tracePair = 4·α(r)·Σ_{uv=r} Σ_{(b,q)=1} V(bu) W(bv)/b
                    + (a convergent off-diagonal series).
* `coeffV_le` and `diag_summable`: the twist bound and the weight bound
  of the data make the terms of the inner series decay like the fourth
  power of the free variable, so the diagonal series converges.
  `pair_split_off` is `pair_decomposition` with that hypothesis
  discharged, leaving the convergence of the off-diagonal series as the
  only one.

## What remains

The route of the manuscript, with the ingredients already in the
repository:

1. Evaluate the inner series `Σ_b α(b)²·V(bu)·W(bv)` of
   `pair_decomposition` with the two differentiated weights.  It is the
   manuscript's `Σ_{(m,q)=1} V_R(um) B_S(vm)/m` -- that reduction is now
   `inner_coprime` -- whose value is `D_{R,S}(log u/T, log v/T)`; summed over the divisor pairs this is the
   `DiffTrace.actual` form that `mixedDiagonal` uses.  The two
   convergence of both series is now proved (`diag_summable`,
   `off_summable`), so what is left for the finite model is only the
   evaluation itself.
2. Bound the off-diagonal in aggregate.  Unlike the first moment, no
   arbitrary power saving is available: the double series has length
   about `(Kq)^2`, so the double Poisson summation of §§6–7 is needed,
   with the differentiated weights.  The three §21 ingredients are
   already proved and are not yet wired in:
   [RankKernel](../../QuadraticTwists/RankKernel.lean) (the two
   differentiated weights in the double Poisson kernel),
   [RankDyadic](../../QuadraticTwists/RankDyadic.lean) (the
   logarithmically weighted discarded boxes) and
   [RankSaddle](../../QuadraticTwists/RankSaddle.lean) (the common
   density for the differentiated saddle weights).  The manuscript's own
   remark is that the modified weights have bounded derivatives on the
   retained boxes and arbitrary decay above the natural scale, so the
   aggregate estimate `Aggregate` applies to them as it does to the
   undifferentiated weights of (2.1) and (2.4).
3. Sum over the window with `Fits`, giving `TraceBound` and hence
   `MixedTrace J n`.

Nothing in this file is assumed: `pair_series` and `triple_hecke` are
proved from the Hecke input `SecondStart.Hecke` and the data interface
of the first moment.
