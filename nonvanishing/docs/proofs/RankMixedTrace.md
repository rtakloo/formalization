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

## What remains

The route of the manuscript, with the ingredients already in the
repository:

1. Evaluate the diagonal against the residue polynomials: the inner
   series `Σ_b F(bu)·G(bv)` of `diagonal_series`, with the two
   differentiated weights, is the manuscript's `Σ_{(m,q)=1} V_R(um)
   B_S(vm)/m`, whose value is the finite model `Σ_{uv=r} D_{R,S}`.  That
   is the `DiffTrace.actual` form `mixedDiagonal` uses.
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
