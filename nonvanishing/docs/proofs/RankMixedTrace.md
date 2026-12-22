# The differentiated mixed trace of §21.1

> **Historical note.** The December 22 manuscript numbers the moment statement [Proposition 21.2](../Claims.md#item-21-2). The [final proof](../../QuadraticTwists/ZZPolynomialProfiles.lean#L68) supplies the mixed trace via `mixed_all_free`.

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

### The diagonal: the contour move and the shifted line

The inner series of the finite model is evaluated by the manuscript on
the line of real part two and then moved to a fixed left line, the main
term being the residue at the origin.  That move is now in place.

* [RankDiagonalKernel](../../QuadraticTwists/RankDiagonalKernel.lean):
  `even_shifted` rewrites the differentiated kernel divided by `(Tz)^(b+1)`
  as the even kernel of the truncated numerator at order `j+b+1`, and
  `line_eq` identifies the summand of the diagonal on the line of real
  part two with a Gaussian line integral whose numerator `dnumerator`
  carries the archimedean factor, the divisor `u^(-z)` and the Laurent
  tower of the stripped zeta function at `Tz`.
* [RankStripGrowth](../../QuadraticTwists/RankStripGrowth.lean):
  polynomial growth on a strip is closed under sums and products and,
  by the Cauchy estimate on unit circles, passes to the derivative on a
  strip one unit narrower; `lift_growth` carries it to the whole Laurent
  tower, losing a unit of width per differentiation.
* [RankDiagonalGrowth](../../QuadraticTwists/RankDiagonalGrowth.lean) and
  [RankNumeratorStrip](../../QuadraticTwists/RankNumeratorStrip.lean):
  the archimedean factor and the divisor are bounded on every strip
  inside the half plane where the Gamma factor is regular, the stripped
  zeta function grows polynomially there by `normalized` and the premise
  `ZetaGrowth`, and `diagonal_shift` is the contour move itself: for
  `a < 0` inside that half plane the integral on the line of real part
  two is the integral on the line of real part `a` plus the Taylor sum
  of the numerator against the coefficients of the truncated numerator.
* [RankLiftBound](../../QuadraticTwists/RankLiftBound.lean) repeats the
  three steps of the tower with the constant and the degree carried
  along: `deriv_bound` is the Cauchy estimate with its constant,
  `bound_id_mul` and `bound_deg` the two bookkeeping steps, and
  `lift_bound` the tower, costing the explicit factor `ladder d b`.  The
  estimate on the shifted line has to be uniform over the family, so the
  existential form of `growthOn` is not enough there.
* [RankScaledTower](../../QuadraticTwists/RankScaledTower.lean) changes
  to the variable of the manuscript.  The tower is linear
  (`lift_const_mul`) and commutes with a scaling of its argument
  (`lift_scale`), so the tower of `Z_q` at `Tz` is the tower in `z` of
  `tower q T z = c_Q·Z_q(Tz)`, which away from the origin is
  `z·ζ(1+z)·∏_{p∣q}(1-p^(-1-z))` by `normalized` -- with no `T` left at
  all.  `tower_bound` is therefore uniform in the tilt, and the
  conductor enters only through the power that the coarse bound of §5 on
  the removed Euler factors already isolated; `lift_tower_bound` is the
  same statement for the whole tower on a strip to the left of the
  origin, where the pole of the zeta function is not met.
* [RankDiagonalLeft](../../QuadraticTwists/RankDiagonalLeft.lean) is the
  estimate on the shifted line, the analogue of `DiagonalMellin.negative`
  of §5.  `factor_divisor` puts the divisor back inside the archimedean
  factor and `numerator_tower` writes the numerator as that factor
  against `T` times the tower in the variable of the manuscript.  On the
  line of real part `-m` the modifier is bounded by `DiffTrace.cap j`
  (`kernel_cap`: the extra `(Tz)^(b+1)` is at least one there), the
  Gaussian absorbs the polynomial growth of the tower through
  `product_bound` and `polynomial_bound`, and `negative_envelope` turns
  the archimedean factor into `(u/(Kq))^m`.  The power `q^(m+b)` of the
  tower cancels against it, so `diagonal_left` reads

      ‖gaussianLine (j+b+1) (truncated T j b) (-m) (dnumerator J b u)‖
        ≤ C·T·q^b·(u/K)^m

  with `C` depending only on `j`, `b`, `m` and the premise, for every
  instance with `b < m` and `4m ≤ K`.  This is the manuscript's claim
  that on `Re s = -C` the cost of differentiating the finite factor is
  "absorbed by `(u/K)^C` and the Gaussian": the fixed powers of the
  conductor and of `T = log(Kq)` that are left over are absorbed by one
  more unit of the shift on the range `q^2 R ≤ K^(1-η)` of `Fits`.
* [RankResidueModel](../../QuadraticTwists/RankResidueModel.lean)
  identifies the residue the contour move leaves with the coefficient
  that the product action of the manuscript uses.  In the variable
  `z = Ts` of the model the archimedean factor is `arch` itself
  (`arch_factor`), the divisor is `twistExp (log u/T)`, and the tower is
  the tower of the stripped zeta function, so the numerator is
  `T·c_Q·model(Tz)` with
  `model = (arch · twistExp) · lift (stripped q T) b`
  (`dnumerator_model`), whence `coeff_dnumerator` by the rescaling of
  Taylor coefficients.  The coefficients of the truncated exponential
  against the Gaussian are the even coefficients `wave` of the Gaussian
  head, `gaussianCoeff (truncated T j b) n = (j!/T^(j+b+1))·T^(2n)·wave T j (2n)`
  (`gauss_wave`), and the Taylor sum folds into one coefficient of a
  product: `residue_model` is

      Σ_n gaussianCoeff (truncated T j b) n · coeff (dnumerator J b u) (j+b+1-2n)
        = j!·c_Q·T·coeff (numeratorD K T q j b · twistExp (log u/T)) (j+b+1),

  the first factor of the `b`-summand of `double_eq`.  The powers of the
  tilt cancel exactly, as they must: the manuscript's residue is taken
  in `z = Ts` and divided by `c_q T`.
* [RankDiagonalValue](../../QuadraticTwists/RankDiagonalValue.lean)
  joins the three steps.  For a single monomial of the second statistic
  the inner series of the diagonal is the residue of the model up to an
  arbitrary power:

      |Σ_{(i,q)=1} V_j(ui)(log i/T)^b/i − value J j b u|
        ≤ C·T·q^b·(u/K)^m        (0 < u, 1 ≤ T, 4m ≤ K, b < m),

  with `value J j b u` the real part of
  `j!·c_Q·T·coeff (numeratorD K T q j b · twistExp (log u/T)) (j+b+1)`.
  That coefficient is real (`value_cast`), because every coefficient in
  it is a Taylor coefficient of a function real on a right interval, and
  `cQ q.primeFactors = c_q` (`cQ_eq_cq`) reconciles the two
  normalizations of the constant of the mollifier.  This is the §21.1
  analogue of `DiagonalMellin.uniform`.
* [RankDiagonalInner](../../QuadraticTwists/RankDiagonalInner.lean)
  recombines the monomials.  The residue polynomial of the second
  statistic is a polynomial in the tilted logarithm of the summation
  variable (`residue_split`, from `B_split`), so the summand of the
  inner series with that polynomial in place of the second weight is a
  finite combination of the monomial summands (`inner_split`).  Summing
  the residues of the model against the coefficients of the polynomial
  is exactly the pairing of the two residues (`value_pairing`, from
  `double_eq`), and `inner_value` is

      |Σ_{(i,q)=1} V_j(ui)B_k(vi)/i − c_q·T·D_{j,k}(log u/T, log v/T)|
        ≤ C·(Σ_{b≤k} |w_b|·q^b)·T·(u/K)^m,

  where `D_{j,k} = eval j k (actual K T q j k) power` is the manuscript's
  product action and `w_b = wcoeff J k b (log v/T)` are the coefficients
  of the residue polynomial, bounded by the jets of the archimedean
  factor.  What remains on the diagonal is the passage from `B_k` back
  to the weight `V_k`, which is the zero frequency of the dual sum
  rather than an approximation.
* [RankEulerZero](../../QuadraticTwists/RankEulerZero.lean)
  replaces the residue polynomial of the second statistic by the second
  weight.  The difference is not an approximation: it is the zero
  frequency of the dual sum, whose integrand is
  `G J j k u v x = V_j(ux)(B_k(vx) − V_k(vx))/x`
  (`RankKernel.G`).  The module is the §21.1 analogue of
  [EulerZero](EulerZero.md), with the two contour shifts of the
  differentiated weight in place of those of the smooth weight:

  - `iter_diff` makes every iterated logarithmic derivative of a
    differentiated weight differentiable, since each is the real part of
    a vertical integral in the logarithm (`DiffTrace.iter_vertical`),
    and `complement` identifies `V_k − B_k` with the weight on the line
    of real part −1 (`DiffTrace.move_line`), so the second factor has
    differentiable iterates too.
  - `LR` bounds the two factors: `|E^i V_j(ux)| ≤ C·min(S_u/x,(S_u/x)²)`
    from `V_high` at `m = 1, 2`, and
    `|E^i (B_k−V_k)(vx)| ≤ C·min((x/S_v)^d, x/S_v)` from `V_low` at
    `m = d, 1`, where `S_u = Kq/u` is the scale of §5.  Unlike the first
    moment the second factor is not bounded at infinity, because the
    residue polynomial grows; the linear bound in the scaled variable
    replaces the bound by one, and the price is the single factor
    `S_u/S_v = v/u` in the conclusion.
  - `jet_bound`, `major_zero` and `major_top` carry those bounds through
    the jets of the product, and `edge` gives the boundary vanishing
    that Euler–Maclaurin needs.  `bounds` is the L¹ estimate
    `∫|G^(j)| ≤ C(v/u)(v/(Kq))^j` with `d = j+2`.
  - `coprime_error` then sums over the residues prime to the conductor,
    with the premise `EulerZero.EulerMaclaurin` and the generic
    `residue_sum` of §5:

        |Σ_{(m,q)=1} G(m) − c_q ∫_0^∞ G(x)dx| ≤ C·(v/u)·(v/K)^j

    for every j ≥ 2 and K ≥ 4(j+2), uniformly in the instance and in the
    two positive reals u and v.  The loss `v/u` is at most `K`, so any
    power of `v/K` survives it.
* [RankDiagonalWeight](../../QuadraticTwists/RankDiagonalWeight.lean)
  combines the two.  The summand of the inner series with both weights
  differs from the summand with the residue polynomial by exactly the
  zero frequency (`inner_sub`), so `inner_weight` is

      |Σ_{(i,q)=1} V_j(ui)V_k(vi)/i
         − (c_q·T·D_{j,k}(log u/T, log v/T) − c_q ∫_0^∞ G)|
        ≤ C·(Σ_{b≤k}|w_b|q^b)·T·(u/K)^N + C·(v/u)·(v/K)^N

  for every N ≥ 2 with k < N and K ≥ 4(N+2).  The integral of the zero
  frequency is carried explicitly: it is the term that the zero
  frequency of the dual sum of §21.1 cancels, and it is not an error.

* [RankWeightData](../../QuadraticTwists/RankWeightData.lean)
  isolates the record `RankFirst.Data` for the differentiated weight,
  which `RankFirst.uniform` built inside its own proof, and makes it
  monotone in its constant (`mono`), so that the two orders of the
  mixed statistics can be put on one common constant (`data_pair`).
  The sign of the functional equation must match the parity of the
  order; both orders of §21.1 lie in `Rank.indices n`, which is one
  parity class, so a single hypothesis on the sign serves both.
* [RankDiagonalPairs](../../QuadraticTwists/RankDiagonalPairs.lean)
  sums the inner series over the divisor pairs of `r`.  `inner_eq`
  identifies the manuscript's summand, indexed by the residues prime to
  the conductor, with the summand indexed by the units of `ZMod q`, and
  `diagonal_pairs` gives

      |4 α(r) Σ_{uv=r} Σ_{(i,q)=1} V_j(ui)V_k(vi)/i
          − (mixedDiagonal − 4 α(r) c_q Σ_{uv=r} ∫_0^∞ G)|
        ≤ 4 Σ_{uv=r} (the errors of inner_weight),

  since |α(r)| ≤ 1.  The integrals of the zero frequencies are still
  carried: they are cancelled by the dual sum, not estimated.


* [RankMixedSplit](../../QuadraticTwists/RankMixedSplit.lean) puts the
  split and the evaluation together.  `mixed_split` is

      |tracePair − mixedDiagonal + 4 α(r) c_q Σ_{uv=r} ∫_0^∞ G
          − Σ'_{m,n} coeffV(m) coeffW(n) offWeight(r,m,n)|
        ≤ 4 Σ_{uv=r} (the errors of inner_weight),

  under the Hecke premise and the two data records, for `1 ≤ r ≤ K`.
  What is left of §21.1 is the off-diagonal series and the zero
  frequency of its dual, which cancels the sum of integrals carried here.


* [RankComplement](../../QuadraticTwists/RankComplement.lean) is the
  §21.1 analogue of [Complement](Complement.md).  For `K > 4`, `T ≥ 1`
  and every real `r > 0`,

      ∫_0^∞ V_j(y) J_ν(4π√(ry)/q) dy/√y
        = (-1)^j (q/(2π√r)) (B_j(r) - V_j(r)),

  with the same classical input `Complement.DLMF` and the Gaussian
  residue rule `DiffTrace.GaussianShift`.  Two things differ from §5.
  The shift from the line of real part two to the line of real part
  minus two passes a pole of order `j+1`, so the residue is the
  polynomial `DiffTrace.B` and not the constant one; and the pole factor
  satisfies `modifier(-z) = (-1)^j modifier(z)`, so the reflected line
  carries that sign.  The Bessel estimates of §5 (`bessel_absolute`,
  `bessel_integral`) and the substitution lemma are reused verbatim,
  since they do not involve the weight; `absolute` gives the
  integrability of the `y` integrand with no transform identity.


* [RankZeroFrequency](../../QuadraticTwists/RankZeroFrequency.lean) is
  the cancellation.  The inner integral of `RankKernel.I₀` is the
  complement above, so

      I₀(u,v) = (-1)^l (q/(2π√v)) ∫_0^∞ G(u,v,x) dx   (`zero_integral`),

  and with the complete sum at the modulus of the twist
  (`Poisson.square_zero`) one divisor pair of the zero frequency is

      4 χ(u)/√u · 2π(-1)^k · P_q(v,0,0) · I₀(u,v)
        = 4 χ(uv)/√(uv) · c_q · ((-1)^l ∫_0^∞ G(u,v,x) dx)

  (`contribution`), summed over the divisor pairs in `zero_frequency`.
  The term that the diagonal carries is therefore the zero frequency of
  the dual sum, with the sign of the second pole factor.


* [RankTraceDivisors](../../QuadraticTwists/RankTraceDivisors.lean)
  repeats the §5 passage of [Transform](../../QuadraticTwists/Transform.lean) for the two
  differentiated weights.  `zero_term` writes the zero frequency of one
  divisor pair in the trace's own normalization, `one_divisor` is

      4 α(u) · modTrace(u,v) = part(u,v) + 4 α(uv) c_q (-1)^(j+l) ∫_0^∞ G,

  and `all_divisors` sums it over the divisors of the trace index:
  `total = oscillation + zero`.  The sign hypothesis is
  `sign J.F J.D = (-1)^j`, the one the differentiated functional
  equation of order `j` needs; the zero term carries `(-1)^(j+l)`, which
  is one for the two orders of `Rank.indices n`.


* [RankSecondStart](../../QuadraticTwists/RankSecondStart.lean) and
  [RankOffLimit](../../QuadraticTwists/RankOffLimit.lean) repeat the §5
  window of [SecondStart](../../QuadraticTwists/SecondStart.lean) and
  [OffSeries](OffSeries.md) for the two differentiated weights.
  `insert` is Hecke multiplication of the eigenvalue at the trace index
  against the partial sums of the first weight, `finite` is the window

      mean(λ_r · partial_j · partial_l) = block,

  `split_trace` splits the window into `diag` and `offSum`, and `window`
  lets the window exhaust the pair trace.  `reordered`, `box_limit` and
  `limit` carry `offSum` to `RankTraceDivisors.total`, `diagonal_limit`
  carries `diag` to the inner series of `innerV`, and `exact_split` is

      tracePair = 4 α(r) Σ_{u|r} Σ_i innerV(u, r/u, i) + total.

  With `all_divisors`, `trace_split` is the same identity with `total`
  replaced by the zero term and the oscillation over the nonzero
  frequencies.  The window route reaches the form the Poisson machinery
  consumes; `RankMixedSplit.mixed_split` is the same decomposition in
  the pair indices of the approximate functional equations, which the
  diagonal estimates use.


* [RankUniform](../../QuadraticTwists/RankUniform.lean) gives the
  envelope the tail estimates of §§6-7 need, with a constant that
  precedes the instance.  `RankJetBound.B_bound` bounds the residue
  polynomial for one instance through compactness; here the uniform
  Stirling formula of `StirlingRatio` bounds the archimedean factor on
  the half disc by an absolute constant (`arch_norm`), Cauchy's estimate
  bounds its jets geometrically with that constant (`jet_arch`), and the
  residue polynomial follows (`B_uniform`).  `V_near_uniform` and
  `V_mid_uniform` then bound the differentiated weight near the origin
  and in the middle range, and `decay_uniform` assembles

      |V_j(x)| ≤ C x^(-1/T) (1 + x/(Kq))^(-(M+2))     for all x > 0,

  the §21 form of `DyadicTail.Decay`.  The extra factor `x^(-1/T)` is
  what the residue polynomial leaves at the origin; it is at most one
  beyond `x = 1`, so the lattice sums feel it not at all and the
  integrals over the quadrant only through an absolute constant.  No new
  premise is used.


* [RankEnvelope](../../QuadraticTwists/RankEnvelope.lean) carries the
  envelope into the kernel.  `envelope` is `DyadicTail.envelope` for the
  differentiated weight: an index at least one only helps, so

      |V_j(y x)| ≤ C x^(-1/T) · radial S x · (1 + x/S)^(-M)     (1 ≤ y),

  and `entry` is the pointwise bound of `DyadicTail.entry` for
  `RankKernel.F` inside a discarded window, with the extra factor
  `x^(-1/T) y^(-1/T)`.  The radial modulus of the Bessel factor and the
  gain of a discarded window are the §5 lemmas, which do not see the
  weight.


* [RankMild](../../QuadraticTwists/RankMild.lean) prices the small
  power.  `mild I x` is `x^(-1/T)` on the positive axis and zero
  elsewhere.  `mild_sum` shows the lattice does not feel it: at an index
  at least one the power is at most one, and the index zero contributes
  nothing, so the sums of §§6-7 keep their bound.  Over the quadrant
  `mild_integral` splits the axis at one: below it the radial profile is
  at most one and the power is integrable because `1/T ≤ 1/2`, above it
  the power is at most one and the profile integrates to the scale, so

      ∫ radial S · mild ≤ 2 + S ≤ 3 S        (1 ≤ S),

  and `mildProduct_integral` squares this: the profile of the quadrant
  with the power on each coordinate integrates to at most `9 S²`, the
  absolute factor the small power costs.


* [RankDyadicTail](../../QuadraticTwists/RankDyadicTail.lean) is the
  tail estimate of `DyadicTail` for the two differentiated weights.
  `Data` collects the hypotheses of one discarded window — the size of
  the weight, the tilt, the scale between `K q` and `K²`, the power
  `(1/2)^(K-3) ≤ K^(-R)`, and `Decay` for the two indices.
  `section_bound` telescopes the Bessel profile against the pointwise
  bound of `RankEnvelope.entry`, so the discarded mass of one point is
  at most `budget · mildProduct`.  `lattice` then applies the §5 counting
  unchanged, because `mildProduct ≤ product` at the lattice points, and
  `quadrant` integrates, where `mildProduct_integral` pays the absolute
  factor nine.


  `setup` then produces that data uniformly from `decay_uniform` and the
  elementary `exponential`, and `uniform` combines the lattice and the
  quadrant: for every exponent `A > 0` and every window width `ξ > 0`
  there are `C` and `K₀` with

      ∑ₖ ∑_{m,n} dropped ≤ C K^(-A)   and   ∑ₖ ∫ dropped ≤ C K^(-A)

  for every instance of weight at least `K₀` whose Mellin depth carries
  the exponent, every pair of divisors and every guarded weight.  This is
  the §21 form of `DyadicTail.uniform`.


* [RankBoxWindow](../../QuadraticTwists/RankBoxWindow.lean) and
  [RankDropBound](../../QuadraticTwists/RankDropBound.lean) carry the
  tail estimate to the dual packets.  `kept_sum` and `orig_remainder`
  subtract a finite window of boxes from the quadrant integral and from
  the lattice series, and `packet_remainder` combines them: what the
  window omits is exactly the kernel against the remainder of the
  partition of unity, in both places.  `lost_norm` then bounds the
  omitted packets by the lattice sum and the quadrant integral of
  `dropped`, since a Kloosterman sum and a twisted period are at most
  one in modulus, and `omitted` feeds in `RankDyadicTail.uniform`: for
  every exponent the omitted packets of every window satisfying the
  support criterion sum to at most `C K^(-R)`.


* [RankFiniteWindow](../../QuadraticTwists/RankFiniteWindow.lean) is
  the finite window.  `full` is the whole dual sum of one pair of
  divisors and `finiteSum` its window: the moduli below `κ K^ξ √(Q² v)`
  and, on each, the boxes the support criterion keeps.  `error_bound`
  identifies the difference with the omitted packets, `scale_limits`
  places the scale `K Q` between `K q` and `K²`, and `truncate` concludes
  from `omitted`: for every exponent the window loses at most `C K^(-R)`,
  with the constant preceding all weight, character, common period and
  insertion data.  The dyadic geometry is the §§6-7 construction, which
  does not see the weight.


  `window` is the window of the differentiated waves, `wave_truncate`
  the truncation of one pair of divisors, and `wave_total` the
  truncation of the whole oscillation: summing over the divisors of `r`
  costs the divisor count, which `Window.summed` absorbs into one extra
  power of the weight, so for every exponent

      ‖oscillation r - exterior (window) r‖ ≤ C K^(-R)

  whenever `q² r ≤ K`.  The differentiated oscillation of `trace_split`
  is therefore reduced, to any power of the weight, to a finite sum of
  dyadic boxes over a finite range of moduli.


* [RankLogCoordinates](../../QuadraticTwists/RankLogCoordinates.lean)
  puts the differentiated kernel in logarithmic coordinates.  `window`
  is the amplitude of one dyadic box — the box cutoff, the square-root
  Jacobian `exp((x+y)/2)` and the two differentiated weights — and
  `log_all` is the exact formula

      transform (c q) (cut F b) z
        = √(M N)/(2π) · integral (window) (angular v M N c) (step M · z₁)
            (step N · z₂) (order),

  the zero frequency included.  The change of variables, the angular
  integral and the Jacobian are the §§6-7 computation, which does not see
  the weight; only the amplitude changed.  `window_continuous` uses the
  smoothness of the differentiated weight on the positive axis, and
  `window_compact` its dyadic support.


* [RankResidueJet](../../QuadraticTwists/RankResidueJet.lean) bounds
  every jet of the residue polynomial.  Below the critical scale the
  differentiated weight is `B` plus a remainder the low line controls,
  and `B` is a polynomial of degree at most `j` in `log x / T`:
  `residue_deriv` differentiates it once,

      d/du residue (j+1) f u = -(j+1) · residue j f u,

  and `E_iter_poly` iterates in the multiplicative variable,

      E^[d] (poly f T j) x = (-1/T)^d · (j)_d · poly f T (j-d) x,

  so each Euler derivative lowers the degree and divides by the tilt; for
  `d > j` the jet vanishes.  With the uniform jet bound of the archimedean
  factor, `B_jets` concludes that for every order `d` there is one
  constant with

      |E^[d] B(x)| ≤ C exp(|log x|/T)

  for every instance of large enough weight and every positive `x`.  This
  is the bound the amplitude of §§6-7 needs below the critical scale.


* [RankWeightJet](../../QuadraticTwists/RankWeightJet.lean) carries that
  bound to the weight itself.  Above the critical scale the high line at
  the exponent one bounds every jet of the differentiated weight by an
  absolute constant.  Below it the weight is the remainder of the low
  line plus the residue polynomial; the remainder's jets carry the factor
  `x/(Kq) ≤ 1` and the polynomial's are mild.  Splitting the Euler
  derivatives over that sum is `E_iter_add`, which needs only smoothness
  on the positive axis: `E_smooth` shows the Euler operator preserves it,
  `remainder_smooth` reads the remainder off the vertical representation
  at the line `-1`, and `B_smooth` transports the smoothness of the
  polynomial along `poly_eq`.  The conclusion `V_jets` is that for every
  order `d` there are `C` and `K₀` with

      |E^[d] V(x)| ≤ C exp(|log x|/T)

  for every instance of weight at least `K₀` and every positive `x`, the
  constant absolute.


* [RankAmplitude](../../QuadraticTwists/RankAmplitude.lean) assembles the
  logarithmic amplitude of §21 in the shape the saddle analysis of §§6-7
  asks for: one sequence of constants bounding every directional
  derivative.  The jets of the differentiated weight are not bounded on
  the whole axis -- they grow like a small power -- so the §5 Leibniz
  bound no longer applies termwise.  `Jets.multiplied_support` repairs
  this: if one factor vanishes off a set, the whole Leibniz product may
  be estimated on that set alone, the product being zero elsewhere.  The
  cutoff of the dyadic box is that factor, and `Jets.cutoff_vanish` shows
  all its derivatives vanish off the logarithmic box, the supports of the
  derivatives being nested.  On the box the variable is `a e^x` with
  `|x| ≤ log 2`, so `Amp.W_bound` turns the mild bound of `V_jets` into
  the absolute constant `C_n exp(A + log 2)` as soon as the box satisfies

      |log a| ≤ A · T,

  which is where the small power `1/T` of the differentiated envelope
  pays for itself.  `amplitudes` concludes with one sequence `D₀` and one
  threshold `K₀` serving every instance, twist and box of that range.


* [RankFrequencyWindow](../../QuadraticTwists/RankFrequencyWindow.lean)
  presents the differentiated packets in the form the elimination of the
  nonstationary frequencies expects.  The elimination itself is generic
  in the amplitude data, so only the range of the boxes is new:
  `box_log` shows that a box the window keeps satisfies

      |log(u·M)| ≤ 4 log K ≤ 4·T,   |log N| ≤ 4·T,

  the upper bound from the window's own cutoff and the lower one from the
  modulus condition, which forces the product of the two scales to be
  large.  `represented` then feeds the amplitude of `RankAmplitude` and
  the logarithmic form of `RankLogCoordinates` into the angular
  representation, `frequency_tail` discards the nonstationary
  frequencies, and `summed` carries the bound across the divisors of the
  level, the restriction to `u ≤ K` being free because the exterior sum
  runs over divisors of a level below the weight.


* [RankTransitionBound](../../QuadraticTwists/RankTransitionBound.lean)
  and [RankInteriorWindow](../../QuadraticTwists/RankInteriorWindow.lean)
  carry the differentiated window through the transition region and down
  to the stationary candidates.  The radial integration by parts and the
  angular decay of §6 are generic in the amplitude, so only the radial
  test data has to be presented (`radial_amplitudes`), after which
  `radial_decay`, `l1` and `decay` follow the §6 argument verbatim and
  bound every oscillatory integral of the differentiated window up to the
  degenerate phase.  `exterior_packet` turns that into a bound for one
  packet, `finite_to_interior` and `exterior_tail` sum it over the
  polynomially many frequencies the window keeps, and `truncate` chains
  the three estimates -- discarded boxes, nonstationary frequencies,
  exterior modes -- into

      ‖full − interior‖ ≤ C·K^(−R)

  for every fixed R, uniformly in the instance, the period and the two
  divisor indices.


* [RankWindowJets](../../QuadraticTwists/RankWindowJets.lean),
  [RankAngular](../../QuadraticTwists/RankAngular.lean) and
  [RankCandidateSum](../../QuadraticTwists/RankCandidateSum.lean) prepare
  the saddle analysis.  The differentiated amplitude separates along the
  two logarithmic axes, so `window_jets` produces one array of constants
  bounding all its mixed derivatives, on boxes of bounded logarithmic
  size.  `transform_angular` repeats the passage to the angular variables
  for the differentiated kernel, which enters only through its Bessel
  factor and its two weights, and `regroup` collects the retained
  frequencies of the differentiated window by candidate triple, a purely
  combinatorial step.


* [RankSaddleGeometry](../../QuadraticTwists/RankSaddleGeometry.lean) and
  [RankProfileJets](../../QuadraticTwists/RankProfileJets.lean) set up the
  local saddle.  The geometry of a candidate — its frequencies, its
  curvature, its stationary point — carries no weight at all, so it is
  taken from §6 unchanged; only the normalized integral, the value at the
  saddle and the radial profile are differentiated.  `as_quadratic` puts
  the differentiated candidate integral in the quadratic coordinates of
  §6 and `local_of_estimates` turns a local Fourier datum into a piece of
  the candidate sum.  `profile_jets` then bounds every mixed derivative
  of the transformed profile by one array of constants.  Because the
  constants of the differentiated weight depend on the order and on the
  logarithmic size of the box, the parameters of a candidate carry the
  jet bounds themselves, and the conclusion is uniform over all
  candidates whose boxes have bounded logarithmic size.


* [RankCandidateDecay](../../QuadraticTwists/RankCandidateDecay.lean) and
  [RankCandidateTrace](../../QuadraticTwists/RankCandidateTrace.lean) dispose
  of the candidates whose discriminant is far from the critical size.  All
  three regimes are generic in the amplitude: the plane estimate needs the
  mixed derivatives of the window, the small and the large discriminant
  need its radial test data and its total mass, and §21.1 supplies each of
  them for the differentiated window.  `box_range` observes that a retained
  box of a candidate lies in the dyadic window, so its logarithmic size is
  at most four times the tilt, which is the hypothesis those estimates
  carry; `small_delta` and `large_delta` then give `K^{-5}` for every such
  box off the critical scale.


* [RankStationWeight](../../QuadraticTwists/RankStationWeight.lean) recovers
  the differentiated weights at the stationary point of a candidate.  The
  §6 recovery discards a candidate whose stationary point lies above the
  scale cutoff `K·Q·K^ξ/2`, and the same dichotomy serves here.  Above the
  cutoff `one_weight` runs the high line of `DiffTrace.V_high` at the
  exponent `m = ⌈A/ξ⌉+1`, which is admissible because `ell J = K J/2` and
  the threshold is `2m`; the ratio `K·q/x` is then at most `2/K^ξ`, so the
  weight is `O(K^{-A})`.  Below it `bounded` observes that the jets are
  mild, so an argument of logarithmic size `O(T)` gives a bound of
  absolute size.  `star_core` is the arithmetic behind that: for any
  candidate the two stationary scales lie between `1/K` and `K^3`, hence
  `point_log` bounds the logarithm of either by `4T`, since `log K ≤ T`.
  `uniform` combines the two and `partition`, `summed`, `pieces_bound` and
  `main_truncation` then mirror §6 verbatim -- the dyadic mass of §6
  carries no weight, so `mass`, `mass_bound` and `mass_eq` are reused.


* [RankExpansion](../../QuadraticTwists/RankExpansion.lean),
  [RankCandidateExpansion](../../QuadraticTwists/RankCandidateExpansion.lean),
  [RankActiveLocal](../../QuadraticTwists/RankActiveLocal.lean) and
  [RankStationaryPhase](../../QuadraticTwists/RankStationaryPhase.lean) assemble
  the differentiated analogue of Lemma 6.1.  The arithmetic of §6 -- the count
  of candidates, the divisor bound, the summation of the per-candidate
  allowance -- touches the two weights only through their value at the
  stationary point, so `Expansion` and `summed_remainder` are the §6
  statements with the differentiated pair in place of the Mellin pair, and
  the weight-free assembly of a candidate out of its retained boxes is reused
  as it stands.  `CandidateTrace.Rank.expansion` then collects the four
  obligations: the frequency truncation supplies the omitted part,
  `regroup` the grouping by candidate triples, `inactive` the boxes away
  from the critical discriminant, and `StationWeight.Rank.pieces_bound` the
  dyadic partition of the stationary weights.  `Active.Rank.local_data`
  discharges the local Fourier datum on every retained active box, the §6
  construction being generic in the radial profile and `RankProfileJets`
  supplying a smooth family of bounded jets for the differentiated one.
  `lemma_rank` is the conclusion: the differentiated window differs from
  the explicit signed sum over all candidate triples, with both
  differentiated weights at the stationary point, by
  `O(amp·K^{-3/2+ε}·Q²v)`.  Because `T J = log (K J · q)` by definition and
  `ell J = K J/2`, every auxiliary hypothesis on the tilt and on the weight
  parameter is a threshold on the weight alone.


* [RankEntry](../../QuadraticTwists/RankEntry.lean) normalizes one entry of
  the differentiated dual trace by its Hecke index.  That normalization is
  weight-free, so `entry_bound` is the §6 statement with the differentiated
  expansion.  `RankHyperbola` names the three objects of the dual trace --
  the oscillatory sum `raw`, its stationary model `rankMain`, and their
  difference -- and `RankReduction.expansion_at` discharges, from
  `StationaryPhase.Rank.expansion`, the hypothesis that §21.1 was to supply:
  each pair of divisors has a differentiated expansion over the retained
  dyadic pieces.  `remainder_estimate` is the consequence: every normalized
  entry of the residual saves `K^{-3/2+δ}·q²·√v/u`, which is the input the
  arithmetic summation of §7 asks for.


* [RankSplitDual](../../QuadraticTwists/RankSplitDual.lean) normalizes the
  split of `RankOffLimit.trace_split` by the Hecke index: `as_entry` reads one
  divisor pair of the oscillation as one entry, `split_index` writes the error
  at one index as a diagonal term plus the entries of its divisors, and
  `split_dual` is the summed form -- the dual sum of the differentiated error
  is a diagonal test sum, the residual of the stationary model, and the
  stationary model itself.

* [RankConstruction](../../QuadraticTwists/RankConstruction.lean) makes that
  split uniform in the instance.  `SplitInputs` collects the premises of
  §§5, 20 and 21.1 that it uses, and `split_uniform` discharges every
  remaining hypothesis from them and a threshold on the weight:
  `RankWeightData.data_pair` supplies both approximate functional equations,
  `RankDiagonalWeight.inner_weight` the summability of the inner series, and
  `StationaryPhase.Rank.tilt_large` the lower bound on the tilt.  What is left
  is named: `Packets` and `Separated` for the lattice counting of §8 applied
  to the differentiated stationary terms, and `DiagonalBound` for the
  evaluation of the differentiated diagonal.  `construct_of_expansion` shows
  that those two, with `remainder_estimate_of_expansion`, give
  `Aggregate.Estimates` for the differentiated error, and `equation_rank`
  concludes `weighted R (pairError J j l) ≤ C·K^(-1/3+ε)·q^(2/3)·√R`.


* [RankDiagonalBound](../../QuadraticTwists/RankDiagonalBound.lean) discharges
  the differentiated diagonal.  `wcoeff_sum` bounds the weight coefficients of
  the residue polynomial on the unit interval: `RankUniform.jet_arch` makes
  the jets of the archimedean factor geometric with an absolute constant, the
  coefficients of `exp(-v)` are at most one, and the logarithm of a divisor of
  the index is at most the tilt, so the whole coefficient sum is at most a
  constant times `q^l`.  `diagonal_estimate` then takes the power of
  `RankDiagonalPairs.diagonal_pairs` large enough against the second range:
  the main terms cancel -- the zero frequency of the dual sum is exactly the
  integral the diagonal leaves, since the sign `(-1)^(j+l)` is one on the
  common parity -- and the remaining error is at most `C/K`.  With
  `RankReduction.diagonal_bound` the obligation `DiagonalBound` is proved, and
  `equation_rank_of_inputs` leaves `Separated`, the lattice counting of §8,
  as the only obligation of §21.1 that is still open.


* [RankMixedBound](../../QuadraticTwists/RankMixedBound.lean) passes to the
  sequence.  `mixed_all` is the obligation `MixedTrace` of
  [SimpleZeroBridge](../../QuadraticTwists/SimpleZeroBridge.lean): the
  thresholds on the weight become eventual conditions along a sequence whose
  weight tends to infinity, the sign of the functional equation is the one
  assumed of the sequence, and `sign_index` shows that the orders of
  `Rank.indices n` share the parity of `n`, which is exactly what the
  cancellation of the zero frequency in `RankDiagonalBound` needs.  Its one
  remaining hypothesis is `RankSeparated`, the lattice counting of §8 for the
  differentiated stationary terms -- the §21 analogue of `Reduction.Separated`,
  which §§6-8 also carry as a standing internal obligation.


* [RankFinal](../../QuadraticTwists/RankFinal.lean) substitutes it.
  `rank_theorem` is Theorem 21.1 and `derivative_theorem` its rank-one
  application, with all four obligations of `SimpleZeroBridge` supplied: the
  two coefficient limits and the differentiated first trace were already
  discharged in `SimpleZeroResults`, and `MixedTrace` is now `mixed_all`.
  What they assume is the premises of §§5-8 and 20-21 together with
  `RankSeparated`.


## What remains

All three steps of that route are now carried out: the inner series is
evaluated (`RankDiagonalWeight.inner_weight`, `RankDiagonalPairs.diagonal_pairs`
and `RankDiagonalBound.diagonal_estimate`), the off-diagonal is bounded in
aggregate (`RankStationaryPhase.lemma_rank`, `RankEntry`, `RankSplitDual` and
`RankConstruction`), and the summation over the window gives `TraceBound` and
hence `MixedTrace J n` (`RankMixedBound.mixed_all`).

One obligation of §21.1 is still open, and it is named:

* `RankMixedBound.RankSeparated` -- the lattice counting of §8 for the
  differentiated stationary terms: for every pair of orders and every pair of
  exponents there is a finite expansion whose packets satisfy
  `Aggregate.BoxEstimates`.  This is the §21 analogue of
  `Reduction.Separated`, which §§6-8 carry as a standing internal obligation
  of their own (`StationaryPhase.equation_2_1`,
  `StationaryPhase.equation_2_4`).  It is therefore not specific to §21: the
  differentiated case is complete to exactly the standard of the sections it
  mirrors.

Nothing in this file is assumed: `pair_series` and `triple_hecke` are
proved from the Hecke input `SecondStart.Hecke` and the data interface
of the first moment.
