# The shift with a pole of order j+1 (§21.1)

`DiffTrace.GaussianShift` was a premise: the contour shift for

    e^(s²) P(s²) F(s) / s^(j+1),      deg P ≤ j/2,

between the lines `Re = 2` and `Re = a`, where the residue at the origin
is the Taylor coefficient of order `j` of the numerator.  It is now the
theorem `DiffTrace.shift_holds`.  Nothing about the statement changed:
the hypotheses are differentiability and boundedness of `F` on the strip,
with no uniformity, and the right-hand side is the sum the manuscript
writes.

## The coefficient

The residue is the coefficient of `s^j` in
`P(s²) e^(s²) F(s)`, a product of three series, and Mathlib has no
Leibniz rule for `iteratedDeriv`.  [TaylorCoeff](../../QuadraticTwists/TaylorCoeff.lean)
therefore takes the coefficients as iterated difference quotients:
`Taylor.rem f k` is `dslope` applied `k` times at the origin and
`Taylor.coeff f k` its value there.  Three facts carry everything.

* `Taylor.peel`: `f z = ∑_{k<m} coeff f k · z^k + z^m · rem f m z`, an
  identity at every point with no hypothesis at all, because `dslope`
  is built to be the difference quotient extended across the origin.
* `Taylor.coeff_eq_of_expansion`: an expansion to order `m` whose
  remainder is continuous at the origin has the coefficients of `f`.
  The proof peels the constant term off by a limit along `𝓝[≠] 0` and
  divides by `z`.
* `Taylor.coeff_mul'`: the Cauchy product.  Multiplying two expansions
  and splitting the product of the two polynomial parts at order `m`
  — `prod_truncate`, which borrows `Polynomial.coeff_mul` — gives an
  expansion of `f·g`, and uniqueness identifies its coefficients.

`Taylor.coeff_eq_deriv` reconciles the definition with the statement:
`coeff f k = iteratedDeriv k f 0 / k!`.  Its only real ingredient is
`iteratedDeriv_id_mul`, Leibniz for the single factor `z`, proved by
induction on the open disc where `f` is holomorphic; with
`z · dslope f 0 z = f z - f 0` it shifts the order by one.

`DiffTrace.coeff_num` then reads the coefficient off: the even
substitution `coeff_comp_sq` puts the coefficients of `P(s²)e^(s²)` on
the even indices, `coeff_exp` supplies `1/m!`, and
`sum_even_weight` reindexes the Cauchy product as the sum over
`n ≤ j/2` of `gaussianCoeff p n · iteratedDeriv (j-2n) F 0/(j-2n)!`.

## The contour

With `num p j F s = P(s²) e^(s²) F(s)` the integrand of `gaussianLine`
is `num p j F s/(2π s^(j+1))` (`integrand_eq`), and `peel` splits it
into `j+1` explicit poles and a remainder (`integrand_split`):

    num s/(2π s^(j+1)) = ∑_{k ≤ j} (coeff_k/2π) · s^(k-j-1) + rem s/(2π).

Each piece is handled on the truncated rectangle of height `T`.

* The explicit poles integrate in closed form.  `line_zpow_deriv`
  differentiates `s^n` along the line, so `zpow_integral` evaluates
  `∫_{-T}^{T} (c+iy)^(-m) dy` for `m ≥ 2` as a difference of endpoint
  values, which `zpow_tendsto` sends to zero.  Only `k = j` survives,
  where `m = 1` and `pole_integral` of [ContourShift](ContourShift.md)
  gives `2 arctan (T/c)`, tending to `π` on the right line and to `-π`
  on the left.
* The remainder is differentiable across the whole strip
  (`rem_num_diff`): away from the origin because the numerator is, and
  at the origin because iterated `dslope` removes the singularity on a
  disc inside the strip.  Its horizontal integrals vanish
  (`rem_horizontal_tendsto`): on a horizontal side the integrand itself
  is at most a constant times `exp(-u²)/|u|`, since the even kernel
  never outgrows `s^j` (`evenKernel_big`), and each explicit pole is at
  most `1/|u|`.  Bounding the remainder through that decomposition is
  what keeps the estimate free of any polynomial-against-Gaussian
  asymptotics.
* The whole integrand is integrable on each line of the strip
  (`integrand_integrable`): there the even kernel is bounded
  (`evenKernel_bound`) and the Gaussian factor does the rest.

The remainder is *not* integrable over a whole line — it decays like
`1/|y|` — so its limit is not taken directly.  `truncated_split` shows
the truncated integral of the remainder to be the truncated integral of
the integrand less the explicit poles, and both of those converge, so it
converges too.  Cauchy-Goursat for the rectangle then forces the two
limits to agree, and the difference of the two lines is what the explicit
poles leave behind: `(coeff_j/2π)(π - (±π))`, which is `coeff_j` when
`a < 0` and `0` when `a > 0`.

## Polynomial growth

`DiffTrace.PolyShift`, the same statement with `stripGrowth a F` — that
is, `‖F z‖ ≤ C(1+‖z‖^d)` across the strip — in place of boundedness, is
what the §21.1 diagonal actually needs, because its integrand carries
the zeta factor.  `DiffTrace.polyshift_holds` proves it, and
`shift_of_poly` recovers the bounded case, so the whole contour argument
above is carried out once, under the weaker hypothesis.

Only two steps of the argument ever used the bound, and both are stated
pointwise so that the polynomial passes through them.  The size of `F`
at a point of the strip is converted into a function of the height alone
by `F_poly_pt`: the real part there is at most `M = max 2 |a|`, so
`‖z‖ ≤ (1+M)(1+|Im z|)` and `‖F z‖ ≤ C(1+(1+M)^d)·(1+|Im z|)^d`.

What is then needed of a polynomial against `exp(-t²)` is proved in
[PolyGauss](../../QuadraticTwists/PolyGauss.lean) from one explicit
inequality, so that no compactness or supremum argument enters and every
constant is visible.  `pow_le_exp` is `x^m ≤ m^m e^x` for `x ≥ 0`, which
is `1+y ≤ e^y` at `y = x/m` raised to the `m`-th power.  With `m = d+1`
it gives `poly_le_gauss`: `(1+|t|)^d ≤ A e^(t²/2)` with
`A = 2^d (1 + 2^m m^m)`, splitting `|t| ≤ 1` from `|t| > 1` and using
`|t|^d ≤ (t²)^m` on the second.  Multiplying by `e^(-t²)` leaves
`A e^(-t²/2)`, whence

* `integrable_poly_damping`: `(1+|t|)^d e^(-t²)` is integrable, which
  with `g_bound` gives `line_integrable_of_poly_bound`, the vertical
  integrability of the integrand on each line of the strip;
* `tendsto_poly_gauss`: `(1+T)^d e^(-T²)/T → 0`, which bounds the
  horizontal sides exactly as `gauss_over_linear` did in the bounded
  case.

Nothing else in the argument changes: the coefficient, the explicit
poles, the differentiability of the remainder across the strip and the
rectangle itself never saw the size of `F` at all.
