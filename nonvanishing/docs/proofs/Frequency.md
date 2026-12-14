# Frequency truncation in §5

`QuadraticTwists.Frequency` treats (5.10) and the two frequency reductions at the end of §5 of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight* (TeX lines 1075–1116).

## Bounds on the retained region

`of_retained`, `angle_bounds`, `spacing`, `unit_spacing` and `power_spacing` use the original scales with the lower cutoff πK/B of DyadicTail, where B = 4π exp(1). When 2ξ < η and q²v ≤ K^(1−η), the angular parameter lies between πK/B and 4π K^(3/2). The smaller coordinate spacing before multiplication by 2π is at least c K^(η−ξ)/(4B)². In particular both frequency spacings exceed K^((η−ξ)/2) for every sufficiently large weight, uniformly in the permitted parameters. The integer lattice count `shell_count` gives at most (4R+3)² pairs up through radius 2R once both spacings exceed one.

## Integration by parts

Use the two logarithmic coordinates X = log(x/M), Y = log(y/N). The angular phase in them is

    C sin(t) exp((X+Y)/2) − A exp(X) − B exp(Y) − νt.

The shifts (1,0) and (0,1) are differentiation in the two logarithms, while (1,−1) varies z at fixed w in the notation of (5.9). The theorem `jet_phase` checks every directional derivative. Put R = max(|A|,|B|). If R ≥ 8C, the larger frequency gives a logarithmic derivative bounded below in absolute value by R/4. If AB ≤ 0 or one absolute value dominates the other by a factor at least 8, the difference direction gives the same bound and annihilates the angular term. The theorem `direction` selects one direction valid simultaneously on the entire support and at every angle. It bounds every positive derivative in the chosen direction by 6R.

The intermediate premise `Nonstationary` is the standard repeated integration-by-parts estimate for plane integrals supported in a fixed logarithmic box. It uses explicit directional derivative bounds for amplitude and phase, with no weight, conductor or frequency lattice supplied to the theorem. `decay` applies that premise and integrates the angular variable.

## Summation and remaining interfaces

The proof of `eliminate` uses an absolutely summable product over integer frequencies as an alternative to summing shells. Set α=(η−ξ)/2. For each nonzero discarded frequency, R ≥ K^α and R dominates both integer coordinates in absolute value. Saving four powers of R in reserve gives a constant times 1/((1+a²)(1+b²)). The remaining powers absorb the K³ upper bound for the Jacobian factor and give an arbitrary power saving. The sum over the retained region is finite. Its frequencies satisfy 0 < AB, max(|A|,|B|) < 8C and both absolute-value ratios are strictly below 8.

`frequency_tail` compares `DoublePoisson.Window.finiteSum` with `Frequency.finite`, a finite sum over all three indices. It includes the modulus and box counts in the error. It is conditional on `Represented`, a manuscript-specific prerequisite. The theorem `represented` reduces this to the ordinary log-coordinate integral identity `LogForm` for each test and the uniform directional amplitude bounds for `window`, whose support is proved in `window_band`. It uses the proved estimate for the complete sums. [LogCoordinates](LogCoordinates.md) now gives the logarithmic change of variables and the angular interchange. [Amplitude](Amplitude.md) supplies the derivative sequence. [FiniteTrace](FiniteTrace.md) combines them for the square and mixed moments. [Directions](Directions.md) supplies `Nonstationary`, and [StationaryPhase](StationaryPhase.md) treats the surviving integrals.
