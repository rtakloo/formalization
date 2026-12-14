# Centered local polynomial tests

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §§10–11. The module `QuadraticTwists.Arithmetic.Sieve` in `CenterTest.lean` prepares both moment statistics for fixed polynomial approximation to the positive part of a counting weight.

Write X for the normalized mollified value and E for `expectationTwo`, the exact conductor-dependent main term built from the box size and logarithmic ratios. All means here use the original unnormalized Petersson weights.

- `center_linear` subtracts the ordinary polynomial trace from `polynomial_limit`. The two limits are the same identity coefficient. Thus each finite local Hecke polynomial tested against X−1 has mean tending to zero. The extra range restriction is δ+a < 1, with eventual positive sign.
- `LocalSquareMeans` is the input of the uncentered quadratic moment formula for every fixed local index. Theorem `center_square_index` subtracts the ordinary trace error times E. This product tends to zero by `quadratic_main_vanish`. The factor E may vary with the conductor. Theorem `center_square` extends the centered conclusion to finite polynomials.
- `expectationTwo_bound` controls E above and below by the normalizers and the polynomial conductor bound. The identity index in the quadratic formula bounds the harmonic mean of X². The untwisted identity trace bounds the total mass by two eventually. With positive weights, |X−1| ≤ X²+2 and |X²−E| ≤ X²+E then give the two eventual absolute mean bounds in `center_bounds`.

All constants are independent of the sequence index. The polynomial hypotheses apply to each fixed test separately. No common rate over polynomials is required.
