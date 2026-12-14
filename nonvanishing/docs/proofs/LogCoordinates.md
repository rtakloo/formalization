### §5 • The logarithmic change of variables

`QuadraticTwists.Frequency.log_form` in [LogCoordinates](../../QuadraticTwists/LogCoordinates.lean) derives the exact `Frequency.LogForm` identity for the dyadic transform of §5, with no extra analytic assumption. The filename keeps this calculation separate from the squarefree logarithmic quadratic form of §§10 and 12. The stronger lemma `log_all` also covers the zero frequency.

The change x = M exp(r), y = N exp(s) contributes xy. Dividing by √(xy) leaves √(MN) exp((r+s)/2). The exponential factor belongs to the window. The negative Fourier convention gives the two negative linear phase terms. The [angular formula](Angular.md) supplies 1/(2π), yielding the normalized prefactor √(MN)/(2π). `window_band` places the window in a fixed compact rectangle, and `spiral_integrable` uses the modulus-one phase and finite angular measure to justify exchanging the angular integral with the two logarithmic variables.

This identity is independent of the uniform amplitude derivative estimates and the nonstationary phase bound.
