# The quadratic trace identity for a bounded profile

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §10, especially the use of the second moment calculation for the difference in (10.8). Lean namespace `QuadraticTwists.Arithmetic.Sieve`.

`Box.profileValue` uses the transformed coefficients of a real profile and the original denominator 2H. The lemmas `profileValue_eq`, `profileValue_sharp` and `profileValue_sub` identify the local test and central value, recover the sharp statistic, and give the exact difference identity. Consequently its square corresponds to the paper's H⁻² expression divided by four.

`profile_second_tested` takes any test f whose product with the squared local factor has a specified finite Hecke expansion with coefficients γ(s). Each active s is positive, supported at P and at most L. The profile may depend on the instance and is bounded in absolute value by the sharp cut. `profile_second_mean` takes f = 1.

The proof uses the existing shifted pair identity from `TestedSecond`. The quadratic form at the shifted parameter contributes (Cq − log(s)/2) times the profile energy, minus the logarithmic energy. After summing against γ(s)α(s)τ(s) and multiplying by c_q/H², the local log term thus has a negative sign and carries the full profile energy. `profile_regroup_all` identifies the remaining signed trace correction before division by 4H². This finite identity uses the standard Hecke product relation, with the estimates on the boundary profile and on the grouped correction treated separately.
