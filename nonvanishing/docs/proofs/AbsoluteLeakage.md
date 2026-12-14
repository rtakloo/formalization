# Absolute first moment below the detection threshold

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §10, the argument preceding the local inequality labeled `eq:Mlocal`. See [AbsoluteLeakage.lean](../../QuadraticTwists/AbsoluteLeakage.lean).

Let $V$ be the sharp mollified value including the local correction and the divisor $2H$, and let $V_j$ be its smoothed version. For any probability law the absolute values satisfy
$$
\mathbb E\big[(|V|-|V_j|)^2\big]\le \mathbb E\big[(V-V_j)^2\big].
$$
Thus the [smoothing argument](../../QuadraticTwists/Threshold.lean) applies to $|V|$ with unchanged approximation cost. The second moment estimate for $V_j$ is unchanged by absolute values. For each fixed $j$, the exceptional set contributes a vanishing amount by Cauchy–Schwarz. On the rest of the failed event the pointwise bound tends to zero. The final passage back to the sharp statistic uses the second moment cost after the weight limit.

The theorem `Sieve.missed_absolute` takes the arithmetic moment and smoothing estimates at the specified prime set. The conductor bound supplies a converging upper envelope for the sharp second moment. The Petersson mass tends to one, so the result holds for the unnormalized trace as well. Explicitly, the sum of $\omega_f|V_f|$ over $|L_f|<b$ tends to zero. Equality at $b$ belongs to the detected event. This estimate controls the missed first moment against any uniformly bounded test by multiplication by its uniform bound.
