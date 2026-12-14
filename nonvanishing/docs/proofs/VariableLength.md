# Lemmas 14.1 and 16.2 for arbitrary fixed lengths

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, 13 December 2026, pp. 35 and 42.

[Joint.lemma_14_1](../../QuadraticTwists/AllProjections.lean) gives all nine limits and the cubic estimate for the same two explicit Hecke polynomials. Their variance is the constant in Projection.c_bounds. The local test can be continuous. The cubic conclusion requires positivity and mass one. [Intervals.lemma_16_2](../../QuadraticTwists/ConditionalProjection.lean) proves eventual positivity of the denominator, all projection and component estimates, and the cubic estimate on a rectangle of positive limiting mass.

In [Projected](../../QuadraticTwists/Projected.lean), DetectorLength consists of a real number θ and the two strict inequalities 0 < θ < 1/3. Its low-priority instance supplies 3333/10000 where the numerical separation argument in §15 needs that value. Both lemma statements quantify over an arbitrary instance. The [inspection](../../verification/lengths.log) also instantiates both at a symbolic real exponent. All limits fix θ before sending K to infinity.

The [short-index margin](../../QuadraticTwists/DetectorLength.lean) is

$$d=\min(\theta/1000,(1-3\theta)/100).$$

- The extra index in [DetectorWalk](../../QuadraticTwists/DetectorWalk.lean) is below $K^d$, whereas the smallest detector prime is at least $K^{\theta/100}$. This gives the coprimality needed by the Hecke relation.
- The [mixed insertion](../../QuadraticTwists/DetectorShift.lean) uses the enlarged exponent $\theta+d$. We have $3(\theta+d)<1$.
- The largest even power costs $6\theta\le 2-2d$. The [corrected trace](../../QuadraticTwists/EvenTrace.lean) allows the extra factor $K^d$ and still has a positive saving. The eight estimates in [SemiMajorant](../../QuadraticTwists/SemiMajorant.lean) use this same margin.

The signed conditional limits use polarization and the positive method of moments as in the [interval proof](AllIntervals.md). The numerical intersection consequence in [JointCutoff](JointCutoff.md) still specializes the exponent.
