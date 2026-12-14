# Exact windows for the detector scalar

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §14, (14.2) and (14.6). See [DetectorSplit.lean](../../QuadraticTwists/DetectorSplit.lean).

`Joint.scalar_split` partitions the scalar left by the [second moment](DetectorSecond.md) into two prime sums and three sums over ordered pairs of primes. With logarithmic time $t=\log p/\log X$, the prime factor $b_1(t)^2$ is $t^2$ on $[1/100,1]$ and $1$ on $(1,3/2]$.

For pairs with times $t,u$, the factor $b_2(t,u)^2$ is $(t+u-1)^2$ on both the triangle $1/2<t<u\le1$ and the rectangle $(1/4,1/2]\times(3/4,1]$. It is $t^2$ on $[1/100,1/2]\times(1,3/2]$. The three regions are disjoint even at their boundaries. Complete multiplicativity separates both characters. These finite equalities apply for arbitrary twists, including primes dividing either conductor. The strict triangle excludes its diagonal before any limit is taken.
