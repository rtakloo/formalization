# Quadratic insertions in Lemma 16.1

This covers the trace error in the argument of §16 (TeX lines 2940–3020) for fixed twists, fixed degrees $i,j$, and $0<a<1/3$. The Gaussian comparison of the main terms remains open. See the [Lean statements and axiom reports](../../verification/quadratic-wick.log).

## Moving the short sums onto the trace

[WalkTrace](../../QuadraticTwists/WalkTrace.lean) uses the Hecke operation
$$
 T_c f(n)=\sum_{p\in T}c_p\big(f(pn)+\mathbf 1_{p\mid n}f(n/p)\big),\qquad
 W_R(f)=\sum_{1\le n\le R}\frac{|f(n)|}{\sqrt n}.
$$
For primes up to $Y\ge1$ and coefficients bounded by $1/\sqrt p$, the upper branch uses the injection $n\mapsto pn$. The lower branch restricts to multiples of $p$ before using $n\mapsto n/p$. Hence repeated primes are allowed. Iteration gives

$$
 W_R(T_c^i T_d^j f)\le (4Y)^{i+j} W_{Y^{i+j}R}(f).
$$

For fixed $L\ge1$ take $R=LK^{2a}$. For every $t>0$ with $a+t<1/3$, eventually $Y^{i+j}\le K^t$. Enlarging the radius to $LK^{2(a+t)}$ and applying the trace estimates (2.1) and (2.4) gives $O(K^{-1/3+a+3t})$ for the transformed errors. Constants may depend on the fixed data and $t$.

## Summing the errors

[WalkRegroup](../../QuadraticTwists/WalkRegroup.lean) expands both sharp mollifiers and groups by the index $s(m/b)(n/b)$ with $b\mid\gcd(m,n)$. Here $s$ belongs to a fixed finite Hecke expansion with uniformly bounded coefficients. The divisor and sharp coefficient bounds cost at most another factor $O(K^{4t})$. Taking $t=(1/3-a)/8$ gives $O(K^{-t})$ even before dividing by $4H_AH_B$.

[QuadraticWick](../../QuadraticTwists/QuadraticWick.lean) proves `square_remainder` and `mixed_remainder`. Under the stated trace and Fourier inputs, the actual harmonic moment differs by $o(1)$ from the explicit normalized sum `mainTerm` with the corresponding trace main function.

## The missing comparison

Write $M_{ij}(s)$ for that sum with singleton support and coefficient one. For each fixed local index $s$ and degrees $i,j$, `Stable` asks for

$$
 M_{ij}(s)-\mathbb E[N^i]\mathbb E[N^j]M_{00}(s)\longrightarrow0,
 \qquad N\sim\mathcal N(0,1).
$$

No harmonic average occurs in this premise. The next step is to control the marked primes and sharp cutoff boundaries in the square sum, including its logarithmic term. The signed mixed sum requires a separate comparison.

The proved lemma `stable_sum` extends this premise to bounded varying coefficients on fixed finite support. The previously established degree-zero limits then give the conditional monomial limits. [QuadraticWindow](../../QuadraticTwists/QuadraticWindow.lean) uses a single square comparison for the corresponding square window. Both squares and the mixed comparison together give the continuous mixed moments and, by polarization with the moment criterion, bounded open rectangle limits for nonnegative continuous local tests. General intervals and comparison with the central logarithms remain outside this deduction.

## Removing the local index

[SquareShift](../../QuadraticTwists/SquareShift.lean) proves an equivalence, `comparisons_iff_units`, under prime estimates, fixed twists, prime local support, positive exponent and growing weight. See the [elaborated hypotheses](../../verification/local-shift.log).

For the square write $N_{ij}$ for the same unit-index sum as $M_{ij}(1)$ with the trace replaced by its coefficient of $C_q$, namely $4c_q\alpha_D(n)\tau(n)$. Then

$$
M_{ij}(s)=\alpha_D(s)\tau(s)\left(M_{ij}(1)-\tfrac12\log(s)N_{ij}\right).
$$

The starting reduced indices are coprime to $s$. Each short prime lies outside the local set, so it divides $sn$ exactly when it divides $n$. Both branches preserve coprimality, even after repeated visits. This transports the divisor identity and the logarithmic shift through the full walk. Evaluating the sharp quadratic form at offsets one and zero and subtracting gives $N_{00}=c_q/H_A\to0$.

Consequently each square needs the unit comparison and, if some admissible $s$ has $\alpha_D(s)\tau(s)\log(s)\ne0$, decay of $N_{ij}$ for all degrees. Necessity follows by subtracting the scaled unit comparison at any such index and dividing by its fixed nonzero coefficient. If all coefficients vanish the unit comparison suffices.

For the mixed product multiplicativity gives $M_{ij}(s)=(\alpha_{D_1}*\alpha_{D_2})(s)M_{ij}(1)$ with Dirichlet convolution. This reduction never divides by the signed coefficient. The following estimate removes the offset condition when the local set contains the conductor primes.

## Decay of the square offset in every fixed degree

For the sharp mollifier in §16 of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, let $T$ be the primes up to $Y$ outside $P$, $d=i+j$, and $H_A$ the sharp normalizer. Assume $X\ge1$, $Y\le X$, $\log\log K\ge1$ and that $P$ contains all prime divisors of the mollifier conductor. [SlopeDecay](../../QuadraticTwists/SlopeDecay.lean) proves the finite inequality

$$
 |N_{ij}|\le \frac{\big[768(\sum_{p\in T}1/p+d)\big]^d}{H_A}.
$$

The two twists defining the short sums may coincide. For fixed conductor and finite prime set $P$, $K\to\infty$, and any fixed $a>0$ with $X=K^a$, the hypotheses on the lengths hold eventually. Under the project's prime estimates, the reciprocal sum is asymptotic to $\log\log K$ and $H_A\ge(\log K)^{1/2}$ eventually. This gives decay for each fixed degree. See [exact Lean statements](../../verification/slope-decay.log).

1. [SlopeTensor](../../QuadraticTwists/SlopeTensor.lean) factors the offset into rows $g_p(r)=(r+1)\alpha_D(p)^r$. A Hecke step replaces just one row by $g_p(r+1)+\mathbf1_{r>0}g_p(r-1)$. The common-divisor expansion gives a two-by-two block for each row. The squarefree congruence from §10 then acts on both sides.
2. [SlopeMass](../../QuadraticTwists/SlopeMass.lean) bounds the absolute row sums of these transformed blocks. After dropping the second cutoff, keep the first. At each coordinate the allowed bits form an initial segment of $0,1$. Comparing the mass at zero and the total mass therefore suffices. Iterating gives one factor of $H_A$.
3. [SlopeRows](../../QuadraticTwists/SlopeRows.lean) uses the exact diagonal mass at untouched primes. On a first visit the new row at zero equals $2\alpha_D(p)$. The local bound costs at most $768/\sqrt p$ on this visit and grows by at most $3\sqrt p$ on each later visit.
4. [SlopeWalk](../../QuadraticTwists/SlopeWalk.lean) includes the short coefficient of absolute value at most $1/\sqrt p$. A new prime costs at most $768/p$, and a previously visited prime costs at most three. At most $d$ distinct primes have been visited. Summing over all ordered choices and dividing by $4H_A^2$ yields the displayed bound since $0\le c_q\le1$.

The resulting theorem `Offset.comparisons_iff` needs only the two square unit comparisons and the mixed unit comparison. Their asymptotics are open. In particular, decay of the offset alone cannot control a term multiplied by $C_q$, which grows with the weight. The next square estimate needs cancellation in the transformed rows at the cutoff boundary.
