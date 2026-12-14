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

For the mixed product multiplicativity gives $M_{ij}(s)=(\alpha_{D_1}*\alpha_{D_2})(s)M_{ij}(1)$ with Dirichlet convolution. This reduction never divides by the signed coefficient. Both unit comparisons and higher-degree offset decay remain to be estimated at the sharp cutoff.
