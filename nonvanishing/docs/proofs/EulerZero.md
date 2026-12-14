# The zero-frequency sum after (5.6)

**[certain] Endpoint.** The namespace `QuadraticTwists.Arithmetic.EulerZero` proves the replacement of the integral by a coprime sum in Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §5 immediately after (5.6). The function `Complement.G J u v x` is exactly the product V(ux)(1−V(vx))/x from the Bessel complement. For every integer j ≥ 2 and K ≥ 4(j+1), `coprime_error` bounds

$$
\left|\sum_{(m,q)=1} G(m)-\frac{\varphi(q)}q\int_0^\infty G(x)\,dx\right|
\le C_j(v/K)^j.
$$

Here u and v can be arbitrary positive real numbers and the constant is independent of u, v, K and q. The term at m = 0 in Lean vanishes, including q = 1. Given η,A > 0, choose j > max(A/η,1). Theorems `estimates_free` and `estimates` give a uniform bound by C K^(−A) for positive integers u,v with v ≤ K^(1−η). The former requires no extra restriction on q.

## Proof and inputs

- `agree` identifies V with the real smooth Mellin weight on the positive axis. The two Euler derivatives of orders i and k evaluated at ux and vx, divided by x^(l+1), form the initial products in `jet`. An ordinary derivative raises l by one, raises either i or k by one in the two product terms, and contributes the factor −(l+1) on the unchanged pair. The signs incorporate the complement 1−V.
- `jet_diff`, `derivative` and `derivative_at` prove the recursion and identify the resulting jets with the ordinary iterated derivatives of G. `jet_bound` uses both contour shifts in [SmoothMellin](SmoothMellin.md). With T = Kq/v, the jth derivative is bounded by a constant times min(1,(x/T)^(j+1))/x^(j+1). The extra factor min(1,Kq/(ux)) gives decay at infinity even for G itself. `vanishes` verifies linear decay to zero at the left endpoint and at least inverse-square decay at infinity through order j−1. `bounds` proves integrability and the bound C/T^j on the integral of the absolute jth derivative by splitting at T. The integral and coprime series for G also converge separately.
- The two external inputs are the general contour shift in `MellinBounds.Inputs` and ordinary Euler–Maclaurin summation on a translated progression. The latter is the universally quantified proposition `EulerMaclaurin`. For residue b modulo q the main term is the integral divided by q. Vanishing boundary terms leave the periodic Bernoulli remainder bounded by D_j q^(j−1) times the L¹ norm of the jth derivative. This is the classical formula used in §5, applied at the shifted grid. The shift changes only the argument of the periodic Bernoulli polynomial, preserving its supremum norm. No special property of the Mellin function or arithmetic family enters this assumption.
- The proof sums over units modulo q directly. `residue_sum` interchanges the absolutely convergent progression sums with the finite unit sum, including the class of zero when q = 1. The loss φ(q)q^(j−1) is at most q^j and cancels the denominator q^j in the derivative integral bound. This avoids a divisor-count loss and the inclusion–exclusion step of the article.

The Mellin residue evaluation of the remaining single-weight sum and the treatment of nonzero Fourier frequencies are separate from this calculation.
