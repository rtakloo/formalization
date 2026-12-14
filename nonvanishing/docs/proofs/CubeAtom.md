# Support and atoms from Chebyshev orthogonality

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, Corollary 1.5. Lean namespace `QuadraticTwists.Arithmetic.Transfer`. The argument uses the classical Christoffel–Darboux identity, proved from the recurrence in `chebKernel_CD`.

Suppose the normalized Chebyshev polynomials are orthonormal for a probability measure on $[-2,2]$. Write

$$
K_n(x,y)=\sum_{j<n}U_j(x)U_j(y).
$$

Orthogonality gives $\int K_n(x,y)^2\,d\mu(y)=K_n(x,x)$. The recurrence invariant gives $1\le 2(U_j(x)^2+U_{j+1}(x)^2)$, so $K_{2n}(x,x)\ge n/2$, including at the endpoints. Restricting the integral to a singleton gives $\mu(\{x\})K_n(x,x)^2\le K_n(x,x)$. Thus `cheb_noAtoms` rules out every atom.

If a nonempty relatively open set had zero mass, it would contain a relative ball of radius $r>0$ centered at an $x$ with $|x|<2$. Almost everywhere, $(x-y)^2\ge r^2$. Multiplication by $K_{n+1}(x,y)^2$ and integration using Christoffel–Darboux yield

$$
r^2 K_{n+1}(x,x)\le 2(U_{n+1}(x)^2+U_n(x)^2)\le \frac{16}{4-x^2}.
$$

The last estimate follows by completing a square in the recurrence invariant. Diagonal growth contradicts this uniform bound. Hence `cheb_openPos` gives positive mass on every nonempty open set. The theorems `satoTate_noAtoms` and `satoTate_openPos` specialize these results using the normalization and orthogonality proved in [SatoTate](../../QuadraticTwists/SatoTate.lean).
