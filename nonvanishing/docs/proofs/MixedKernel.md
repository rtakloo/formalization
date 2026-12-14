# A prime product for the mixed Hecke kernel

[MixedKernel](../../QuadraticTwists/MixedKernel.lean) proves the arithmetic factorization used in the distinct-twist case of §12, Proposition 12.1 of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*. The proof works on one squarefree support shared by both characters.

Let $c$ be the divisor convolution of the two normalized characters from [MixedCoeff](../../QuadraticTwists/MixedCoeff.lean). For the two squarefree indices $m,n$, put

$$
D(m,n)=\sum_{b\mid(m,n)}c((m/b)(n/b)).
$$

At a prime $p$ outside both supports, adjoining $p$ to only one index multiplies $D$ by $c(p)$. Adjoining it to both multiplies $D$ by $1+c(p^2)$. Indeed the divisors of $p(m,n)$ split into $b$ and $pb$ for $b\mid(m,n)$. The first choice contributes the square, and the second cancels $p$ twice. The lemmas `divisorSum_right` and `divisorSum_both` need only multiplicativity on coprime arguments.

For $x=\alpha_X(p)$ and $y=\alpha_Y(p)$, the outer character weights give local entries $1$, $y(x+y)$, $x(x+y)$ and $xy(1+x^2+xy+y^2)$. The induction `MixedKernel.expansion` obtains their product before imposing any nonramification hypotheses. Under $x^2=y^2=1/p$ at each selected prime, `cross_kernel` rewrites this product using the symmetric matrix

$$
K_p(e)=
\begin{pmatrix}
1 & (1+e)/p\\
(1+e)/p & (1+(p+2)e)/p^2
\end{pmatrix},\qquad e=pxy.
$$

The empty support has product one. The [next step](MixedProfile.md) acts by the mollifier transform on both sides.
