# Ordinary Hecke traces at fixed indices

Theorem `Arithmetic.Transfer.vertical_trace` supplies the ordinary full-family limit used in the local argument for Corollary 1.5 in Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §§10–11. The limit is $1/\sqrt r$ at each fixed positive square and zero at each fixed positive nonsquare. The proof uses [the finite transfer approximation](Transfer.md) and the Petersson formula. There is no separate ordinary trace hypothesis at nonsquares.

* At $r=(m+1)^2$, `mixed_limit` already gives the limit $1/(m+1)$ for the harmonic mean of $W\lambda_f(r)$, with $W=c/\omega_f$ and $c=12/(K-1)$.
* If $r$ is a nonsquare, replace $W$ by the finite square sum $U_N=\sum_{1\le n\le N}\lambda_f(n^2)/n$. Each mixed term of $U_N\lambda_f(r)$ tends to zero by `fixed_trace`. The Cauchy–Schwarz bound in `trace_variance` charges at most the square root of the product of the harmonic means of $(U_N-W)^2$ and $\lambda_f(r)^2$. The second factor tends to one and the first tends to $\zeta(2)-\sum_{n\le N}1/n^2$. Thus the error can be made arbitrarily small by choosing $N$ first and then taking the weight sufficiently large.
* Finally $\omega_f W=c$. Dividing the weighted mean by $c\,d\to1$ yields the ordinary average. All assertions are limits along the given sequence, without uniformity in the Hecke index.
