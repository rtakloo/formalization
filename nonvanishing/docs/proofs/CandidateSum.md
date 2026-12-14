# Finite regrouping by candidate triples

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §§5–6, in particular the passage from the retained dyadic integrals to the sum over divisors in Lemma 6.1.

[CandidateSum.regroup](../../QuadraticTwists/CandidateSum.lean) gives the exact identity

$$
\mathrm{interior}=
\sum_{t\in\mathcal C(Z)}
P_c(a,b)
\sum_{d\in\mathcal B(t)}
\widehat{F_c W_d}\left(\frac a{cQ},\frac b{cQ}\right),
\qquad t=(c,a,b),\qquad Z=Q^2v.
$$

Here $\mathcal C(Z)$ consists of the triples with $c>0$, $0<ab<Z$, and $c\mid Z-ab$. The finite set $\mathcal B(t)$ in `CandidateSum.boxes` requires all three truncations. It retains the modulus index $j=c-1$, the dyadic pair $d$ at that index and the particular frequency $(a,b)$ at those scales. The integral in this formula has the negative Fourier convention and the normalization in [Double Poisson](DoublePoisson.md).

At each modulus and scale, `row` uses the bijection $z\mapsto(j+1,z)$ from the filtered frequency set to the matching candidate triples. The product condition excludes the zero frequency. The finite sums can then be interchanged. For each candidate `column` evaluates the resulting modulus sum at the single possible index $c-1$, giving zero when that index was discarded. This argument works also for the empty candidate set. The estimate `count` gives $\#\mathcal B(t)\le H(1+\log K)^2$ with $H$ equal to the square of `Frequency.boxConstant`, uniformly in the tuple and arithmetic parameters.

The identity uses no additional analytic hypothesis and concerns the retained integral pieces. [CandidateBoxes](CandidateBoxes.md) gives the passage from local estimates for these pieces to the input of [SaddleSum](SaddleSum.md).
