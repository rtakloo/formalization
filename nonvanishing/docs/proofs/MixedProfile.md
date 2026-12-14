# Two sharp mollifiers and the local factors of F

[MixedProfile](../../QuadraticTwists/MixedProfile.lean) proves the finite transformation of the distinct-twist main term in §12, Proposition 12.1 of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*.

Let $K_p(e)$ be the [mixed Hecke matrix](MixedKernel.md). With $B_p$ the local coefficient transform in [Squarefree](../../QuadraticTwists/Squarefree.lean), `cross_local` checks all four entries of

$$
B_p^{\mathsf T}K_p(e)B_p=
\begin{pmatrix}
1 & (1-e)/(p-1)\\
(1-e)/(p-1) & ((p-2)e+1)/(p-1)^2
\end{pmatrix},
\qquad
B_p=\begin{pmatrix}1 & 2/(p-1)\\0 & -p/(p-1)\end{pmatrix}.
$$

This identity holds for every real $p>1$ and real $e$, including the prime $2$. The entries agree with [MixedSeries.entry](../../QuadraticTwists/MixedEntry.lean). The theorem `cross_transform` applies `Squarefree.congruence` on a finite common set of places with arbitrary, independently chosen profiles.

For both sharp cutoffs, `cross_profile` identifies the original double sum with the product of the displayed local entries summed over the two retained indices. The parameters are $e_p=p\alpha_X(p)\alpha_Y(p)$ with $\alpha_X(p)^2=\alpha_Y(p)^2=1/p$ on the support. This is a finite equality before normalization. Trace errors and the asymptotic evaluation of the resulting sum require separate estimates.
