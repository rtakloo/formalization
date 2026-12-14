# The trace estimate for two detector indices

[DetectorGram](../../QuadraticTwists/DetectorGram.lean) formalizes the Petersson step in §14, equation (14.2) of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*. It uses the Hecke relation and the [Petersson identity](Petersson.md) in the normalization of Y.-K. Lau, *Mean square estimate for twisted automorphic L-functions on weight aspect*, equation (2.1).

The theorem `Arithmetic.Joint.detector_gram_range` allows arbitrary positive $A,\delta$. Above a weight threshold depending on those parameters it proves

$$
\left|\operatorname{mean}\bigl(\lambda_f(s)\lambda_f(m)\lambda_f(n)\bigr)
-\mathbf{1}_{s=1,\ m=n}\right|\le K^{-A}
$$

simultaneously for positive integers $s,m,n$ with $(s,m)=(s,n)=1$ and $smn\le K^{2-\delta}$. The detector indices m and n may share factors. Coprimality of s and m gives the single Hecke index $sm$. If $n=sm$, then s divides n and the second coprimality condition forces $s=1$. The converse is immediate. The short Petersson bound with parameter $2\delta$ gives $C K^{-A-4}$, and increasing the threshold ensures $C\le K^4$.

For fixed s, `detector_gram_fixed` works with $m,n\le (K^a)^2$ for every $a<1/2$. Set $\delta=1-2a$. Eventually $s\le K^\delta$, so $smn\le K^{\delta+4a}=K^{2-\delta}$. The theorem `detector_gram` specializes this result to the project's $a=3333/10000$ and $A=12$. These estimates apply before summing over the detector support or evaluating the diagonal prime sums.
