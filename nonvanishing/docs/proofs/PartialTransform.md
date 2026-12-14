# The partial Fourier transform in §6

`QuadraticTwists.Active.partial_transform` proves the implication from `SmoothFamily` to `Rapid` required for the Gaussian substitution in §6 of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*. The estimate is uniform in all input families with the prescribed mixed derivative bounds and support. No Fourier inversion assumption enters the proof.

For the family of derivatives $F_{ij}$, introduce
$$
 T_{ij}(w,s)=\int_{\mathbb R}F_{ij}(w,h)e^{ihs}\,dh.
$$
The normalized transform used in the paper is $T_{00}(w,-s)/(2\pi)$. Joint continuity follows by restricting the integral to $[-R,R]$. Differentiation under the integral at every w uses the majorant $D(i+1,j)\mathbf 1_{[-R,R]}(h)$, giving $\partial_w T_{ij}=T_{i+1,j}$. The transform vanishes for w outside $[1/2,2]$.

Integration by parts in h gives $isT_{ij}=-T_{i,j+1}$. Compact support removes the two boundary terms. For the absolute bound at order zero take $B(i,j,0)=\max(2R,0)D(i,j)$. The recurrence
$$
 B(i,j,m+1)=B(i,j,m)+B(i,j+1,m)
$$
bounds $(1+|s|)^m|T_{ij}|$ for every real s, including zero. Thus one may take $P(n,m)=B(n,0,m)/(2\pi)$ as the transform bound before the particular test family is chosen. This supplies exactly the derivative and support data used in [Chirp](Chirp.md).

The remaining general Fourier identities are `inverse` and `fresnel`. The latter identity concerns all compactly supported smooth complex functions, both quadratic phase signs and every positive real parameter.
