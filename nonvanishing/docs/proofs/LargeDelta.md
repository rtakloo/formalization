# Large discriminants in the candidate sum

Source. Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §6, Lemma 6.1. The reduction in [LargeDelta](../../QuadraticTwists/LargeDelta.lean) uses logarithmic coordinates in the plane before the quadratic change of variables. It applies to a retained candidate of discriminant $\Delta$ with $\Delta>32K$.

For $x=C\cos t/K$, put $\kappa(x)=\operatorname{highCut}(x)+\operatorname{angleCut}(x)-1$. This smooth cutoff takes values in $[0,1]$, equals one for $1/8\le |x|\le 4$ and vanishes unless $1/16<|x|<8$. The identity `Frequency.mid_split` decomposes its complement into the two amplitudes of [HighAngle](HighAngle.md) and [AngleDecay](AngleDecay.md), with the interval integrability checked for both. Thus `mid_decay` bounds the complementary angular integral by $O_s(K^{-s})$ for any $s>0$.

On the support where $\kappa(x)\ne0$, the discriminant identity and $|C\cos t|<8K$ give

$$
(C\sin t)^2-4AB=\Delta^2-(C\cos t)^2\ge (32^2-8^2)K^2\ge K^2.
$$

The theorem `Frequency.plane_gap` supplies the last lower bound. The internal input `Frequency.PlaneEstimate` asks for rapid decay of the planar integral in this range assuming $|B|\le 8C$ and $0<C\le4\pi K^{3/2}$. [Plane.estimate](PlaneDecay.md) supplies the bound by a determinant identity and repeated integration by parts. Theorem `large_decay` uses `Transition.combine` and the uniform integral bound on the amplitude to give $O_s(K^{-s})$ for the full integral. Finally, `SaddleGeometry.large_delta` takes $s=8$ and charges at most $K^3$ for the normalization, obtaining $O(K^{-5})$ per candidate piece. The constants precede the two instances, conductor data, frequencies and dyadic scales.
