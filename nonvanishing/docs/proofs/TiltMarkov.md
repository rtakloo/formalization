# Two finite inequalities for the polynomial tilt

The polynomial in the proof of Lemma 10.1 of R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, is F_d(s) = (1+s/d)^d. The estimate `Typical.amp_le` handles both signs of its base. At a nonnegative base it uses 1+x ≤ exp x with x = s/d. At a negative base the same elementary inequality at −2−s/d gives |1+s/d| ≤ exp(−2−s/d), yielding the term exp(−4d−2s) after squaring.

For 0 < 2U ≤ d and |s| ≤ U, `amp_lower` proves F_d(s) ≥ exp(−2U) via exp(−x) ≤ 1/(1+x) ≤ 1−x/2 on 0 ≤ x ≤ 1. The finite weighted estimate `exceptional_bound` splits the event |f| > exp V according to |s| > U. It costs at most E[s²]/U² + E[f² F_d(s)²]/exp(2V−4U). No independence between f and s enters the argument. The form `exceptional_le` uses U=tR and V=(3/2+4t)R for 0<t<1, R≥1 and d≥4R.
