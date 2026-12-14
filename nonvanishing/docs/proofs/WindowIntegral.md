# Partial summation on a fixed interval

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §14, prime sums used to compute the projection variance.

The theorem `Joint.window_integral` assumes $F_X(t)\to ct$ uniformly on $[a,b]$, with $a<b$ and $F_X$ eventually interval integrable. For a function $f$ with continuous derivative $g$ on that interval,
$$
f(b)F_X(b)-f(a)F_X(a)-\int_a^b g(t)F_X(t)\,dt
\longrightarrow c\int_a^b f(t)\,dt.
$$
The error in the integral is bounded by $(b-a)\sup|g|\sup|F_X(t)-ct|$. Uniform convergence also gives both endpoint limits. Integration by parts with $v(t)=ct$ evaluates the result. The approximants may have jumps.

Theorems `window_inv`, `window_one` and `window_id` compute the limits for $1/t$, $1$ and $t$ as $c\log(b/a)$, $c(b-a)$ and $c(b^2-a^2)/2$. The reciprocal case requires $a>0$. For prime sums this covers the limiting integral for polynomial weights of degree at most two after dividing the weight by $t$. Applications must supply the discrete summation identity and uniform asymptotic separately.
