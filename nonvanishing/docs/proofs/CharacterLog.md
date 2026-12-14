# Bounded logarithmic character sums

For the off-diagonal prime sums in (14.2) of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, the theorem `MixedCharacter.log_bounded` gives
$$
\left|\sum_{n\le x}\frac{\psi(n)\log n}{n}\right|\le 2Q,
\qquad Q=\operatorname{lcm}(q_1,q_2).
$$
Here $\psi$ is the product of the two distinct real primitive characters. The existing `MixedCharacter.interval_bound` gives the bound $Q$ on its partial sums by cancellation over complete periods.

Use the difference of two nonnegative decreasing weights $(1+\log n)/n$ and $1/n$. The logarithmic increment estimate in `MixedInput.increment` proves the first weight decreases from $n=1$ onward. For each weight, summation by parts bounds its signed sum by $Q$ times the initial weight, which equals one. The triangle inequality then gives $2Q$. The proof does not assume a prime number theorem or a Davenport estimate.
