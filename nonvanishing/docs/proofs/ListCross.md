# The mixed mollified moment (§20.3, equation (20.4)): inputs

Manuscript TeX 3746–3830. **Status: in progress.** Equation (20.4) itself is not yet formalized.
The analytic inputs below are proved, unconditionally, with explicit constants.

## Conductor prime sums (`QuadraticTwists/ConductorPrimes.lean`)

With J = `splitJ n` = ⌊log₂⌊log₂ n⌋⌋ + 1 ≍ log log 3n:

- `primeFactors_logrecip`: ∑_{p | n} (log p)/p ≤ 4 log 2 · J + log 2.
- `primeFactors_recip`: ∑_{p | n} 1/p ≤ 8 log J + 1.
- `primeFactors_euler`: ∏_{p | n} (1 − 1/p)^{−1} ≤ e² J^{16}.

These are the bounds that §20.3 uses for 𝒢/𝒢(0,0) ≪ (1+B)^C ("the local absolute coefficient
sums are 1+O(1/p) and their logarithmic moments are O((log p)/p) … by Mertens' estimates").
They are also the bounds of the proof of (MH) (∏_{p|Q}(1−1/p)^{−1} ≪ L₂, ∑_{p|Q}(log p)/p ≪ L₂)
and the deleted-factor estimate of Theorem 20.3. The manuscript splits at log 3n and uses
Mertens. **Deviation of method:** the proofs here use dyadic prime blocks and Mathlib's
`primorial_le_4_pow` (`pblock_log`, `pblock_logrecip`, `pblock_recip`), so there is no
Mertens premise. The exponent 16 in `primeFactors_euler` is cruder than Mertens would give,
but §20.3 needs only *a fixed power* of 1 + B.

## The zeta factor (`QuadraticTwists/ZetaLine.lean`)

- `zeta_line`: ‖ζ(1+δ+iτ)‖ ≤ 1 + 1/(δ log 2) for all δ > 0 and τ.
- `zeta_shift`: on Re z = 1 with U ≥ 1, ‖ζ(1+z/U)‖ ≤ 3U. This is the manuscript's
  "|ζ(1+z/U)| ≪ U on this line".

## Already available from §20.2

- `ratio_all`: compact convergence of 𝓡(z,w) to 1, uniformly over nonexceptional characters.
- `ratio_majorant`: |𝓡(z,w)| ≤ 2e^{48}(1+|z|+|w|)^{96} on Re z = Re w = 1.

## Remaining for (20.4)

1. *(Algebra checked symbolically, not yet in Lean.)* `tools/listcross_local.py` verifies with
   sympy that the stated change of variables yields F(p,1) = (1−b)/(p−1) and
   F(p,p) = ((p−2)b+1)/(p−1)². It also writes 𝒢_p − 1 as num/(p³(p−1)²(1−bx/p)(1−by/p)), where
   num is a 57-term polynomial of degree 3 in p with total absolute coefficient 66. Hence
   |𝒢_p − 1| ≤ 264/(p−1)² for |x|, |y|, |b| ≤ 1. Planned Lean route: generate the monomial
   list from the script, prove the identity by `field_simp; ring`, and bound term by term. For
   the Lipschitz bound use |p^{−s} − 1| ≤ |s| log p on Re s ≥ 0. Remaining items: the local entries and the factorization
   ∑F(d,e)d^{−s}e^{−v} = ζ(1+s)ζ(1+v)L(1+s+v)/(L(1+s)L(1+v))·𝒢(s,v). Then 𝒢_p = 1 + O(p^{−2})
   with derivative O(log p/p²) off P and the conductor primes, 𝒢/𝒢(0,0) ≪ (1+B)^C on the
   quadrant (via the bounds above), and 𝒢/𝒢(0,0) → 1 on |s|+|v| ≤ U^{−1/2}. This needs the §8
   definitions (the local divided difference and the matrix before inversion).
2. Laplace inversion on Re z = 1 for compactly supported smooth h, and
   (2πi)^{−1}∫ ĥ(z)/z dz = ∫_0^∞ h.
3. Dominated convergence for the normalized double integral, split at |z|+|w| = U^{1/2}.
4. The Hecke expansion with eq:mixed, the total error O(K^{−1/2+ε}√(q_iq_j)X²), and H_i ∼ c_{Q_i}U.
5. Feeding the result into `Exceptions.Estimates` (the mixed hypothesis).
