# The §16 integral over the full dual cone

[Issue 102](https://github.com/rtakloo/formalization/issues/102) ·
[Lean module](../Manin/DualConeTruncatedIntegral.lean) ·
[v1, pp. 77–78](https://arxiv.org/pdf/2612.37749v1#page=77)

## Statement and geometric input

Write $C=Λ_{\rm eff}(Y)^∨$, $H(t)=⟨-K_Y,t⟩$ and
$M(t)=⟨M,t⟩$. In real lattice coordinates the integrand in
`Manin.TruncatedCone.truncation` is the exponential of H multiplied by
the indicator of the **whole** set $C ∩ \{M≤R\}$.
For any fixed additive Haar measure, `polyhedral` proves integrability
for $R≥0$ and

$$
\int_{C ∩ \{M≤R\}} e^{H(t)}\,dt
= O\big(e^{aR}(1+R)^{b-1}\big),\qquad R\to+∞.
$$

The inputs are a closed set C and a finite spanning family s in C at
height one. Every nonzero point x of C has positive height and
$x/M(x)$ lies in the convex hull of s. At least one generator must
have positive H. These are normalized generator data for the pointed
polyhedral cone of §16. Given rays u with $M(u)>0$, take $u/M(u)$.
In a representation $x=\sum c_u u$ with $c_u≥0$, the convex weights
are $c_u M(u)/M(x)$. Rationality of the rays plays no analytic role.
The Lean theorem starts with the normalized data. It needs no input
triangulation or estimate of the integral.

The proof chooses a maximizing generator, then uses a convex half-space
to prove that its value a is the **maximum on the actual slice**.
On a cone this is the §16 threshold by duality since $K_Y+rM$ pairs
nonnegatively precisely when $H≤rM$. The geometric identification
with the primal effective cone is external to this analytic statement.
The parameter b is the real dimension of the span of
$C ∩ \{H=aM\}$. The maximizing point of height one proves $b≥1$.
Neither the dimension of the height-one section nor a count of all
extreme rays is used as b.

## Simplicial cover and estimate

1. `generator_cover` applies convex Carathéodory on the slice.
   Applying M to a linear relation gives a zero sum of coefficients,
   so the affinely independent subset is linearly independent.
   Extend it to a basis using s. All its coordinates on the small
   convex hull are nonnegative. Scaling back covers x. There are
   finitely many such subsets. This gives the simplicial cover needed
   for the triangulation argument, with possible interior overlaps.
   We only need an upper bound. `full_bound` dominates the indicator
   times the integrand pointwise by a **sum** of nonnegative majorants.
   No disjoint-interior claim or boundary-null argument is required.
2. On one basis put $t=\sum x_i v_i$, $d_i=H(v_i)$, $x_i≥0$.
   Then $M(t)=\sum x_i$. The k vectors with $d_i=a$ belong to the
   actual maximizing face and are independent, so $k≤b$.
   Choose j among them if possible, otherwise choose any coordinate.
   The shear replaces $x_j$ by $y_j=\sum x_i$ and preserves the other
   coordinates. The identity
   $H(t)=a y_j+\sum_i(d_i-a)x_i$ allows us to drop the nonpositive
   summand for j.
3. In the new variables, integrate $e^{a y_j}$ on $(-∞,R]$,
   each remaining critical factor 1 on $[0,1+R]$, and each other
   $e^{(d_i-a)y_i}$ on $[0,∞)$. The product integral is
   $e^{aR}/a$ times $(1+R)^{\max(k-1,0)}$ times
   $\prod_{i≠j,\ d_i<a}1/(a-d_i)$. In particular the case $k=0$
   costs no power of R. The Haar scalar of the coordinate change
   is independent of R. Summation gives the claimed exponent.

## Measure, edge cases and limits

* The [p. 2 convention](https://arxiv.org/pdf/2612.37749v1#page=2)
  gives the dual Picard lattice $\operatorname{Hom}(\operatorname{Pic}(Y),ℤ)$
  covolume one. Thus dt is product Lebesgue measure in a dual lattice
  basis. Under coordinates pairing with a basis of an index-i primal
  sublattice in Pic(Y) modulo torsion, the image lattice has covolume i in coordinate volume,
  so dt becomes coordinate volume divided by i. With normalized ray
  columns V in those coordinates the chart factor is $|\det V|/i$.
  The shear has determinant one. The proof uses Haar uniqueness, so
  no explicit Jacobian is necessary.
* Compare bootstrap `7eae0b1`, [BigSimplexIndex][index] and
  [BigPicardSlice][pic]. The former takes the pushforward normalization
  and an orthant description. The latter identifies the index with
  the integral cokernel cardinality. Their exact mass
  $1/(i(n-1)!\prod_j ℓ_j)$ in rank n is for the quotient measure
  on a single slice. It cannot replace the full integral above.
* `proper_span` gives zero for ambient Haar measure on a cone in a
  proper subspace. For intrinsic measure work in the span instead.
  `zero_cone` proves the height-one slice has no maximum and the
  integral is the mass of the origin. In rank zero that mass is 1
  for product volume by `rank_zero`. No formal negative exponent is
  assigned to the empty slice. Section 16 assumes positive dimension
  and positive maximal slope. I found no correction needed here.
* The [applicability audit][app] also requires the actual cone and
  height data for Y, the translated-box bound (16.1), and the passage
  from points to an enlarged cone. Those steps, disconnected
  stabilizers and the counting theorem remain outside this module.

[index]: https://github.com/rtakloo/formalization/blob/7eae0b1b7083b82db2f805c1741cf98164638e1d/manin/Manin/BigSimplexIndex.lean
[pic]: https://github.com/rtakloo/formalization/blob/7eae0b1b7083b82db2f805c1741cf98164638e1d/manin/Manin/BigPicardSlice.lean
[app]: https://github.com/rtakloo/formalization/blob/7eae0b1b7083b82db2f805c1741cf98164638e1d/manin/docs/GeometryApplicabilityAudit.md
