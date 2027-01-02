# The max metric on the split quadric cover

[Issue #65](https://github.com/rtakloo/formalization/issues/65) ·
[Lean module](../Manin/HomQuadricCanonicalMetric.lean) ·
[Signed canonical cover](IpadHomQuadricCanonicalCover.md)

For the induced max metric the local comparison factor is **one**.
On the open orbit, write $M$ for the projection onto the first row
line along the second. With $\Omega$ the common rational two-form of
#63 and $\sigma$ its dual, the calculation gives

$$
 \|\Omega\|=\bigl(\max_{a,b}|M_{ab}|\bigr)^2,\qquad
 \|\sigma\|=\|s_D\|^2=\bigl(\max_{a,b}|M_{ab}|\bigr)^{-2}.
$$

The first equality concerns the metric norm of a form. Its absolute
value as a differential density is discussed separately below.
`hom_qcm_evaluated` proves both norm equalities using an actual linear
functional on the exterior square and a regular chart expression for
its coefficient. These are results about evaluated cover data.

## Coordinates and signs

Let $k$ be a field, $F$ the fraction field used in #63 and $K$ an
extension of $k$ for evaluation. The metric calculation works with a
nonnegative multiplicative absolute value $K\to\mathbf R$ preserving
zero and one, as in `HomOhcPlaces`. This allows the square of the usual
absolute value at a complex place.

Choose homogeneous rows $p,q$. Put $P=\max_a|p_a|$, $Q=\max_b|q_b|$
and $\Delta=p_0q_1-p_1q_0$. On chart $i=(c,d)$ require $p_c q_d\ne0$.
The frame $e_i=p_cq_d$ of $\mathcal O(1,1)$ and the ordered differential
frame $\theta_i=du_i\wedge dv_i$ use

$$
 m_i=\frac{|p_cq_d|}{PQ},\qquad f_i=\frac{\Delta}{p_cq_d},\qquad
 \epsilon_i=(-1)^{c+d},\qquad a_i=\epsilon_i f_i^2.
$$

| Chart | $u_i$ | $v_i$ | $f_i$ | $\epsilon_i$ |
| --- | --- | --- | --- | --- |
| 00 | $p_1/p_0$ | $q_1/q_0$ | $v_i-u_i$ | $+1$ |
| 01 | $p_1/p_0$ | $q_0/q_1$ | $1-u_i v_i$ | $-1$ |
| 10 | $p_0/p_1$ | $q_1/q_0$ | $u_i v_i-1$ | $-1$ |
| 11 | $p_0/p_1$ | $q_0/q_1$ | $u_i-v_i$ | $+1$ |

`hom_qcm_dual` uses the determinant functional for the basis from #63.
One functional $L$ satisfies $L(\Omega)=1$ and $L(\theta_i)=a_i$ at
the generic point in every chart. `hom_qcm_evaluation` lifts the
coefficient of #63 to the chart algebra and evaluates it there.
Thus $\Omega=a_i^{-1}\theta_i$ off $D$, and
$\sigma=a_i\theta_i^\vee$ extends across $D$ in the cover model.
`hom_qcm_diagonal_zero` identifies its zero locus. The form has a
pole on $D$, so the formula for its norm requires $\Delta\ne0$.

On an overlap with $j=(c',d')$ put
$t=(p_{c'}/p_c)(q_{d'}/q_d)$. Then $e_j=t e_i$ and
$\theta_j=J\theta_i$ with $J=(\epsilon_j/\epsilon_i)t^{-2}$.
`hom_qcm_twist` and `hom_qcm_jacobian` compare these expressions with
the evaluated Laurent monomials and the signed Jacobian of #63.
The only nonzero coordinates required are those selected by the two
charts. This covers all 16 ordered pairs, including points at infinity.
The identities $f_j t=f_i$ and $a_j=J a_i$ still hold on $D$.

## Induced metric and density

`homQcmNorm` gives $\|z e_i^n\|=|z|m_i^n$ for every natural $n$,
in particular $1$ and $2$. `hom_qcm_weight_pos` proves positivity of
$m_i$ on the chart. `hom_qcm_rescale` proves independence of both row
representatives. The diagonal section has coefficient $f_i$ and norm
$|\Delta|/(PQ)$. The chosen inverse-square metric on $\theta_i$ gives
$\|z\theta_i\|=|z|m_i^{-2}$. Its dual gives
$\|z\theta_i^\vee\|=|z|m_i^2$.

The isometry maps $\theta_i^\vee$ to $\epsilon_i^{-1}e_i^2$.
`hom_qcm_square_change` and `hom_qcm_square_section` show compatibility
with the inverse Jacobian and send $\sigma$ to $s_D^2$.
`hom_qcm_isometry` keeps the sign on the vector while taking its
absolute value to one. Since $m_j=|t|m_i$ and $|J|=|t|^{-2}$,
the frame changes preserve the norms of all coefficients.
`hom_qcm_anti_glue` and `hom_qcm_volume_glue` specialize this to
the section and the form on their respective domains.

The density of $|\Omega|$ in the chart is $|a_i|^{-1}|du_i\,dv_i|$.
`hom_qcm_volume` and `hom_qcm_density_change` give the scalar identities

$$
 \|\sigma\|\,|a_i|^{-1}=m_i^2\quad(\Delta\ne0),\qquad
 m_j^2 |J|=m_i^2\quad\text{on the full overlap}.
$$

* `hom_qcm_matrix` uses the previous frame calculation on the open
  orbit. `hom_qcm_section` compares with the actual local norm of
  `homOhcDiagonalSection` in #42.
* `hom_qcm_frames` identifies the norms of all nonzero multiples of
  $\sigma$ with the frame norm of #47. Its affine chart is 11 with
  $p=(u,1)$ and $q=(w,1)$. `hom_qcm_chart` identifies both its matrix
  and its tangent frame coefficient $(u-w)^{-2}$ off the diagonal.
  `hom_qcm_density` recovers the density factor
  $\max(|u|,1)^{-2}\max(|w|,1)^{-2}$ there.

## Adelic height and remaining comparisons

For $c\in k^\times$, the local multiplier for $c\sigma$ is $|c|_v$
by `hom_qcm_sigma`. Rescaling the form by $c$ rescales its dual by
$c^{-1}$. For every adelic point $y$ in `HomOhcAdelicQuadric`,
`hom_qcm_finite` and `hom_qcm_height` use the finite support and
logarithmic product formula from #42 to prove

$$
 -\sum_v\log\|c\sigma(y_v)\|_v
 =2\sum_v\log\max_{a,b}|(y_v)_{ab}|_v=2u(y).
$$

`hom_qcm_pairing` identifies the result on the base orbit with the
pairing of #63. `hom_qcm_product_formula` specializes rescaling
invariance to a number field. `hom_qcm_place` uses the agreement of
the place absolute values with the Haar moduli from #47.
With Borel structures and additive Haar measures supplied at the
completions, `hom_qcm_number_field` invokes #47's existence, nonzero
and restricted-product law theorems. It obtains a nonzero
`HomRmjAdelic` measure and gives `HomRhdMetric` for every such measure
with the exponent computed from $c\sigma$.

The manuscript references are [v1](https://arxiv.org/pdf/2612.37749v1),
(1.7) and its metric convention on pp. 18–19, the coordinate density
and (2.2)–(2.3) on p. 20, and the discussion of (13.1)–(13.2) on
p. 65. Several comparisons remain open.

1. Identify the cover frames with the canonical and Cartier sheaves
   on the scheme and prove compatibility with the group linearization.
   Compare the induced metric with the chosen metrized scheme bundle,
   including its adelic and integral model data. The factor one here
   is specific to the induced max metric. Independent metric changes
   need a separate comparison.
2. Compare the supplied Haar measures and the normalizations of #47
   with the self-dual measures, different, convergence factors and
   global residues of §2. The factors $\kappa_v$ of #47 give integral
   points mass one at almost all places. The global constant of (13.5) remains open.
3. The example supplies no general result under (H), period asymptotic
   or counting theorem. See the table on p. 63 and Remark 14.5 on p. 75
   for the issue with the maximal torus in $\mathrm{SL}_2$.

## Source pins and checks

The iPad source for #63 was `78ba8a720d57635e5791e81f9d256ba0a7e2c879`.
The [#42 module](https://github.com/rtakloo/formalization/blob/920f6cfdb99481a6675a1a0b49c1e06fd7d73599/manin/Manin/HomOrbitHeightCompatibility.lean)
and [#47 module](https://github.com/rtakloo/formalization/blob/2678c5cb303d56bb6209beabd127a9f5c46b0ed2/manin/Manin/HomRestrictedMetricJacobian.lean)
agree with bootstrap `2983eb131a521b759836c1b3aa3e63efa23b583d`.
The dependency check used 72 project modules in scratch storage,
reusing 52 matching compiled prerequisites from #63 and building
the remaining 20 individually. No shared import or register was changed.

I used Lean 4.19.0 (`6caaee842e94`) and Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. With the scratch objects
on `LEAN_PATH`, `lake env lean -j2 Manin/HomQuadricCanonicalMetric.lean`
passed without warnings, as did compilation with `-o` to scratch.
An importing file ran `#check` and `#print axioms` on all 54 public
declarations, including 43 theorems. Only `propext`, `Classical.choice`
and `Quot.sound` occurred. The source scan for `sorry`, `admit`,
`axiom`, `native_decide` and `unsafe` was clean.

A separate Lean check over $\mathbf R$ took $p=(0,1)$ and $q=(1,2)$.
On 10 and 11 the coefficients are $-1$ and $1/4$ with Jacobian
$-1/4$. Both charts give $\|\Omega\|=4$ and $\|\sigma\|=1/4$.
It also checked the sign at $((1,0),(0,1))$ and the zero of $\sigma$
at $((0,1),(0,1))$. Two independent reviewers checked the mathematics,
Lean statements and scope. Full library integration and auditing remain
with the coordinator.
