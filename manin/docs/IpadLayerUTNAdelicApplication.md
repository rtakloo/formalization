# A second-layer representation of the adelic unitriangular group

[Issue #97](https://github.com/rtakloo/formalization/issues/97) ·
[Lean module](../Manin/LayerUTNAdelicApplication.lean) ·
[Manuscript v1, §5, pp. 33–34](https://arxiv.org/pdf/2612.37749v1#page=33)

Let $K$ be a number field and $m=n+3$ with $n\ge 0$. Use zero-based
matrix indices and write $U=\mathrm{UT}_m$, $x=g_{01}$, $y=g_{12}$ and
$z=g_{02}$. The result is for **one representation of $U(\mathbb A_K)$
and one unit vector, simultaneously at every finite place**. For every
Borel probability $\lambda$ on $U(K_v)$, `layerUa_contraction` gives

$$
 \left\|\int_{U(K_v)} R(\iota_v(g))\,\Phi\,d\lambda(g)\right\|^2
 \le \sup_{u\in K_v}\lambda\{g:x(g)-u\in\mathcal O_v\}.
$$

There is no spectral input, global quotient hypothesis, or assumption
on integrability of the orbit. `layerUa_strict` constructs a Borel
probability for which the squared norm is exactly $1/2$.

## The group and Haar normalization

`LayerUaGroup` is the product of all archimedean groups and Mathlib's
restricted product at the finite places, with the subgroups
$U_v^0=U(\mathcal O_v)$ of [#90](IpadLayerUTNIntegralLocal.md).
`layerUa_topological` and `layerUa_locallyCompact` give the topological
group and local compactness. The full integral finite box is compact
and open by `layerUa_compact` and `layerUa_open`.
`layerUaAt` inserts $g$ at $v$ and identities elsewhere. Its continuity
follows by factoring through the stage allowing a nonintegral entry at
$v$ alone. The coordinate at $v$ recovers $g$ by `layerUa_insert_self`.

For $r=\binom{m}{2}$, put $s_v=(\mathrm{N}\mathfrak d_v)^{-r/2}$
where $\mathfrak d_v$ is the local different. The measure $\nu_v$ of
[#92](IpadLayerUTNMeasureComparison.md) is the pushforward of the
product of the trace-normalized additive measures in either entry or
exponential coordinates. Its mass on $U_v^0$ is $s_v$. Here
$\mathcal O_v^\perp=\mathfrak d_v^{-1}$ in the trace pairing, with
reciprocal masses on the two lattices. Thus $s_v=1$ off the different.

Choose one compact box $B_\infty$ with nonempty interior in the
archimedean group, and use mass one for it in the archimedean factor.
`layerUaHaar` scales Borel Haar on the full group to give
$B_\infty\times\prod_v U_v^0$ mass $\prod_v s_v$. The product runs
over the finite support of the different. `layerUa_haar` and
`layerUa_mass` verify invariance and normalization. With
$C_v=\{g:g_\infty\in B_\infty,\ g_w\in U_w^0\ (w\ne v)\}$,
`layerUa_haar_projection` proves the following equality of measures
on the entire local group, including at primes of the different.

$$
 (\operatorname{pr}_v)_*(\mu|_{C_v}) =
 \left(\prod_{w\ne v}s_w\right)\nu_v .
$$

Indeed $C_v$ is invariant under $\iota_v(U(K_v))$. The projected
measure is left invariant, and the mass of $U_v^0$ determines it by
Haar uniqueness. This is a local compatibility statement. The
archimedean box sets a scale here and no comparison with the paper's
archimedean self-dual measure is asserted.

## The inducing character and Hilbert space

Use the open subgroup

$$
 H=\{g\in U(\mathbb A_K): x(g_v),y(g_v)\in\mathcal O_v
                 \text{ at every finite }v\}.
$$

The other entries and all infinite components are free. For $h\in H$
set $\chi(h)=\prod_{v\nmid\infty}\theta_v(z(h_v))$ using the positive
finite trace characters of [#74](IpadLayerConductorApplication.md).
The product has finite support away from $1$ since the matrix is
integral almost everywhere. `layerUa_entry_mul` computes

$$
 z(hk)=z(h)+z(k)+x(h)y(k).
$$

The last term is integral at every finite place, so the character
kills it even at ramified places. This proves multiplicativity in
`layerUaCharacter`. It has norm one and trivial restriction to the
open subgroup with all finite entries integral
(`layerUa_character_norm` and `layerUa_kernel_nhds`).

Write $G=U(\mathbb A_K)$ and $X=G/H$ for the left cosets. The space is
discrete and its counting measure is invariant under the permutation
$x\mapsto gx$ by `layerUa_quotient_discrete` and
`layerUa_count_preserving`. Fix representatives $a(x)$ with $a(H)=1$.
On $\ell^2(X,\mathbb C)$ put

$$
 (R(g)f)(x)=
   \chi\!\left(a(x)^{-1}g\,a(g^{-1}x)\right) f(g^{-1}x),
 \qquad \Phi=\mathbf 1_{\{H\}}.
$$

`layerUa_transition_mul` proves the cocycle law. `layerUaInduce`
uses it to construct a homomorphism into the group of complex linear
isometric equivalences. For continuity each basis vector is fixed on
a conjugate neighborhood of the identity. Approximation by finite
partial sums and isometry then give joint continuity on the group
times the Hilbert space. `layerUa_local_continuous` restricts to a
place, where second countability and the constant norm imply Bochner
integrability for every finite Borel measure (`layerUa_integrable`).

## Relation to Lemma 5.1 and (5.2)

`layerUa_vector_norm` and `layerUa_fixed` give a unit vector fixed
whenever all finite entries are integral. Each $h\in H$ acts on that
vector by $\chi(h)$. In particular the second lower central layer has
$x=y=0$, so `layerUa_layer_phase` gives the product character there.
`layerUa_local_phase` specializes to $\theta_v(z)$ at a single place.
For $k=2$, [#85](IpadLayerUTNContraction.md) identifies the leading log
entry with $z$ on that layer. With $\ell(X)=X_{02}$ and $\xi=E_{12}$,
`layerUTN_entry_function` gives (5.2) as
$\ell([\log(g),\xi])=x(g)$. This is additive and nonzero over $K$ by
`layerUTN_entry_add` and `layerUTN_entry_nonzero`.

* `layerUa_good_contraction` applies `layerUTN_entry_contraction`
  of #85 away from the different. The coset events are open by
  `layerUn_coset_open`.
* `layerUa_local_orthogonal` works at **every** finite place. If
  $x(g)-x(g')\notin\mathcal O_v$ then $\iota_v(g^{-1}g')\notin H$.
  The two translates of $\Phi$ are supported on distinct cosets.
  At the remaining places `layerUa_contraction` uses this directly
  with `norm_integral_sq_le_coset_sup`.
* `layerUaLaw` is $P_v=s_v^{-1}\nu_v|_{U_v^0}$, a probability by
  `layerUa_law_eq` and `layerUa_law_probability`. Take
  $a=1+tE_{01}$ with $\theta_v(t)\ne 1$, so $t\notin\mathcal O_v$.
  The two halves of $\lambda=(P_v+(L_a)_*P_v)/2$ average to $\Phi$
  and $R(\iota_v(a))\Phi$ before weighting. These unit vectors are
  orthogonal, giving the claimed $1/2$ by `layerUa_pair_norm`.

The model uses left induction, a finite trace character with trivial
infinite part, and a discrete quotient by an open subgroup. It makes
no identification with right translation on
$U(K)\backslash U(\mathbb A_K)$ or with the paper's character of
$\mathbb A_K/K$. The automorphic quotient, its volume and Fourier
decomposition, and the general unipotent assertion remain separate.

## Reproducibility

| Input | Revision |
| --- | --- |
| #85 | `be03b6621c9d96882295b3608b344357ccd4d605` |
| #90 | `2bb9aadf730748f306c2f7c0cbf9adcb84b8ab1b` |
| #92 | `73e06ff53efc8759fcb620431c94526d388a9729` |
| iPad starting tip | `63d49f21c5ef7b04d7b85acec00b2a938324a964` |
| Bootstrap at claim | `7eae0b1b7083b82db2f805c1741cf98164638e1d` |
| Mathlib | `c44e0c8ee63ca166450922a373c7409c5d26b00b` |

Lean 4.19.0. The issue records direct module, type and dependency checks,
independent reviews and the integration request. Shared imports and
registers remain with bootstrap.
