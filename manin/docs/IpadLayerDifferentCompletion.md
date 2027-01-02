# The global different at one finite completion

[Issue #70](https://github.com/rtakloo/formalization/issues/70) · [Lean proof](../Manin/LayerDifferentCompletion.lean) · [Trace dual and normalization](IpadLayerTateAnnihilator.md)

For any number field $K$ and any height-one prime $v$ of $B=\mathcal O_K$,
let $p$ be the rational prime below $v$, $g:K\to K_v$ the canonical embedding,
and $O_v$ the valuation ring. Put
$$
 C_v=\{x\in K_v:\operatorname{Tr}_{K_v/\mathbb Q_p}(tx)\in\mathbb Z_p
       \text{ for every }t\in O_v\},\qquad
 D_v=\{y\in K_v:yC_v\subseteq O_v\}.
$$
The file proves **$D_v=\mathfrak D_{B/\mathbb Z} O_v$**, including at
ramified places. The local definition comes from #71 and is independent
of the global ideal and the character.

* `layer_hdiff` has exactly the order and target of the `hdiff` premise
  of [LayerConductor](../Manin/LayerConductor.lean) and
  [LayerPlaces](../Manin/LayerPlaces.lean), specialized to `layerDifferent`.
  Each $d\in\mathfrak D_{B/\mathbb Z}$ maps into $D_v$.
* `layer_different_localize` factors the map through $B_v$ and identifies
  the two extensions of the ideal to $O_v$. Here $B_v$ denotes localization
  at the prime $v$, before completion.
* `layer_different_completion` is the equality of ideals in $O_v$.
  `layer_different_set` also proves that every multiplier in the original
  field-valued definition is integral. Neither statement has a residual
  trace, projection, approximation or different hypothesis.

## Source check

I checked both editions linked in [SectionFive](SectionFive.md).

1. Andrew V. Sutherland, [MIT 18.785, Fall 2019, Lecture 12](https://math.mit.edu/classes/18.785/2019fa/LectureNotes12.pdf#page=1),
   16 October 2019. Definition 12.2, p. 1, gives the multiplier inverse
   of the trace dual. Proposition 12.3, p. 2, concerns localization in
   the base. Proposition 12.4, p. 2, gives the equality after completion
   at **one** prime $\mathfrak q\mid\mathfrak p$. In the lecture's AKLB
   notation use $A=\mathbb Z$, fraction field $\mathbb Q$, extension
   field our $K$, integral closure $B$. The base is Dedekind and the
   extension is finite separable. The proof uses the finite étale
   algebra $K\otimes_{\mathbb Q}\mathbb Q_p=\prod_{w\mid p}K_w$
   and its lattice of integers. Its trace is the **sum** over the factors.
2. Serge Lang, [*Algebraic Number Theory*, Springer, GTM 110, 1986](https://www.math.toronto.edu/~ila/Lang%20--%20Algebraic%20number%20theory.pdf#page=74),
   Ch. III §1, Propositions 6–7, pp. 60–61 (PDF 74–75). Proposition 6
   first allows localization in the base. For Proposition 7 take the DVR
   $\mathbb Z_{(p)}$, with integral closure $B\otimes\mathbb Z_{(p)}$.
   This ring may still have several primes. Choose the prime induced by
   $v$. The completions are $\mathbb Z_p$ and $O_v$. Lang compares orders
   of differents using the sum of traces and approximation at the places
   above $p$. Neither comparison requires an unramified extension.

The Lean localization lemma concerns the subsequent choice of $v$ in
$B$. It does not assert either source's general base-localization theorem.
The following direct proof works in Mathlib's valuation completion. It
avoids needing the whole tensor product decomposition or a separate
identification with an abstract ideal-adic completion.

## Proof and checks on the two inclusions

Let $b_i$ be the global integral basis and $b_i^*$ its trace-dual basis.
Write $T$ and $T_v$ for the global and local traces. The continuous
$\mathbb Q_p$-algebra structure, finite dimension and spanning by the
$g(b_i)$ come from #71.

**Into the local different.** The matrices of the global embeddings on
the two bases pair to the identity by trace duality. The number of
embeddings equals the degree, so the reverse product is also the
identity. The embeddings of the chosen completion into an algebraic
closure restrict injectively to global embeddings by the spanning
property. Orthogonality therefore gives, in this single field,
$$
 x=\sum_i g(b_i^*)\,T_v(g(b_i)x).
$$
Here scalars enter through the constructed $\mathbb Q_p$-map.
No surjectivity of restriction is needed. For $x\in C_v$ all the
coefficients are integral. Each $db_i^*$ is a global integer by the
fractional ideal description of the different. This proves `layer_hdiff`.
All denominators outside $v$ map to units, giving the localization
factorization and the ideal inclusion.

**A projection onto one place.** For each $i$ choose
$q_{ni}\in\mathbb Z[1/p]$ tending to $T_v(g(b_i^*))$ and put
$z_n=\sum_i q_{ni} b_i$. In $\mathbb Q_p$, for every $x\in K$,
$$
 T(xz_n)\longrightarrow T_v(g(x)),\qquad
 T(xz_n^2)\longrightarrow T_v(g(x)).
$$
The first limit expands $x$ in the dual basis. For the second, sum
$q_{ni}T(xb_i z_n)$ over $i$, apply the first limit and take the trace
of the local expansion above. Applying the difference of the limits to
$x=b_i^*$ shows that each coordinate of $z_n^2-z_n$ tends to zero.
The integral basis has an integral multiplication table, so each such
coordinate is in $\mathbb Z[1/p]$. Eventually they are all in
$\mathbb Z_p$, hence in $\mathbb Z$. Integrality of $z_n^2-z_n$
implies integrality of $z_n$ by the monic polynomial $X^2-X$.
This gives `layer_projector`, an approximation of the **trace functional**.

**Back to the extended ideal.** For $a$ in the global trace dual and
$b\in B$, the traces $T(abz_n)$ are eventually integral. Their limit
$T_v(g(ab))$ is in $\mathbb Z_p$. To test every $t\in O_v$, the proof
establishes density of $B$ there. Factor the denominator ideal of a
locally integral global element to obtain a denominator outside $v$.
A residue inverse and finite geometric sums approximate its inverse.
Density of $K$ in $K_v$ then suffices. Continuity and closedness extend
the trace bound to every $t$. Finally the product of the global different and the
trace dual of $B$ is the unit fractional ideal. Multiplying a decomposition
of $1$ by any $y\in D_v$ shows that $y$ lies in the extended ideal.

## Scope and pins

The comparison is unconditional within the number-field setting. The
cofinite application is #74. No representation or general unipotent
group from v1 Lemma 5.1 is identified here. The starting pins are iPad
`9811450438295f4f081044d065f5026ed8029ab7` and bootstrap
`ddcdc75b7f460000bef9cd99ad6546095fc1422d`. The proof imports #71
at `a100104459dfe91e308f4487005fcc14261e036e`. Targeted checks use
Lean 4.19.0 and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`
with staged dependencies. The issue records commands and results.
