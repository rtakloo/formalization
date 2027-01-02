# The arithmetic input to the local layer criterion

[Issue #74](https://github.com/rtakloo/formalization/issues/74) · [Lean proof](../Manin/LayerConductorApplication.lean) · [Manuscript v1, §5, pp. 33–34](https://arxiv.org/pdf/2612.37749v1#page=33)

For a number field $K$ put $B=\mathcal O_K$, $D=\mathfrak D_{B/\mathbb Z}$.
At a finite prime $v$ write $O_v$ for the integer ring in $K_v$.
The exact exceptional set for the **arithmetic** statement is finite.
In fact `layer_separation_iff` proves
$$
 \big(\forall x\in K_v\setminus O_v,\ \exists t\in O_v,
       \ \theta_v(tx)\ne 1\big)
   \quad\Longleftrightarrow\quad D\not\subseteq v.
$$
One finite set works for every $x$. The multiplier $t$ may depend on
both $v$ and $x$.

## Normalization and proof

For the unique rational prime $p$ below $v$, take the continuous
embedding $\mathbb Q_p\to K_v$ of [#71](IpadLayerTateAnnihilator.md).
Use $\theta_v=\theta_p\circ\operatorname{Tr}_{K_v/\mathbb Q_p}$,
where $\theta_p(a/p^n)=\exp(2\pi i a/p^n)$. This is the finite
convention of [Tate 1950, §2.2, PDF p. 10](https://sites.math.rutgers.edu/~alexk/2023S572/Tate1950.pdf#page=10).
It uses a single local trace even above a split prime. The same $D_v$,
the multiplier inverse of the local trace dual, occurs in both proofs
below. Neither excludes ramification.

* `layer_htate` takes **all** integral tests on $x$ and yields
  $dx\in O_v$ for every $d\in D_v$. Triviality of the single value
  $\theta_v(x)$ only tests integrality of the trace.
* `layer_hdiff` in [#70](IpadLayerDifferentCompletion.md) gives
  $g_v(d)\in D_v$ for each $d\in D$ under the canonical map.
  In fact `layer_different_completion` proves $D_v=D O_v$ and
  `layer_different_set` accounts for every field-valued multiplier.

`layer_trace_conductor` passes these two arguments directly to
[`cofinite_layer_conductor`](../Manin/LayerConductor.lean). The
imported proof takes one nonzero $d\in D$ and excludes the finitely
many denominators of $d^{-1}$.

For the sharper equivalence, separation means precisely $1\in D_v$.
Indeed every element of the trace dual must then be integral, and the
converse follows by testing `layer_htate` at $d=1$. If $D\subseteq v$,
every generator maps into the maximal ideal of $O_v$. Otherwise one
generator is a unit and $D O_v=O_v$. This identifies the exact bad
set, whose finiteness follows from the cofinite result. Integral $x$
is annihilated by all integral tests at **every** place, since
$D_v\subseteq O_v$. Thus `layer_annihilator_cofinite` gives the full
equivalence with integrality simultaneously for all $x$ away from the
bad set.

## Remaining group data

`layer_trace_localLayer` applies
[`cofinite_localLayer`](../Manin/LayerPlaces.lean) to the same character
and different. For an arbitrary Lie algebra $L$, level $n$, direction
$\xi$, local groups $N_v$, logarithm maps $\ell_v$ and sets $U_v$,
the caller still supplies the following data and proofs.

| Input | Precise scope |
| --- | --- |
| `hξ` | $\xi$ lies in the rational Lie lower central series at level $n$. |
| `hb` | At each $v$ some $a+a=1$ gives [LayerBCH](../Manin/LayerBCH.lean), with remainder in level $n+2$ when the bracket is in level $n+1$. |
| `hi` | $\ell_v(g^{-1})=-\ell_v(g)$ for all $v,g$. |
| `h`, `hh` | A line with $\ell_v(h_v(t))=t(1\otimes\xi)$ for all $v,t$. |
| `P`, `coord`, `hpoly` | A finite family of polynomials over $K$ evaluating to the line coordinates, simultaneously for all $t,i$ at almost all $v$. |
| `hU` | At almost all $v$, every group element with all coordinates integral belongs to $U_v$. |

The next level in this generic result is the logarithmic preimage
of the local Lie level $n+1$. The polynomial coefficients and the two
eventual hypotheses can enlarge the exceptional set. Issue #75 supplies
a separate matrix example. This application does not identify the
general group, prove the adelic product of characters is trivial on
$K$, realize the quotient representation or prove all of Lemma 5.1.

## Verification scope

Reviewed input commits are #70 and the starting iPad tip
`cafe983e95a4d8fe64f9ca3cc0dacb5877d46204`, #71
`a100104459dfe91e308f4487005fcc14261e036e` and bootstrap
`62a92d4ee64b3138d4e0c901fe6e9c26837730b8`.
All 17 transitive Manin input sources matched their pins in the direct
check with Lean 4.19.0 and Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. Commands and results
are recorded on the issue. Shared integration remains separate.
