# The finite trace character and its annihilator

[Issue #71](https://github.com/rtakloo/formalization/issues/71) · [Lean file](../Manin/LayerTateAnnihilator.lean)

For a number field $K$, a finite place $v$ above $p$, and any $x\in K_v$,
`layer_annihilator` proves
$$
  (\forall t\in O_v,\ \theta_v(tx)=1)
    \quad\Longleftrightarrow\quad x\in D_v^{-1}.
$$
Here $O_v$ is `v.adicCompletionIntegers K` and the field is
`v.adicCompletion K`. The right side means that $xd\in O_v$ for every
$d\in D_v$. This holds at **every** finite place. The statement about
the kernel on a single input is $\theta_v(x)=1$ iff
$\operatorname{Tr}_{K_v/\mathbb Q_p}(x)\in\mathbb Z_p$.

## Source and sign

* [Manuscript v1, §5, pp. 33–34](https://arxiv.org/pdf/2612.37749v1#page=33)
  uses the standard additive character of $\mathbb A/F$. This passage
  does not itself specify the exponential sign. I followed the finite
  convention in [SectionFive](SectionFive.md) and the cited thesis.
* John Tate, *Fourier Analysis in Number Fields and Hecke's Zeta-Functions*,
  Princeton thesis (1950), [§2.2, PDF p. 10, printed (2.03)](https://sites.math.rutgers.edu/~alexk/2023S572/Tate1950.pdf#page=10).
  In Case 2, take a rational representative $\lambda(y)$ with $p$-power
  denominator congruent to $y$ modulo $\mathbb Z_p$, well defined modulo
  $\mathbb Z$. Compose with the local trace and use the **positive**
  exponential. The infinite convention has the opposite sign. The
  annihilator assertion is the last lemma there, cited as Lemma 2.2.3
  in SectionFive (the label is compressed in the scan). Its test
  character must be trivial on the whole integer ring.
* Andrew V. Sutherland, [MIT 18.785, Fall 2019, Lecture 12, Definition 12.2, p. 1](https://math.mit.edu/classes/18.785/2019fa/LectureNotes12.pdf#page=1)
  defines the different by the inverse of the trace dual.
  In the local specialization the base ring is $\mathbb Z_p$, the
  extension is finite separable in characteristic zero, and its integer
  ring is the valuation ring $O_v$. The Lean definitions use the displayed
  trace and multiplier tests directly. They do not require an abstract
  identification of integral closures or a global different as input.

## Construction in Lean

1. `rationalPrimeBelow v` is determined by contraction to $\mathbb Z$.
   In `layer_padic_exists`, the image of $p$ has norm less than one, and
   every rational with denominator prime to $p$ in reduced form maps
   inside the unit ball. Scaling differences by powers of $p$ gives
   uniform continuity for the induced $p$-adic metric. Extension from
   the dense rationals produces the continuous field embedding.
   This avoids an isometry assumption for the two normalizations.
   Density of $\mathbb Z$ in $\mathbb Z_p$ gives `layer_base_integral`.
2. The images of a global integral basis span a finite-dimensional,
   hence closed, $\mathbb Q_p$-subspace containing the dense copy of
   $K$ (`layer_spans`). This proves `layerPadicFinite`. The trace
   `layerTrace` is the continuous algebra trace of this finite extension.
   The associated algebra and module instances are local to the file.
3. `layerRationalCharacter` reuses the witness from
   `Manin.exists_standard_padic_character` in `PadicCharacter.lean`,
   also used by `PadicStandard.lean`.
   `layer_character_sign` gives $\exp(2\pi i a/p^n)$ on $a/p^n$
   for $a\in\mathbb Z$, $n\in\mathbb N$. Composing with the trace
   gives the continuous, norm-one additive character
   `layerTraceCharacter`. Surjectivity of trace supplies a preimage
   of $1/p$ witnessing nontriviality.
4. Write $C_v=\{x:\operatorname{Tr}(tx)\in\mathbb Z_p\ \forall t\in O_v\}$
   and $A^*=\{d:dA\subseteq O_v\}$. The definitions
   `layerCodifferent`, `layerPolar`, `layerDifferent` implement
   $C_v$, $A^*$ and $D_v=C_v^*$ independently of the character.
   To see $C_v^{**}=C_v$, take $x\notin C_v$. For every $y\in C_v$,
   $y/x$ lies in the maximal ideal, since otherwise $x/y$ would be
   integral and $x$ would lie in $C_v$. Discreteness makes
   $\pi^{-1}x^{-1}$ a multiplier of $C_v$ into $O_v$ that fails on
   $x$. The proof covers zero separately. The rational character's
   kernel now gives both inclusions.

## Interface and limits

`layer_htate` supplies the exact `v, x, all integral t, d, d ∈ D_v`
order in [LayerConductor](../Manin/LayerConductor.lean).
`layer_conductor_of_different` applies that theorem with only the
global image condition `hdiff` left for #70. The all-place local result
and the eventual statement about nonintegral $x$ have different scopes.
This file constructs neither an adelic product trivial on $K$ nor the
manuscript's group representation or full Lemma 5.1.

I used iPad `9811450438295f4f081044d065f5026ed8029ab7` at claim time
and a read-only dependency overlay from bootstrap
`ddcdc75b7f460000bef9cd99ad6546095fc1422d` with Lean 4.19.0 and Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. The checks target this
file and its imported declarations. No shared integration or full build
is implied.
