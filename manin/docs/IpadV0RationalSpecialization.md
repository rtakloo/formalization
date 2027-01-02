# Rational specialization of the truncated Vojta inequality

[Issue 104](https://github.com/rtakloo/formalization/issues/104) ·
[Lean deductions](../Manin/V0RationalSpecialization.lean) ·
[Manuscript v1, Appendix A, pp. 166–167](https://arxiv.org/pdf/2612.37749v1#page=166)

**Conditional result, keep open.** `Manin.V0.specialize` proves the
rational inequality for **supplied** smooth projective and regular chart
data and specified models, relative to `TheoremA G`. The latter is a
translation of the one literature input. Identifying the translation
with the source across library versions and supplying the requested
geometric instance are outstanding. No claim of (G) follows.

## Pinned source

I rechecked [Main.lean, 45–65][main] and [Statements.lean][defs] of
openai/math family 383 at `d8a83e95f2784780115951f4e26343f0de305676`.
The signature of `OAI.NumberTheory.Vojta.truncated_height_inequality`
is also in [Statements, 292–303][sig]. These are the solution files.
The [previous source audit](IpadV0SourceAudit.md) records the distinct
challenge locators, 282–292 for the statement and 182–204 for the
count. I did not rebuild the solution with its newer toolchain or import
its proof into Lean 4.19.0.

The local predicate quantifies over a number field, integral scheme
smooth and proper over it, normal crossings ideal, big line, proper
counting model, degree cap at least one and positive tolerance. The set
is closed, proper and contains the support. It precedes both heights.
Only after their Weil witnesses does the additive constant appear.
The inequality must then hold for every algebraic point off that set
and **every** presentation of its minimal field of degree at most the cap.

## Deductions checked in the local library

* `Data` specifies the morphism and projective embedding property, the
  counting model and the two lines. A regular parameter system on each
  stalk and an eventual lower bound on section dimensions are explicit
  inputs. The latter implies the required frequent bound for the actual
  sheafified tensor powers. For the unit ideal, `unit_crossings` maps the
  top ideal to the top ideal on a containing affine open, takes the
  identity étale map, and uses the empty subproduct of the parameters.
  `empty_support` computes the ideal-sheaf support. A hit would put a
  reduction in the closure of the image of the empty set. `count_unit`
  proves zero without making any choice of reduction or of good primes.
* `rational` extends an actual morphism from Spec k to the algebraic
  closure and descends it to the bottom intermediate field. It proves
  minimality by the bottom property. Support is unchanged because Spec k
  has a single point. `degree_one` uses the rank over k. The bottom
  field is isomorphic to k as a rational algebra. Transport of the
  absolute discriminant and absolute degree, followed by cancellation
  of the positive degree, gives `disc_rational`.
* `unique_descent` first uses minimality in both directions. Agreement
  after the dominant map from the algebraic closure then gives equality
  of the two morphisms by reducedness and separatedness. Consequently
  `weil_absolute` has **one comparison constant zero**, simultaneously
  for every point and every descent. Its arbitrary branch at points
  without a presentation never enters the inequality.
* For a specified proper line model, choose actual local frames at the
  stalks. `value` takes a restriction to the intersection, inverts the
  frame trivialization there and evaluates the resulting germ.
  `IsOrder` tests the vector of coordinate one against integral frames
  over the completed valuation ring. Its quotient is 1 divided by the
  frame coordinate, with multiplicative valuation of exponent −n.
  The numerator in `relative` adds n log Nw at finite places and
  subtracts log of the metric scale with the usual infinite-place
  multiplicities. `height_conversion` simplifies the norm of the image
  of 1 and cancels the absolute degree. The resulting **relative**
  sum is on the canonical copy of k inside the algebraic closure.
* `specialize` takes the cap one and multiplies by [k : ℚ]. It yields
  $h_K(x) ≤ ε h_A(x) + \log |d_k| + [k : ℚ]C$.
  `transport` composes the model's generic-fibre identification with
  the inverse of the supplied log-to-canonical isomorphism. For fixed
  alternative rational heights with uniform discrepancies bounded by
  b and c, `compare` adds b + εc to the relative constant with the
  **same** exceptional set.

## What is still needed

1. The local `Geometry` exposes the source determinant-of-differentials
   predicate and divisor-line predicate as parameters. Only their
   intended source interpretations are licensed. No theorem for
   arbitrary interpretations is asserted. The chosen log line uses
   the source's choice pattern. Its isomorphism to the canonical line
   is supplied, not definitional. The local crossing test uses extension
   along the stalk map. The source takes the stalk of a comapped ideal.
   For the identity and the unit both give the unit. A library comparison
   of those constructions is absent.
2. The local frames express bijectivity on every smaller open. The
   source uses over-site isomorphisms, stalk bases and stalkwise
   generators. One must relate those presentations, the two pullback
   adjunctions, restriction of sections, orders and metric continuity
   before invoking the imported theorem literally. In particular the
   choice of order and the finite-support sum alone do not prove
   existence, uniqueness or finite support for the model lattices.
   The source's own auxiliary results have not been transported.
3. No particular compactification, regular charts, section-growth
   certificate or integral models have been constructed here. To use
   the paper's fixed adelic heights, identify the relative sum over
   the bottom copy with the one over k, transport the local data, and
   establish the two uniform metric bounds. The last theorem uses
   those bounds explicitly. These are essential gaps for the requested
   instance and for applying (18.1) to a variety in the paper.

[main]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Main.lean#L45-L65
[defs]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Statements.lean
[sig]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Statements.lean#L292-L303
