# The two-variable Brauer input for the split orbit

[Issue 98](https://github.com/rtakloo/formalization/issues/98) ·
[Manuscript v1](https://arxiv.org/abs/2612.37749v1), (13.6)

**Status.** The application in `HomQuadricBrauerAffinePlane.lean` is relative
to two published results of DeMeyer. The file proves the intervening maps,
hypothesis checks and application in Lean. It supplies no Lean proof of
either external theorem.

## Reading the source

I used F. R. DeMeyer, [The Brauer group of polynomial rings][dm],
*Pacific Journal of Mathematics* **59** (1975), no. 2, 391–398, the
publisher's scan. This provides a direct source for both inputs. I could
not verify the original AMS text of Auslander–Goldman cited in #83 and
do not rely on its theorem numbering.

* On [p. 391][dm] the functor is the commutative-ring Brauer group of
  Auslander–Goldman with maps induced by scalar extension. The primed
  group is the kernel of the natural map back to the coefficient ring.
  In #83, `HomQabAz` uses `IsAzumaya`, and `HomQabEqv` stabilizes by
  endomorphism algebras of finite faithful projective modules on each
  side. The quotient `HomQabBr` uses precisely that equivalence.
  `homQabMap` sends the class of A to the class of S ⊗ᵣ A.
  Finite algebras and stabilizing modules admit representatives in the
  universe of R. No comparison with a cohomological Brauer group enters.
* [Theorem 8, p. 396][eight] concerns a commutative von Neumann regular
  ring R. We use only sufficiency. If every maximal residue field is
  perfect, the primed group vanishes. This is the kernel conclusion in
  the bottom row of the proof on p. 396.
  The scan prints S in the final primed expression in that step. The
  displayed row and the stated theorem use R throughout.
  The conclusion concerns the natural maps. An abstract group isomorphism alone
  would give no such conclusion. We use the augmentation x ↦ 0.
  `HomQapDeMeyerEight` states this kernel version.
* [Theorem 6, p. 395][six] gives injectivity from the polynomial ring
  over a domain R into the rational function field over its fraction
  field K when K is an algebraic number field. `HomQapDeMeyerSix` takes
  two indeterminates and uses the fraction field of R[s][q] as K(s,q).
  Indeed each fraction of polynomials over K can have its coefficient
  denominators cleared in both numerator and denominator. This target
  has **both** variables inverted in the sense of taking all rational
  functions.

## Where Lean uses the hypotheses

1. Every field is von Neumann regular by taking the inverse, including
   the zero case. For a characteristic-zero field its map into each
   maximal residue field is injective, giving characteristic zero and
   hence perfection. Apply this to F and Frac(F[s]). The latter need
   not be a number field. For a polynomial class b, subtract the
   constant class of b at zero. Functoriality and evaluation of constants
   put the difference in the zero kernel. This proves both line inputs.
2. Take R = K = F in Theorem 6. The inclusion of F[s] into Frac(F[s][q])
   is injective, so it extends to F(s). Evaluating the outer polynomial
   at q gives a map F(s)[q] → Frac(F[s][q]). In `hom_qap_factor` the
   composite agrees on coefficients and q with the full fraction map.
   Equal Brauer images already over F(s)[q] therefore have equal images
   in the full field. This proves `HomQabGeneric F` without using Theorem
   6 over F(s).
3. `hom_qap_inputs` feeds precisely these three results to
   `hom_qab_plane_constant`. Evaluation of both variables at zero gives
   a left inverse, so `hom_qap_plane` gives bijectivity of the actual
   constant map. `hom_qap_constant` then recovers every class on the
   affine orbit from the origin via #83's patching proof.
4. `hom_qap_split_brauer` uses #83's actual quotient and normalized evaluation
   together with #82's kernel measure on a fundamental domain. For the
   specified residue, torus Haar measure, measurable homomorphic section
   of Log and fundamental domain, #82 proves mass one. It also supplies
   such data in `hom_qtm_number_field`. Uniqueness of the orbit sum
   identifies the actual quotient sum with one. The local additive
   characters remain arbitrary inputs. There is no construction of
   canonical invariant maps, assertion about nonsplit varieties, or
   general proof of (13.6).

## Revisions used

* #81 `ef277b4c5018270c43966500cfe1a95229ce0e1d` identifies the split orbit.
* #82 `9a7912380cfe699a56d71060fa76f38d99ecea35` gives the mass.
* #83 `3a3ba6702ca367b0033b02a7953869e115cc4bc7` supplies the Azumaya construction.

[dm]: https://msp.org/pjm/1975/59-2/pjm-v59-n2-p08-s.pdf#page=2
[six]: https://msp.org/pjm/1975/59-2/pjm-v59-n2-p08-s.pdf#page=6
[eight]: https://msp.org/pjm/1975/59-2/pjm-v59-n2-p08-s.pdf#page=7
