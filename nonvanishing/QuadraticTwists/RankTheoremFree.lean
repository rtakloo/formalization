import QuadraticTwists.RankMixedFree
import QuadraticTwists.SimpleZeroResults

/-! # Theorem 21.1 with the lattice counting of §8 proved

`RankFinal` states Theorem 21.1 under `RankSeparated`. That premise is
now a theorem of §§6-8, so the statements below carry the premises of
§§5-8 and 20-21 and the Mellin contour input, and assume no separation.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve Filter Topology DiffTrace

variable (J : ℕ → Instance) (R : Transfer.Inputs (fun k => (J k).F))
    (E : PrimeEstimates) (H : Petersson.Inputs) (Hh : SecondStart.Hecke)
    (D : Transfer.Ramanujan) (st : StirlingRatio) (L : RankFirst.Lau) (hs : GaussianShift)
    (hc : ∀ I, Functional.RealCoefficients I)
    (Hs : RankReduction.SplitInputs) (Hi : Arithmetic.StationaryPhase.Rank.Inputs)
    (Hm : Arithmetic.MellinBounds.Inputs)
    (hdiv : Arithmetic.Cost.DivisorBound)
    {δ m : ℝ} (hd : 0 ≤ δ) (hm : 0 < m)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ m*K (J k)^δ)
    (G : Rank.Legendre) (rule : Residue.Leibniz) (hd' : δ < 1/2)

include R E H Hh D st L hs hc Hs Hi Hm hdiv hd hm hw hq rule hd'

/-- **Theorem 21.1**, with every obligation of §21.1 supplied. -/
theorem rank_theorem_free (n : ℕ) (b : ℕ → ℝ) (hb : Tendsto b atTop atTop)
    (hsgn : ∀ᶠ k in atTop, sign (J k).F (J k).D = (-1:ℂ)^n) :
    bothLower J (rankSet J n b)
        (G.S n (Residue.length δ)/(1+G.S n (Residue.length δ))) ∧
      limsup (upperMass J (highOrder J n)) atTop ≤
        1/(1+G.S n (Residue.length δ)) :=
  rank_lower_upper J R E H Hh D st L hs hc hd hm hw hq G rule hd'
    (first_coefficients_hold J E hd hm hw hq) (mixed_coefficients_hold J E hd hm hw hq)
    n b hb hsgn (mixed_all_free J Hs Hi Hm hdiv hw n hsgn)

/-- **The rank-one application**, with the same substitution. -/
theorem derivative_theorem_free (he : RankTail.Bonnet G)
    (neg : ∀ k, sign (J k).F (J k).D = -1) :
    (∀ b : ℕ → ℝ, Tendsto b atTop atTop →
      bothLower J (derivativeSet J b) (1 - ((3+3*δ)/(4+δ))^3)) ∧
    (∀ ε : ℝ, 0 < ε → bothLower J (powerSet J ε) (1 - ((3+3*δ)/(4+δ))^3)) :=
  derivative_lower J R E H Hh D st L hs hc hd hm hw hq G he rule hd'
    (first_coefficients_hold J E hd hm hw hq) (mixed_coefficients_hold J E hd hm hw hq)
    neg (mixed_all_free J Hs Hi Hm hdiv hw 1
      (Eventually.of_forall fun k => by rw [pow_one,neg]))

/-- **Proposition 21.2**, in the monomial form of `TestData`: the two
harmonic limits against every local Hecke mode, with all four
obligations of §21.1 supplied. -/
theorem moments_free (n : ℕ)
    (hsgn : ∀ᶠ k in atTop, sign (J k).F (J k).D = (-1:ℂ)^n)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) {a : ℝ}
    (ha : 0 < a) (ha' : a < Residue.length δ) : TestData J P a n :=
  harmonic_modes J E Hh st hd hm hw hq n (first_all J H L hs hc hw n hsgn)
    (mixed_all_free J Hs Hi Hm hdiv hw n hsgn)
    (first_coefficients_hold J E hd hm hw hq)
    (mixed_coefficients_hold J E hd hm hw hq) P hp ha ha'

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
