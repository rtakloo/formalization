import QuadraticTwists.RankMixedBound
import QuadraticTwists.SimpleZeroResults

/-! # Theorem 21.1 with the mixed trace estimate supplied

`SimpleZeroResults` states Theorem 21.1 and its rank-one applications
under four proof obligations.  Three of them -- the two coefficient
limits and the differentiated first trace -- are discharged there.  The
fourth, `MixedTrace`, is `RankMixedBound.mixed_all`.  Substituting it
leaves the premises of §§5-8 and 20-21, together with `RankSeparated`,
the lattice counting of §8 that §§6-8 also assume.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve Filter Topology DiffTrace

variable (J : ℕ → Instance) (R : Transfer.Inputs (fun k => (J k).F))
    (E : PrimeEstimates) (H : Petersson.Inputs) (Hh : SecondStart.Hecke)
    (D : Transfer.Ramanujan) (st : StirlingRatio) (L : RankFirst.Lau) (hs : GaussianShift)
    (hc : ∀ I, Functional.RealCoefficients I)
    (Hs : RankReduction.SplitInputs) (Hi : Arithmetic.StationaryPhase.Rank.Inputs)
    (hdiv : Arithmetic.Cost.DivisorBound) (hsep : RankSeparated)
    {δ m : ℝ} (hd : 0 ≤ δ) (hm : 0 < m)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ m*K (J k)^δ)
    (G : Rank.Legendre) (rule : Residue.Leibniz) (hd' : δ < 1/2)

include R E H Hh D st L hs hc Hs Hi hdiv hsep hd hm hw hq rule hd'

/-- **Theorem 21.1.**  The lower bound on the proportion of the given
order and the upper bound on the higher orders, with every obligation of
§21.1 supplied except the lattice counting of §8. -/
theorem rank_theorem (n : ℕ) (b : ℕ → ℝ) (hb : Tendsto b atTop atTop)
    (hsgn : ∀ᶠ k in atTop, sign (J k).F (J k).D = (-1:ℂ)^n) :
    bothLower J (rankSet J n b)
        (G.S n (Residue.length δ)/(1+G.S n (Residue.length δ))) ∧
      limsup (upperMass J (highOrder J n)) atTop ≤
        1/(1+G.S n (Residue.length δ)) :=
  rank_lower_upper J R E H Hh D st L hs hc hd hm hw hq G rule hd'
    (first_coefficients_hold J E hd hm hw hq) (mixed_coefficients_hold J E hd hm hw hq)
    n b hb hsgn (mixed_all J Hs Hi hdiv hsep hw n hsgn)

/-- **The rank-one application**, with the same substitution. -/
theorem derivative_theorem (he : RankTail.Bonnet G)
    (neg : ∀ k, sign (J k).F (J k).D = -1) :
    (∀ b : ℕ → ℝ, Tendsto b atTop atTop →
      bothLower J (derivativeSet J b) (1 - ((3+3*δ)/(4+δ))^3)) ∧
    (∀ ε : ℝ, 0 < ε → bothLower J (powerSet J ε) (1 - ((3+3*δ)/(4+δ))^3)) :=
  derivative_lower J R E H Hh D st L hs hc hd hm hw hq G he rule hd'
    (first_coefficients_hold J E hd hm hw hq) (mixed_coefficients_hold J E hd hm hw hq)
    neg (mixed_all J Hs Hi hdiv hsep hw 1
      (Eventually.of_forall fun k => by rw [pow_one,neg]))

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
