import QuadraticTwists.SimpleZeroPrimeSum
import QuadraticTwists.SimpleZeroMixedGate
import QuadraticTwists.SimpleZeroBridge
import QuadraticTwists.RankFirstBound

/-! §21. Theorem 21.1 under the three outstanding arithmetic estimates:
the mixed residual and the unshifted coefficient limits (21.4), (21.5).
The rank-one applications use the functional equation from the same
completion input that supplies the differentiated first trace. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve Filter Topology DiffTrace

theorem index_parity {n j : ℕ} (hj : j ∈ Rank.indices n) :
    (-1:ℂ)^n = (-1:ℂ)^j := by
  have h (i : ℕ) : (-1:ℂ)^(i%2) = (-1:ℂ)^i := by
    calc
      _ = (-1:ℂ)^(i%2) * ((-1:ℂ)^2)^(i/2) := by norm_num
      _ = _ := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
  rw [← h n,← h j,(Finset.mem_filter.mp hj).2]

variable (J : ℕ → Instance) (R : Transfer.Inputs (fun k => (J k).F))
    (E : PrimeEstimates) (H : Petersson.Inputs) (Hh : SecondStart.Hecke)
    (D : Transfer.Ramanujan) (st : StirlingRatio) (L : RankFirst.Lau) (hs : GaussianShift)
    (hc : ∀ I, Functional.RealCoefficients I)
    {δ m : ℝ} (hd : 0 ≤ δ) (hm : 0 < m)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ m*K (J k)^δ)

include E hd hm hw hq in
/-- The first coefficient limits (21.4) of Theorem 21.1 are proved, not
assumed: `first_coefficients_limit` gives the limit of every coefficient
of the prime sum, for every finite set of excluded primes and every test
of `Rank.Test` type.  The cutoff `a < Residue.length δ` is not needed. -/
theorem first_coefficients_hold : FirstCoefficients J δ :=
  fun P hp a ha _ g hg n => first_coefficients_limit J P E hp hd hm hw hq ha hg n

include E hd hm hw hq in
/-- The mixed coefficient limits (21.5) of Theorem 21.1 are proved, not
assumed: `mixed_coefficients_limit` gives the limit of every coefficient
of the product action against a monomial, for every finite set of
excluded primes and every pair of tests of `Rank.Test` type.  The cutoff
`a < Residue.length δ` is not needed. -/
theorem mixed_coefficients_hold : MixedCoefficients J δ :=
  fun P hp a ha _ g hg f hf u v =>
    mixed_coefficients_limit J P E hp hd hm hw hq ha hg hf u v

include H L hs hc hw

theorem first_all (n : ℕ) (hsgn : ∀ᶠ k in atTop, sign (J k).F (J k).D = (-1:ℂ)^n) :
    FirstTrace J n := by
  intro j hj
  exact RankFirst.first_bound L hs H hc j J hw (by rw [← index_parity hj]; exact hsgn)

include E Hh D st hd hm hq

theorem clips_from_three (n : ℕ) (b : ℕ → ℝ) (hb : Tendsto b atTop atTop)
    (hsgn : ∀ᶠ k in atTop, sign (J k).F (J k).D = (-1:ℂ)^n)
    (tr₂ : MixedTrace J n) (co : FirstCoefficients J δ) (co₂ : MixedCoefficients J δ) :
    allClips J R n b δ :=
  clips_from_four J R E H Hh D st hd hm hw hq n b hb
    (first_all J H L hs hc hw n hsgn) tr₂ co co₂

variable (G : Rank.Legendre) (he : RankTail.Bonnet G) (rule : Residue.Leibniz)
    (hd' : δ < 1/2) (co : FirstCoefficients J δ) (co₂ : MixedCoefficients J δ)

include rule hd' co co₂ R

theorem rank_lower_upper (n : ℕ) (b : ℕ → ℝ) (hb : Tendsto b atTop atTop)
    (hsgn : ∀ᶠ k in atTop, sign (J k).F (J k).D = (-1:ℂ)^n)
    (tr₂ : MixedTrace J n) :
    bothLower J (rankSet J n b) (G.S n (Residue.length δ)/(1+G.S n (Residue.length δ))) ∧
    limsup (upperMass J (highOrder J n)) atTop ≤ 1/(1+G.S n (Residue.length δ)) := by
  have h := clips_from_three J R E H Hh D st L hs hc hd hm hw hq n b hb hsgn tr₂ co co₂
  exact ⟨rank_count J R G rule hd hd' n b h,rank_upper J R G rule hd hd' n b h⟩

include he

theorem derivative_lower (neg : ∀ k, sign (J k).F (J k).D = -1) (tr₂ : MixedTrace J 1) :
    (∀ b : ℕ → ℝ, Tendsto b atTop atTop →
      bothLower J (derivativeSet J b) (1 - ((3+3*δ)/(4+δ))^3)) ∧
    (∀ ε : ℝ, 0 < ε → bothLower J (powerSet J ε) (1 - ((3+3*δ)/(4+δ))^3)) := by
  have h (b : ℕ → ℝ) (hb : Tendsto b atTop atTop) :=
    clips_from_three J R E H Hh D st L hs hc hd hm hw hq 1 b hb
      (Eventually.of_forall fun k => by rw [pow_one,neg]) tr₂ co co₂
  have fe := fun k => RankFirst.functional_eq (J k) L
  exact ⟨fun b hb => derivative_count J R G he rule hd hd' b (h b hb) fe neg,
    fun _ hε => power_count J R G he rule hd hd' hw hε h fe neg⟩

omit hd hd' hq co co₂ in
theorem simple_lower (hfix : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ m)
    (neg : ∀ k, sign (J k).F (J k).D = -1) (tr₂ : MixedTrace J 1)
    (h₁ : FirstCoefficients J 0) (h₂ : MixedCoefficients J 0) :
    bothLower J (simpleSet J) (37/64) := by
  have hq₀ : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ m*K (J k)^(0:ℝ) := by simpa using hfix
  have h := clips_from_three J R E H Hh D st L hs hc (le_refl (0:ℝ)) hm hw hq₀ 1
    _ hw (Eventually.of_forall fun k => by rw [pow_one,neg]) tr₂ h₁ h₂
  exact simple_count J R G he rule _ h (fun k => RankFirst.functional_eq (J k) L) neg

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
