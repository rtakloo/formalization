import HilbertTTStrataAmplitude
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! §27, v1 lines 6142–6165 and 6206–6209. Each exceptional place
costs two powers of a logarithm in the number of strata and two
in the absolute integral. Keep the original cutoff on the sum. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Oscillation
open scoped Classical nonZeroDivisors
attribute [local instance] localMeas localBorel localProper
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000

theorem tt_polylog_loss (m : ℕ) (a ε : ℝ) (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (K : ℝ) (B : ℕ), 1 ≤ K → (B:ℝ) ≤ K^a →
      ((Nat.log 2 B:ℝ)+1)^m ≤ D * K^ε := by
  let δ := ε / (a*m+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(1 / δ / Real.log 2 + 1)^m,by positivity,?_⟩
  intro K B hk hb
  have hk0 : 0 ≤ K := zero_le_one.trans hk
  have hlog : (Nat.log 2 B:ℝ) ≤ Real.log B / Real.log 2 := by
    simpa [Real.logb] using Real.natLog_le_logb B 2
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg B) hb hδ.le
  rw [← Real.rpow_mul hk0] at hpow
  have h1 : (Nat.log 2 B:ℝ)+1 ≤ (1/δ/Real.log 2+1) * K^(a*δ) := by
    rw [add_mul,one_mul,show 1/δ/Real.log 2 * K^(a*δ) = K^(a*δ)/δ/Real.log 2 by ring]
    exact add_le_add (hlog.trans (div_le_div_of_nonneg_right
      ((Real.log_natCast_le_rpow_div B hδ).trans
        (div_le_div_of_nonneg_right hpow hδ.le)) h2.le))
      (Real.one_le_rpow hk (mul_nonneg ha hδ.le))
  have he : a*δ*m ≤ ε := by
    have heq : a*δ*m + δ = ε := by
      rw [show a*δ*m+δ = δ*(a*m+1) by ring]
      exact div_mul_cancel₀ _ (by positivity)
    linarith
  refine (pow_le_pow_left₀ (by positivity) h1 m).trans ?_
  rw [mul_pow,← Real.rpow_mul_natCast hk0]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk he) (by positivity)

theorem tt_loss_combine (m B Q : ℕ) (P M : ℝ) :
    ((((Nat.log 2 B+1)^m * Q)^2 : ℕ):ℝ) * (P * (((Nat.log 2 B:ℝ)+1)^2)^m * M) =
      (Q:ℝ)^2 * P * ((Nat.log 2 B:ℝ)+1)^(4*m) * M := by
  push_cast
  rw [pow_mul,← pow_mul,← pow_mul]
  ring

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
variable (I : FractionalIdeal (𝓞 F)⁰ F) (E : Finset (FinitePlace F))
variable (f : LocalTests F) (ν : ∀ w : E, Measure (fieldAt w.val)ˣ)

theorem tt_strata_uniform (hf : ∀ w : E, IsLocallyConstant (f.test w.val))
    [∀ w : E, (ν w).IsHaarMeasure] (mass : ∀ w : E, ν w (Units.val ⁻¹' unitShell w.val) = 1) :
    ∃ (C P : ℝ) (n : E → ℕ), 0 < C ∧ 0 ≤ P ∧ (∀ w, 0 < n w) ∧ Finite (ttLabels E n) ∧
    ∀ (a ε : ℝ), 0 ≤ a → 0 < ε → ∃ D : ℝ, 0 ≤ D ∧
    ∀ B : ℕ, ∃ c : F → ttColors E B n,
    ∀ (K : ℝ) (h : E → ℝ) (s : Finset (F × F)) (A : F → ℂ) (g : F × F → ℂ) (M : ℝ),
      1 ≤ K → (B:ℝ) ≤ K^a → 0 ≤ M →
      (∀ p ∈ s, A (p.1+p.2) ≠ 0 →
        ttStrataPoint I C B p.1 ∧ ttStrataPoint I C B p.2 ∧ -p.1/p.2 ≠ 1 ∧
        (∀ w : E, ‖ttEmb w.val (p.1+p.2)‖ = h w)) →
      (∀ i j : ttColors E B n,
        ‖∑ p ∈ s.filter (fun p => c p.1 = i ∧ c p.2 = j), A (p.1+p.2) * g p‖ ≤ M) →
      ‖∑ p ∈ s, A (p.1+p.2) * (ttStrataValue E f ν p.1 p.2 * g p)‖ ≤
        P * ((Nat.log 2 B:ℝ)+1)^(4*E.card) * M ∧
      P * ((Nat.log 2 B:ℝ)+1)^(4*E.card) * M ≤ D * K^ε * M := by
  obtain ⟨C₁,n,h₁,hn,hfin,htransfer⟩ := tt_strata_transfer I E f ν hf mass
  obtain ⟨C₂,P,h₂,hP,hamp⟩ := tt_strata_amplitude I E f
  let Q := ∏ w : E, (Ideal.absNorm w.val.maximalIdeal.asIdeal)^(n w)
  refine ⟨max C₁ C₂,(Q:ℝ)^2*P,n,h₁.trans_le (le_max_left _ _),by positivity,hn,hfin,?_⟩
  intro a ε ha hε
  obtain ⟨D,hD,hpoly⟩ := tt_polylog_loss (4*E.card) a ε ha hε
  refine ⟨(Q:ℝ)^2*P*D,by positivity,?_⟩
  intro B
  obtain ⟨c,hc⟩ := htransfer B
  refine ⟨c,?_⟩
  intro K h s A g M hk hb hm hs hfiltered
  have weaken (x : F) (hx : ttStrataPoint I (max C₁ C₂) B x)
      (R : ℝ) (hr : R ≤ max C₁ C₂) : ttStrataPoint I R B x :=
    ⟨hx.1,hx.2.1,(mul_le_mul_of_nonneg_right hr
      (prod_nonneg fun _ _ => abs_nonneg _)).trans hx.2.2⟩
  constructor
  · rw [← tt_loss_combine]
    refine hc h s A g _ M (by positivity) hm ?_ hfiltered
    intro p hp hz
    obtain ⟨hx,hy,hr,he⟩ := hs p hp hz
    exact ⟨weaken _ hx _ (le_max_left _ _),weaken _ hy _ (le_max_left _ _),hr,he,
      hamp ν mass B _ _ (weaken _ hx _ (le_max_right _ _)) (weaken _ hy _ (le_max_right _ _))⟩
  · apply mul_le_mul_of_nonneg_right _ hm
    rw [mul_assoc ((Q:ℝ)^2*P) D]
    exact mul_le_mul_of_nonneg_left (hpoly K B hk hb) (by positivity)

end QuadraticTwists.Hilbert.Hecke
