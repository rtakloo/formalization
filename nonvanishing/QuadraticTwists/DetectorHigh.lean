import QuadraticTwists.MixedClip

/-! # Transferring one-sided detector bounds through the positive part -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Filter Finset TraceError Sieve Transfer

/-- For each fixed nonnegative local polynomial, the unnormalized harmonic
upper bound is allowed an arbitrarily small additive error. -/
def HighOn (J : ℕ → Instance) (P : Finset ℕ)
    (Y : ∀ k, Fin (J k).F.d → ℝ) (C : ℝ) : Prop :=
  ∀ f : ∀ F : Population, Fin F.d → ℝ, HeckeSpan P f → (∀ F i, 0 ≤ f F i) →
    ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop,
      mean (J k).F (fun i => f (J k).F i * Y k i) ≤ C * mean (J k).F (f (J k).F) + η

/-- Adding the tolerance to a uniform polynomial approximation gives
a nonnegative upper test simultaneously on every population. -/
theorem clip_majorant (j : ℕ) (P : Finset ℕ) (hsub : Transfer.places j ⊆ P)
    (H : SecondStart.Hecke) (D : Ramanujan) {δ : ℝ} (hd : 0 < δ) :
    ∃ f : ∀ F : Population, Fin F.d → ℝ, HeckeSpan P f ∧
      ∀ F i, max (observable F j i) 0 ≤ f F i ∧
        f F i ≤ max (observable F j i) 0 + 2*δ := by
  obtain ⟨S,c,hS,hc⟩ := Transfer.approximation H D j hd
  let g := fun (F : Population) (i : Fin F.d) => ∑ s ∈ S, c s * eigen F i s
  have hg : HeckeSpan P g := by
    refine ⟨S,c,fun s hs => ?_,fun _ _ => rfl⟩
    exact ⟨(hS s hs).1,fun p hp hdv => hsub ((hS s hs).2 p hp hdv)⟩
  refine ⟨fun F i => g F i + δ,hg.add (HeckeSpan.constant δ),?_⟩
  intro F i
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hc F i)
  dsimp only [g]
  constructor <;> linarith only [h₁,h₂]

/-- The upper comparison costs only the mass of the harmonic weights.
No absolute moment estimate for the detector is required. -/
theorem clip_upper (F : Population) (j : ℕ) (hw : ∀ i, 0 < weight F i)
    (Y f : Fin F.d → ℝ) (hY : ∀ i, 0 ≤ Y i) {δ : ℝ}
    (hf : ∀ i, max (observable F j i) 0 ≤ f i ∧ f i ≤ max (observable F j i) 0 + 2*δ) :
    total F j * (tilted F j hw).avg Y ≤ mean F (fun i => f i * Y i) ∧
    mean F f ≤ total F j + 2*δ * ∑ i, weight F i := by
  constructor
  · rw [Law.avg,mean,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc,scaled,raw,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hf i).1 (hY i)) (hw i).le
  · rw [mean,total,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [raw,mul_comm (2*δ),← mul_add]
    exact mul_le_mul_of_nonneg_left (hf i).2 (hw i).le

/-- A strict margin above the harmonic upper coefficient absorbs the
fixed approximation error and the eventual additive error. -/
theorem high_transfer (J : ℕ → Instance) {j : ℕ} (hj : 0 < j)
    (P : Finset ℕ) (hsub : Transfer.places j ⊆ P)
    (T : Transfer.Inputs (fun k => (J k).F)) (H : SecondStart.Hecke) (D : Ramanujan)
    (Y : ∀ k, Fin (J k).F.d → ℝ) (hY : ∀ k i, 0 ≤ Y k i)
    {C B : ℝ} (hC : 0 ≤ C) (hB : C < B) (hy : HighOn J P Y C) :
    ∀ᶠ k in atTop, (tilted (J k).F j (T.pos k)).avg (Y k) ≤ B := by
  let η := (B-C)/4
  have he : 0 < η := by unfold η; exact div_pos (sub_pos.mpr hB) (by norm_num)
  let δ := η / 4 / (C+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hcost : 4*C*δ ≤ η := by
    have heq : δ * (C+1) = η/4 := div_mul_cancel₀ _ (by positivity)
    linarith only [hd,heq]
  obtain ⟨f,hf,hu⟩ := clip_majorant j P hsub H D hd
  have hf₀ : ∀ F i, 0 ≤ f F i := fun F i => (le_max_right _ _).trans (hu F i).1
  filter_upwards [hy f hf hf₀ η he,total_adequate T hj,
    (harmonic_mass T).eventually_lt_const (by norm_num : (1:ℝ) < 2)] with k hk ht hm
  have ht' : 1/2 < total (J k).F j := ht
  have hm' : (∑ i, weight (J k).F i) ≤ 2 := hm.le
  obtain ⟨h₁,h₂⟩ := clip_upper (J k).F j (T.pos k) (Y k) _ (hY k) (hu (J k).F)
  have h₃ := h₂.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm' (by positivity)))
  apply le_of_mul_le_mul_left _ (by linarith only [ht'] : 0 < total (J k).F j)
  apply (h₁.trans hk).trans
  have hgap := mul_le_mul_of_nonneg_left ht'.le (sub_pos.mpr hB).le
  unfold η at hcost ⊢
  linarith only [hcost,hgap,mul_le_mul_of_nonneg_left h₃ hC]

end QuadraticTwists.Arithmetic.Joint
