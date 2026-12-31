import Manin.BigSandwich
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! Proposition 11.2. Pointwise comparison with the unfolded shifted
windows. K indexes translations, Γ the rational points of a fiber.
The limiting hypotheses concern only integrals against bump probabilities. -/

namespace Manin

open MeasureTheory Filter Topology Set

variable {Γ K : Type*} {H h : Γ → ℝ} {W U : ℝ → Finset Γ}

theorem big_height_sandwich (hw : ∀ B x, x ∈ W B ↔ H x ≤ B)
    (hu : ∀ B x, x ∈ U B ↔ h x ≤ B) {ε : ℝ}
    (hd : ∀ x, h x ≤ Real.exp ε * H x ∧ H x ≤ Real.exp ε * h x) (B : ℝ) :
    U (Real.exp (-ε) * B) ⊆ W B ∧ W B ⊆ U (Real.exp ε * B) := by
  constructor
  · intro x hx
    apply (hw B x).mpr
    refine (hd x).2.trans ((mul_le_mul_of_nonneg_left ((hu _ x).mp hx)
      (Real.exp_pos ε).le).trans_eq ?_)
    rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  · intro x hx
    exact (hu _ x).mpr ((hd x).1.trans
      (mul_le_mul_of_nonneg_left ((hw B x).mp hx) (Real.exp_pos ε).le))

theorem big_weight_sandwich {s t u : Finset Γ} {f g : Γ → ℝ} {ε : ℝ} (he : 0 < ε)
    (hs : s ⊆ t) (ht : t ⊆ u) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hd : ∀ x, |g x - f x| ≤ ε) :
    (∑ x ∈ s, g x) - ε * (s.card : ℝ) ≤ ∑ x ∈ t, f x ∧
      (∑ x ∈ t, f x) ≤ (∑ x ∈ u, g x) + ε * (u.card : ℝ) := by
  constructor
  · apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => hf x))
    have h : (∑ x ∈ s, (g x - ε)) ≤ ∑ x ∈ s, f x :=
      Finset.sum_le_sum fun x _ => by linarith [(abs_le.mp (hd x)).2]
    simpa only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_comm ε] using h
  · have h : (∑ x ∈ t, f x) ≤ ∑ x ∈ u, (g x + ε) :=
      (Finset.sum_le_sum (s := t) (f := f) (g := fun x => g x + ε)
        (fun x _ => by change f x ≤ g x + ε; linarith [(abs_le.mp (hd x)).1])).trans
          (Finset.sum_le_sum_of_subset_of_nonneg ht (fun x _ _ => add_nonneg (hg x) he.le))
    simpa only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_comm ε] using h

variable [MeasurableSpace K]

theorem big_shift_integrable {ν : Measure K} [IsProbabilityMeasure ν]
    {A : K → Finset Γ} {q g : K → Γ → ℝ} {B : ℝ} (hA : ∀ k x, x ∈ A k ↔ q k x ≤ B)
    (hq : ∀ x, Measurable (fun k => q k x)) (hg : ∀ x, Measurable (fun k => g k x))
    (hb : ∀ k x, g k x ∈ Icc (0 : ℝ) 1) {s : Finset Γ} (hs : ∀ᵐ k ∂ν, A k ⊆ s) :
    Integrable (fun k => ∑ x ∈ A k, g k x) ν := by
  let t (x : Γ) := {k | q k x ≤ B}
  have hi : Integrable (fun k => ∑ x ∈ s, (t x).indicator (fun z => g z x) k) ν := by
    refine integrable_finset_sum s (f := fun x => (t x).indicator (fun k => g k x))
      (fun x _ => Integrable.indicator ?_
      (measurableSet_le (hq x) measurable_const))
    refine (integrable_const (1 : ℝ)).mono' (hg x).aestronglyMeasurable
      (Eventually.of_forall fun k => ?_)
    rw [Real.norm_of_nonneg (hb k x).1]
    exact (hb k x).2
  apply hi.congr
  filter_upwards [hs] with k hk
  calc
    _ = ∑ x ∈ A k, (t x).indicator (fun z => g z x) k := by
      symm
      apply Finset.sum_subset hk
      intro x _ hx
      exact indicator_of_not_mem (show k ∉ t x from mt (hA k x).mpr hx) _
    _ = _ := Finset.sum_congr rfl fun x hx =>
      indicator_of_mem (show k ∈ t x from (hA k x).mp hx) _

theorem big_smoothed_bound {ν : Measure K} [IsProbabilityMeasure ν]
    {A : K → ℝ → Finset Γ} {q g : K → Γ → ℝ} {f : Γ → ℝ}
    (hw : ∀ B x, x ∈ W B ↔ H x ≤ B) (hu : ∀ k B x, x ∈ A k B ↔ q k x ≤ B)
    (hq : ∀ x, Measurable (fun k => q k x)) (hg : ∀ x, Measurable (fun k => g k x))
    (hf : ∀ x, 0 ≤ f x) (hb : ∀ k x, g k x ∈ Icc (0 : ℝ) 1)
    {ε : ℝ} (he : 0 < ε)
    (hd : ∀ᵐ k ∂ν, ∀ x, q k x ≤ Real.exp ε * H x ∧ H x ≤ Real.exp ε * q k x)
    (ht : ∀ᵐ k ∂ν, ∀ x, |g k x - f x| ≤ ε) (B : ℝ) :
    (∫ k, ∑ x ∈ A k (Real.exp (-ε) * B), g k x ∂ν) -
      ε * (∫ k, ((A k (Real.exp (-ε) * B)).card : ℝ) ∂ν) ≤ ∑ x ∈ W B, f x ∧
    (∑ x ∈ W B, f x) ≤ (∫ k, ∑ x ∈ A k (Real.exp ε * B), g k x ∂ν) +
      ε * (∫ k, ((A k (Real.exp ε * B)).card : ℝ) ∂ν) := by
  have hs (R : ℝ) : ∀ᵐ k ∂ν, A k R ⊆ W (Real.exp ε * R) := by
    filter_upwards [hd] with k hk x hx
    exact (hw _ _).mpr ((hk x).2.trans
      (mul_le_mul_of_nonneg_left ((hu k _ x).mp hx) (Real.exp_pos ε).le))
  have hi (R : ℝ) : Integrable (fun k => ∑ x ∈ A k R, g k x) ν :=
    big_shift_integrable (fun k => hu k R) hq hg hb (hs R)
  have hn (R : ℝ) : Integrable (fun k => ((A k R).card : ℝ)) ν := by
    simpa using big_shift_integrable (g := fun _ _ => (1 : ℝ)) (fun k => hu k R)
      hq (fun _ => measurable_const) (fun _ _ => ⟨zero_le_one,le_rfl⟩) (hs R)
  have hpt := (hd.and ht).mono fun k hk =>
    big_weight_sandwich he (big_height_sandwich hw (hu k) hk.1 B).1
      (big_height_sandwich hw (hu k) hk.1 B).2 hf (fun x => (hb k x).1) hk.2
  have h1 := integral_mono_ae ((hi (Real.exp (-ε) * B)).sub'
    ((hn _).const_mul ε)) (integrable_const (∑ x ∈ W B, f x)) (hpt.mono fun _ h => h.1)
  have h2 := integral_mono_ae (integrable_const (∑ x ∈ W B, f x))
    ((hi (Real.exp ε * B)).add'' ((hn _).const_mul ε)) (hpt.mono fun _ h => h.2)
  rw [integral_sub (hi _) ((hn _).const_mul ε),integral_const_mul,integral_const,
    measureReal_univ_eq_one,one_smul] at h1
  rw [integral_add (hi _) ((hn _).const_mul ε),integral_const_mul,integral_const,
    measureReal_univ_eq_one,one_smul] at h2
  exact ⟨h1,h2⟩

theorem big_smoothed_limit {A : K → ℝ → Finset Γ} {q g : K → Γ → ℝ} {f : Γ → ℝ}
    (hw : ∀ B x, x ∈ W B ↔ H x ≤ B) (hu : ∀ k B x, x ∈ A k B ↔ q k x ≤ B)
    (hq : ∀ x, Measurable (fun k => q k x)) (hg : ∀ x, Measurable (fun k => g k x))
    (hf : ∀ x, 0 ≤ f x) (hb : ∀ k x, g k x ∈ Icc (0 : ℝ) 1)
    {a L m : ℝ} {b : ℕ} {V : ℝ → ℝ} (hL : 0 < L)
    (hV : Tendsto (fun B => V B / bigScale a b B) atTop (𝓝 L))
    (hs : ∀ ε : ℝ, 0 < ε → ∃ ν : Measure K, IsProbabilityMeasure ν ∧
      (∀ᵐ k ∂ν, ∀ x, q k x ≤ Real.exp ε * H x ∧ H x ≤ Real.exp ε * q k x) ∧
      (∀ᵐ k ∂ν, ∀ x, |g k x - f x| ≤ ε) ∧
      Tendsto (fun B => (∫ k, ∑ x ∈ A k B, g k x ∂ν) / V B) atTop (𝓝 m) ∧
      Tendsto (fun B => (∫ k, ((A k B).card : ℝ) ∂ν) / V B) atTop (𝓝 1)) :
    Tendsto (fun B => (∑ x ∈ W B, f x) / V B) atTop (𝓝 m) := by
  apply big_sandwich hL hV
  intro ε he
  obtain ⟨ν,hν,hd,ht,hw',hn⟩ := hs ε he
  letI : IsProbabilityMeasure ν := hν
  refine ⟨fun B => (∫ k, ∑ x ∈ A k B, g k x ∂ν) - ε * (∫ k, ((A k B).card : ℝ) ∂ν),
    fun B => (∫ k, ∑ x ∈ A k B, g k x ∂ν) + ε * (∫ k, ((A k B).card : ℝ) ∂ν),
    ?_,?_,Eventually.of_forall (big_smoothed_bound hw hu hq hg hf hb he hd ht)⟩
  · simpa only [sub_div,mul_div_assoc,mul_one] using hw'.sub (hn.const_mul ε)
  · simpa only [add_div,mul_div_assoc,mul_one] using hw'.add (hn.const_mul ε)

end Manin
