import HilbertAdjointSignedEndpoints
import HilbertHarmonicBoxTwist
import HilbertHarmonicBoxRiemann

/-! §29, 7014–7021. Use bounded indicators on the entire twist image,
then normalize on the original packet before taking continuous tests. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Topology Finset MeasureTheory QuadraticTwists.Moments
open scoped Classical
set_option maxHeartbeats 4000000

theorem adjoint_indicator_sup {ι : Type} (s t : Finset ι) (sub : t ⊆ s)
    (r : ℝ) (d : ι → ℝ) (ε : ℝ)
    (bound : ∀ u : ι → ℂ, (∀ i ∈ s, ‖u i‖ ≤ 1) →
      ‖(r:ℂ) * ∑ i ∈ s, u i - ∑ i ∈ s, u i * (d i:ℂ)‖ < ε) :
    adjointEventError t r d < ε := by
  apply (Finset.sup'_lt_iff _).mpr
  intro a ha
  have eq : s.filter (fun i => i ∈ a) = a := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun h => sub (mem_powerset.mp ha h))
  have h := bound (fun i => if i ∈ a then 1 else 0) (by
    intro i _
    by_cases hi : i ∈ a <;> simp [hi])
  simp only [ite_mul,one_mul,zero_mul,← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one] at h
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  push_cast
  exact h

variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "I₂" => Set.Icc (-2:ℝ) 2

theorem adjoint_image_box_law [IsTotallyReal F] {ι Λ Χ τ : Type} [Fintype τ]
    (E : Finset P) (C : ℝ) (M : ℕ) (hc : 0 ≤ C)
    (B L c HD HX HU : ℝ) (hc₀ : 0 ≤ c)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ) (A : ℝ) (ha : 0 ≤ A)
    (analytic : ∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        A * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (K : ℕ → ℝ) (hK : Tendsto K atTop atTop)
    (k : ℕ → V → ℕ) (s : ℕ → Finset ι) (m : ℕ → ι → Finset P → ℝ)
    (rows : ∀ᶠ cut in atTop, ∀ᶠ j in atTop, adjointSignedEndpointRow (Χ:=Χ) E C M B L c HD HX HU
      family full (K j) (k j) (s j) (m j) cut)
    (h : ℕ → ℝ) (Z : ℕ → ι → ℂ) (y : ℕ → ι → τ → I₂)
    (ρ : ℕ → Finset ι) (W : ℕ → ι → ℂ) (tw : ℕ → ι → ι)
    (htw : ∀ n, Function.Involutive (tw n))
    (packet : ∀ n i, i ∈ ρ n ↔ tw n i ∈ s n)
    (central : ∀ n, ∀ i ∈ ρ n, Z n (tw n i) = W n i)
    (x : ℕ → ι → τ → I₂) (hecke : ∀ n, ∀ i ∈ ρ n, x n i = y n (tw n i))
    (ν : Measure (τ → I₂)) [IsProbabilityMeasure ν] (b : ℝ) (hb : 0 < b)
    (weighted : ∀ (lo hi : τ → ℝ), (∀ v, lo v < hi v) → (∀ v, -2 ≤ lo v) →
      (∀ v, hi v ≤ 2) → ∀ J : τ → Set I₂,
      (∀ v, ∀ u : I₂, lo v < u.val → u.val < hi v → u ∈ J v) →
      (∀ v, ∀ u ∈ J v, lo v ≤ u.val ∧ u.val ≤ hi v) →
      let S := Set.pi Set.univ J
      let d := fun R n i => m n i (adjointCutoff E R)
      0 < ν.real S ∧ ∀ᶠ R in atTop,
        Tendsto (fun n => ∑ i ∈ (s n).filter (fun i => y n i ∈ S), d R n i)
          atTop (𝓝 (b * ν.real S)) ∧
        Lower (fun n => ∑ i ∈ (harmonicFullEvent K h s Z n).filter (fun i => y n i ∈ S),
          d R n i) (b * ν.real S / 4)) :
    let U := harmonicFullEvent K h ρ W
    let r := fun n => c / (∏ u, ((k n u:ℝ)-1))
    let p := fun n => 1 / ((ρ n).card:ℝ)
    (∀ (lo hi : τ → ℝ), (∀ v, lo v < hi v) → (∀ v, -2 ≤ lo v) →
      (∀ v, hi v ≤ 2) → ∀ J : τ → Set I₂,
      (∀ v, ∀ u : I₂, lo v < u.val → u.val < hi v → u ∈ J v) →
      (∀ v, ∀ u ∈ J v, lo v ≤ u.val ∧ u.val ≤ hi v) →
      let S := Set.pi Set.univ J
      let B := fun n => (ρ n).filter fun i => x n i ∈ S
      let T := fun n => (U n).filter fun i => x n i ∈ S
      Tendsto (fun n => r n * (B n).card) atTop (𝓝 (b * ν.real S)) ∧
      Lower (fun n => r n * (T n).card) (b * ν.real S / 4) ∧
      1/4 ≤ liminf (fun n => ((T n).card:ℝ) / (B n).card) atTop) ∧
    (∀ f : C((τ → I₂),ℝ), Tendsto (fun n => ∑ i ∈ ρ n, p n * f (x n i))
      atTop (𝓝 (∫ z, f z ∂ν))) ∧
    (∀ f : C((τ → I₂),ℝ), (∀ z, 0 ≤ f z) →
      Lower (fun n => ∑ i ∈ U n, p n * f (x n i)) (1/4 * ∫ z, f z ∂ν)) := by
  intro U r p
  have tests := (adjoint_signed_endpoints (Χ:=Χ) E C M hc B L c HD HX HU hc₀
    family full A ha analytic tz K hK k s m rows).2.1
  let d := fun R n i => m n i (adjointCutoff E R)
  have box (lo hi : τ → ℝ) (hl : ∀ v, lo v < hi v) (hl' : ∀ v, -2 ≤ lo v)
      (hh : ∀ v, hi v ≤ 2) (J : τ → Set I₂)
      (inn : ∀ v, ∀ u : I₂, lo v < u.val → u.val < hi v → u ∈ J v)
      (out : ∀ v, ∀ u ∈ J v, lo v ≤ u.val ∧ u.val ≤ hi v) :
      let S := Set.pi Set.univ J
      let B := fun n => (ρ n).filter fun i => x n i ∈ S
      let T := fun n => (U n).filter fun i => x n i ∈ S
      Tendsto (fun n => r n * (B n).card) atTop (𝓝 (b * ν.real S)) ∧
      Lower (fun n => r n * (T n).card) (b * ν.real S / 4) ∧
      1/4 ≤ liminf (fun n => ((T n).card:ℝ) / (B n).card) atTop := by
    intro S B' T
    obtain ⟨pos,law⟩ := weighted lo hi hl hl' hh J inn out
    let B₁ := fun n => (s n).filter fun i => y n i ∈ S
    let T₁ := fun n => (harmonicFullEvent K h s Z n).filter fun i => y n i ∈ S
    have eq (n) : (B' n).card = (B₁ n).card ∧ (T n).card = (T₁ n).card :=
      harmonic_twist_box_cards (s n) (ρ n) (tw n) (htw n) (packet n)
        (Z n) (W n) (central n) (centralThreshold (K n) (h n)) (y n) (x n) (hecke n) S
    simp_rw [fun n => (eq n).1,fun n => (eq n).2]
    refine adjoint_event_quarter B₁ T₁ (fun n => filter_subset_filter _ (filter_subset _ _))
      d r (mul_pos hb pos) ?_ (law.mono fun _ a => a.1) (law.mono fun _ a => a.2)
    intro ε he
    filter_upwards [tests ε he] with R hR
    filter_upwards [hR] with n hn
    exact adjoint_indicator_sup (s n) (B₁ n) (filter_subset _ _) (r n) (d R n) ε hn
  refine ⟨box,?_⟩
  have total : Tendsto (fun n => r n * (ρ n).card) atTop (𝓝 b) := by
    have ht := (box (fun _ => -2) (fun _ => 2) (by intro v; norm_num)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => Set.univ)
      (fun _ _ _ _ => Set.mem_univ _) (fun _ u _ => u.property)).1
    simpa [Set.pi_univ] using ht
  suffices ans : (∀ f : C((τ → I₂),ℝ), Tendsto (fun n => ∑ i ∈ ρ n, p n * f (x n i))
      atTop (𝓝 (1 * ∫ z, f z ∂ν))) ∧
      (∀ f : C((τ → I₂),ℝ), (∀ z, 0 ≤ f z) →
        Lower (fun n => ∑ i ∈ U n, p n * f (x n i)) (1/4 * ∫ z, f z ∂ν)) by
    simpa only [one_mul] using ans
  have ratio (n) (a : Finset ι) (hn : 0 < r n * (ρ n).card) :
      ∑ _i ∈ a, p n = (r n * a.card) / (r n * (ρ n).card) := by
    rw [mul_div_mul_left _ _ (left_ne_zero_of_mul hn.ne'),sum_const,nsmul_eq_mul]
    simp [p,div_eq_mul_inv]
  refine harmonic_box_to_continuous ρ U (fun _ => filter_subset _ _) (fun n _ => p n)
    (Eventually.of_forall fun n _ _ => by unfold p; positivity) x ν 1 (1/4) (by norm_num) ?_ ?_
  · intro lo hi hl hl' hh J inn out
    have lim := (box lo hi hl hl' hh J inn out).1.div total hb.ne'
    rw [mul_div_cancel_left₀ _ hb.ne'] at lim
    rw [one_mul]
    refine lim.congr' ?_
    filter_upwards [total.eventually_const_lt hb] with n hn
    exact (ratio n _ hn).symm
  intro lo hi hl hl' hh J inn out t ht
  have low := (box lo hi hl hl' hh J inn out).2.1
  have lt : t * b < b * ν.real (Set.pi Set.univ J) / 4 := by
    linarith [mul_lt_mul_of_pos_right ht hb]
  obtain ⟨u,hu,hv⟩ := exists_between lt
  filter_upwards [low u hv,total.eventually_const_lt hb,(total.const_mul t).eventually_lt_const hu]
    with n hn hp ht'
  rw [ratio n _ hp,lt_div_iff₀ hp]
  exact ht'.trans hn

end QuadraticTwists.Hilbert.Hecke
