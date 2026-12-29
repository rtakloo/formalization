import HilbertAdjointSignedRootImage
import HilbertAdjointDetShort
import HilbertAdjointZeroCount

/-! §29, 6897–6917 and 6940–6958. The density input is Thorner–Zaman,
Theorem 1.2, in the zero-count convention of HilbertAdjointZeroCount.
Transport the real Euler identity before applying the short approximation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Finset Asymptotics
open scoped Classical Topology
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000

theorem adjoint_signed_det_ray (E : Finset P) (a b : P → ℂˣ)
    (D : P → ℂ → ℂ) (f : ℂ → ℂ)
    (signed : ∀ w ∉ E, ‖(a w:ℂ)‖ = 1 ∧
      (b w = a w ∨ b w = -a w ∨ b w = (a w)⁻¹ ∨ b w = -(a w)⁻¹))
    (ray : adjointDetRay E a D f) :
    (∀ w ∉ E, ‖(b w:ℂ)‖ = 1) ∧ adjointDetRay E b D f := by
  have h (w : P) (hw : w ∉ E) :=
    adjoint_signed_root_match (signed w hw).1 (signed w hw).2
  obtain ⟨B,eq⟩ := ray
  refine ⟨fun w hw => (h w hw).1,B,fun x hx => ?_⟩
  rw [eq x hx]
  congr 1
  apply tprod_congr
  intro w
  exact adjoint_ray_factor_eq _ _ _ _ (signed w.val w.property).1
    (h w.val w.property).1 (h w.val w.property).2

theorem adjoint_signed_short [IsTotallyReal F] {ι Λ Χ : Type}
    (E : Finset P) (C : ℝ) (M : ℕ) (hc : 0 ≤ C)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ) (A : ℝ) (ha : 0 ≤ A)
    (analytic : ∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        A * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ))) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ K : ℝ in atTop, ∀ (Ω D U : Finset ι) (X : Finset Χ)
      (lift : ι → Λ) (tw : Χ → ι → ι) (t : ι → ι) (a b : ι → P → ℂˣ)
      (R : ι → P → ℂ → ℂ),
      Function.Involutive t →
      (∀ i ∈ Ω \ D, lift i ∈ family (K^(2+1:ℝ))) →
      (∀ i ∈ Ω \ D, ∀ j ∈ Ω \ D, lift i = lift j → ∃ χ ∈ X, tw χ i = j) →
      (∀ i ∈ Ω \ D, t i ∉ U → ∀ w ∉ E, ‖(a i w:ℂ)‖ = 1 ∧
        (b (t i) w = a i w ∨ b (t i) w = -a i w ∨
          b (t i) w = (a i w)⁻¹ ∨ b (t i) w = -(a i w)⁻¹)) →
      (∀ i ∈ Ω \ D, let f := full (lift i)
        adjointDetModels E (fun w s => R i w (adjointPrimePower w s)) ∧
        adjointDetRay E (a i) (R i) f ∧
        (∃ c < Real.pi/3, ∃ B₁, f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
          𝓟 (Complex.re ⁻¹' Set.Ioo (-1) 2)] fun z => Real.exp (B₁ * Real.exp (c * |z.im|))) ∧
        (∀ z : ℂ, z.re = 2 → ‖f z‖ ≤ K^C) ∧
        (∀ z : ℂ, z.re = -1 → ‖f z‖ ≤ K^C * (2+|z.im|)^M)) →
      ∃ Y ⊆ Ω.image t,
        (Y.card:ℝ) ≤ D.card + A * X.card * K^(1/16:ℝ) +
          ((Ω.filter (fun i => t i ∈ U)).card:ℝ) ∧
        ∀ j ∈ Ω.image t \ Y,
          let J := full (lift (t j)) 1 * adjointDetProduct E (R (t j)) 1
          adjointRayValue E (fun w => adjointTraceSq (b j w)) J ∧
          (∀ W, adjointRayValue E (fun w => adjointTraceSq (b j w)) W → W = J) ∧
          ‖J / adjointZetaDen E 0 - ∑ m ∈ awayIdeals (mixedPrimeSet E) (K^(1/8:ℝ)),
            adjointSmoothCoeff K m * wwEulerCoeff E (fun w => (b j w:ℂ)) (m^2)‖ ≤ e K := by
  let η := adjointEta 2 adjointTZPower (Module.finrank ℚ F)
  obtain ⟨lo,hi⟩ := adjoint_eta_bound 2 adjointTZPower (Module.finrank ℚ F)
    (by norm_num) (by unfold adjointTZPower; positivity)
  obtain ⟨e,he,short⟩ := adjoint_det_short E η C M lo hi hc
  refine ⟨e,he,?_⟩
  filter_upwards [short,eventually_ge_atTop (3:ℝ)] with K row hk
  intro Ω D U X lift tw t a b R ht hu fib signed models
  let S := Ω.filter fun i => i ∈ D ∨
    ∃ z : ℂ, full (lift i) z = 0 ∧ 1-η ≤ z.re ∧ |z.im| ≤ adjointTZHeight K
  have bound : (S.card:ℝ) ≤ D.card + A * X.card * K^(1/16:ℝ) := by
    have hz := (adjoint_deleted_zero_density (∅ : Finset P) family full A ha analytic tz
      K hk Ω D X lift tw hu fib (fun _ _ => 0) (by simp)).2
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hz
    intro i h
    obtain ⟨hΩ,hd⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨hΩ,hd.imp_right ?_⟩
    rintro ⟨z,hz,rest⟩
    exact ⟨z,by simp only [Pi.mul_apply,hz,zero_mul],rest⟩
  refine ⟨S.image t ∪ (Ω.image t ∩ U),union_subset
    (image_mono t (filter_subset _ _)) (inter_subset_left),?_,?_⟩
  · refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
    rw [Nat.cast_add,card_image_of_injective _ ht.injective,adjoint_image_pull_card t ht]
    exact add_le_add_right bound _
  intro j hj
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hj
  have outside : j ∉ U := fun h => hn (mem_union_right _ (mem_inter.mpr ⟨hm,h⟩))
  obtain ⟨i,hΩ,rfl⟩ := mem_image.mp hm
  have ns : i ∉ S := fun h => hn (mem_union_left _ (mem_image_of_mem t h))
  have good : i ∈ Ω \ D := mem_sdiff.mpr ⟨hΩ,fun h => ns (mem_filter.mpr ⟨hΩ,.inl h⟩)⟩
  obtain ⟨model,src,order,right,left⟩ := models i good
  obtain ⟨hb,prod⟩ := adjoint_signed_det_ray E _ _ _ _ (signed i good outside) src
  rw [ht i]
  have nz : ∀ z : ℂ, 1-η ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 2 * Real.log K ^ 2 → full (lift i) z ≠ 0 := by
    rintro z ⟨zl,_,zi⟩ hz
    exact ns (mem_filter.mpr ⟨hΩ,.inr ⟨z,hz,zl,zi⟩⟩)
  obtain ⟨ray,approx⟩ := row (b (t i)) (R i) (full (lift i)) (K^C) (K^C) model hb prod
    (analytic _ _ (hu i good)).1 nz order le_rfl le_rfl right left
  exact ⟨ray,fun W h => (approx W h).1,(approx _ ray).2⟩

end QuadraticTwists.Hilbert.Hecke
