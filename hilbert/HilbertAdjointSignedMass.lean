import HilbertAdjointSignedShort
import HilbertAdjointWeightedShort
import HilbertAdjointExceptionalMass
import HilbertAdjointRayTransport

/-! §29, 6907–6919. The exceptional masses and the weighted short sum
use the same signed image and the same exceptional set. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Finset Asymptotics
open scoped Classical Topology
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

theorem adjoint_signed_mass [IsTotallyReal F] {ι Λ Χ : Type}
    (E : Finset P) (C : ℝ) (M : ℕ) (hc : 0 ≤ C)
    (B L c HD HX HU : ℝ) (hc₀ : 0 ≤ c)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ) (A : ℝ) (ha : 0 ≤ A)
    (analytic : ∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        A * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ))) :
    let H := HD + A * HX + HU
    ∃ (G N : ℝ) (e : ℝ → ℝ), 0 < G ∧ 0 < N ∧ Tendsto e atTop (𝓝 0) ∧
    Tendsto (fun K => adjointShortCost F H G N c K (e K)) atTop (𝓝 0) ∧
    ∀ᶠ K : ℝ in atTop, ∀ (Ω D U : Finset ι) (X : Finset Χ)
      (lift : ι → Λ) (tw : Χ → ι → ι) (t : ι → ι) (a b : ι → P → ℂˣ)
      (R : ι → P → ℂ → ℂ) (p : Finset ι) (v d W : ι → ℝ) (k : V → ℕ)
      (x : ι → P → ℝ),
      (D.card:ℝ) ≤ HD * K^(1/16:ℝ) → (X.card:ℝ) ≤ HX →
      ((Ω.filter (fun i => t i ∈ U)).card:ℝ) ≤ HU * K^(1/16:ℝ) →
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
      Ω.image t ⊆ p → (∀ i ∈ Ω.image t, 0 ≤ d i) →
      (∀ i ∈ p, (if i ∈ Ω.image t then d i else 0) ≤ v i) →
      (∀ i ∈ p, ∀ w ∉ E, ‖(b i w:ℂ)‖ = 1) →
      WW (mixedPrimeSet E) K B L p v (fun i => harmonicTraceCoeff E (b i)) →
      (∀ u, 4 ≤ k u) → (∏ u, (k u:ℝ)) = K →
      (∀ i ∈ Ω.image t, d i * W i = c / (∏ u, ((k u:ℝ)-1))) →
      (∀ i ∈ Ω.image t, ∀ w ∉ E, (x i w)^2 = adjointTraceSq (b i w)) →
      (∀ i ∈ Ω.image t \ U, adjointRayValue E (fun w => (x i w)^2)
        ((W i:ℂ) * adjointZetaDen E 0)) →
      ∃ Y ⊆ Ω.image t,
        (Y.card:ℝ) ≤ H * K^(1/16:ℝ) ∧
        (0 ≤ ∑ i ∈ Y, d i * W i) ∧
        (∑ i ∈ Y, d i * W i) ≤ H * c * 2^Fintype.card V / K^(15/16:ℝ) ∧
        (∀ r : ℝ, (0 ≤ ∑ i ∈ Y, d i * adjointCorrection E r (x i)) ∧
          (∑ i ∈ Y, d i * adjointCorrection E r (x i)) ≤
            (H * N * adjointCutoffCap E r) * (Real.log K / K^(1/16:ℝ))) ∧
        (∀ i ∈ Ω.image t \ Y,
          (W i:ℂ) * adjointZetaDen E 0 = full (lift (t i)) 1 * adjointDetProduct E (R (t i)) 1 ∧
          ‖(W i:ℂ) - adjointShortValue E K (b i)‖ ≤ e K) ∧
        (∑ i ∈ Ω.image t, d i * ‖(W i:ℂ) - adjointShortValue E K (b i)‖) ≤
          adjointShortCost F H G N c K (e K) ∧
        ∀ y : ι → ℂ, (∀ i ∈ Ω.image t, ‖y i‖ ≤ 1) →
          ‖∑ i ∈ Ω.image t, y i * (d i:ℂ) * ((W i:ℂ) - adjointShortValue E K (b i))‖ ≤
            adjointShortCost F H G N c K (e K) := by
  intro H
  obtain ⟨G,N,hG,hN,sieve⟩ := adjoint_common_ww E B L
  obtain ⟨e,he,short⟩ := adjoint_signed_short (ι:=ι) (Χ:=Χ) E C M hc family full A ha analytic tz
  refine ⟨G,N,e,hG,hN,he,adjoint_short_cost_zero _ _ _ _ he,?_⟩
  filter_upwards [short,eventually_ge_atTop (3:ℝ)] with K row hK
  intro Ω D U X lift tw t a b R p v d W k x cD cX cU ht hu fib signed models
    sub pos dom unit ww hk weight normLaw traceSq rays
  have sv := sieve K (by linarith) p (Ω.image t) sub v d pos dom b unit ww
  let S := Ω.filter fun i => t i ∉ U
  have inc : S \ D ⊆ Ω \ D := sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)
  obtain ⟨Z,hZ,card,good⟩ := row S D ∅ X lift tw t a b R ht
    (fun i hi => hu i (inc hi)) (fun i hi j hj => fib i (inc hi) j (inc hj))
    (fun i hi _ => signed i (inc hi) (mem_filter.mp (mem_sdiff.mp hi).1).2)
    (fun i hi => models i (inc hi))
  simp at card
  let Y := Z ∪ (Ω.image t ∩ U)
  have hY : Y ⊆ Ω.image t :=
    union_subset (hZ.trans (image_mono t (filter_subset _ _))) inter_subset_left
  have kp : 0 < K := by linarith
  have count : (Y.card:ℝ) ≤ H * K^(1/16:ℝ) := by
    refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
    rw [Nat.cast_add,adjoint_image_pull_card t ht]
    unfold H
    rw [add_mul,add_mul]
    rw [one_div] at cD cU ⊢
    exact add_le_add (card.trans (add_le_add cD (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left cX ha) (Real.rpow_nonneg kp.le _)))) cU
  have approx (j : ι) (hj : j ∈ Ω.image t \ Y) :
      (W j:ℂ) * adjointZetaDen E 0 = full (lift (t j)) 1 * adjointDetProduct E (R (t j)) 1 ∧
      ‖(W j:ℂ) - adjointShortValue E K (b j)‖ ≤ e K := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hj
    have out : j ∉ U := fun h => hn (mem_union_right _ (mem_inter.mpr ⟨hm,h⟩))
    have hS : j ∈ S.image t := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,out⟩,rfl⟩
    obtain ⟨ray,_,bound⟩ := good j (mem_sdiff.mpr ⟨hS,fun h => hn (mem_union_left _ h)⟩)
    have eq := adjoint_ray_off_eq (rays j (mem_sdiff.mpr ⟨hm,out⟩)) ray (traceSq j hm)
    rw [← eq,mul_div_cancel_right₀ _ ((adjoint_zeta_strip E).2 0 (by norm_num)).1] at bound
    exact ⟨eq,bound⟩
  have mass (r : ℝ) := adjoint_exceptional_mass E r K c H N hK hc₀ hN.le k hk weight Y count
    d W x (fun i hi => pos i (hY hi)) (fun i hi => normLaw i (hY hi))
    (fun i hi => sv.2.2.1 i (hY hi)) (by
      intro i hi w hw
      have hw' := (mem_sdiff.mp hw).2
      have eq := traceSq i (hY hi) w hw'
      unfold adjointTraceSq at eq
      have bd := Complex.abs_re_le_norm (b i w:ℂ)
      rw [unit i (sub (hY hi)) w hw'] at bd
      have aux := pow_le_pow_left₀ (abs_nonneg _) bd 2
      rw [sq_abs] at aux
      exact abs_le.mpr (by constructor <;> nlinarith))
  exact ⟨Y,hY,count,(mass 0).1,(mass 0).2.1,fun r => (mass r).2.2,approx,
    adjoint_short_transfer E kp hG.le hc₀ k (fun u => le_trans (by decide : 2 ≤ 4) (hk u))
      weight sv normLaw hY count (fun i hi => (approx i hi).2)⟩

end QuadraticTwists.Hilbert.Hecke
