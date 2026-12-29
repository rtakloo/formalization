import HilbertAdjointZetaNormalization
import HilbertAdjointPacketRow

/-! §29, lines 6760–6790. Use the same completed adjoint value and
archimedean factors for the norm of each choice of local vectors.
The common coefficient of the two local integrals is computed by
deleting the new place from the product. No Euler product for the
adjoint at one is used. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
set_option maxHeartbeats 1800000

def adjointNormFactor (A : P → ℝ) (w : P) :=
  adjointZetaOne w * A w / adjointZetaTwo w

theorem adjoint_norm_finite_inverse (T : Finset P)
    (τ : ∀ w : P, fieldAt w → ℂ) (d : P → ℕ)
    (L : ∀ w : T, TracePlace w.val (τ w.val) (d w.val))
    (σ : ∀ w : T, (L w).D.Ω) (A : P → ℝ)
    (g : ∀ w : P, w ∉ T → AdjointGoodData w) :
    (∏' w, adjointFiniteRatio T τ d L σ A adjointZetaOne adjointZetaTwo g w).re =
      ∏ w ∈ T, (adjointNormFactor A w)⁻¹ := by
  rw [(adjoint_finite_hasProd T τ d L σ A adjointZetaOne adjointZetaTwo g).tprod_eq,
    Complex.ofReal_re,← prod_coe_sort T (fun w => (adjointNormFactor A w)⁻¹)]
  refine prod_congr rfl fun w _ => ?_
  rw [(adjoint_unit_norm w.val (L w) (σ w)).2,one_div]
  rfl

/-- The unramified parameter belongs to the original vector.
Values on S are unused. -/
def adjointNormParam (S : Finset P) (g : ∀ w : P, w ∉ S → AdjointGoodData w) (w : P) : ℂˣ :=
  if h : w ∉ S then (g w h).α else 1

def adjointNormLocal (S : Finset P) (g : ∀ w : P, w ∉ S → AdjointGoodData w)
    (A₀ : P → ℝ) (w : P) : ℝ :=
  if w ∈ S then A₀ w else
    let r := (↑(adjointQ w) : ℂ)⁻¹
    let a := (adjointNormParam S g w : ℂ)
    (((1-a^2*r)*(1-r)*(1-(a⁻¹)^2*r))⁻¹).re

theorem adjoint_norm_local_value (S : Finset P) (g : ∀ w : P, w ∉ S → AdjointGoodData w)
    (A₀ : P → ℝ) (w : P) (hw : w ∉ S) :
    let r := (↑(adjointQ w) : ℂ)⁻¹
    let a := ((g w hw).α : ℂ)
    (adjointNormLocal S g A₀ w : ℂ) = ((1-a^2*r)*(1-r)*(1-(a⁻¹)^2*r))⁻¹ := by
  simp only [adjointNormLocal,if_neg hw,adjointNormParam,dif_pos hw]
  exact adjoint_packet_real _ (g w hw).ha (adjointQ w)

/-- Factor the same normalized product twice, retaining the removed
spherical norm explicitly on the old side. -/
theorem adjoint_common_norm (T : Finset P) (w : P) (hw : w ∉ T)
    (g : AdjointGoodData w) {τ : fieldAt w → ℂ} {d : ℕ}
    (L : TracePlace w τ d) (σ : L.D.Ω) (A : P → ℝ)
    (hA : let r := (↑(adjointQ w) : ℂ)⁻¹
          let a := (g.α : ℂ)
          (A w : ℂ) = ((1-a^2*r)*(1-r)*(1-(a⁻¹)^2*r))⁻¹)
    (K b b' : ℝ)
    (ho : 1 = K * b * ∏ v ∈ T, (adjointNormFactor A v)⁻¹)
    (hn : 1 = K * b' * ∏ v ∈ insert w T, (adjointNormFactor A v)⁻¹) :
    let C := K * ∏ v ∈ insert w T, (adjointNormFactor A v)⁻¹
    (1 = C * b * (∫ y, ‖adjointNewvector w g.T g.u y‖^2 ∂g.ν)) ∧
    (1 = C * b' * (∫ y, ‖whittakerAt w L σ (L.h σ) y‖^2 ∂L.P.ν)) := by
  intro C
  obtain ⟨e,h₁,ha,h₂⟩ := adjoint_enlarge_mass w g (A w) hA
  have h : adjointNormFactor A w ≠ 0 := div_ne_zero (mul_ne_zero h₁ ha) h₂
  constructor
  · rw [e]
    change 1 = C * b * adjointNormFactor A w
    unfold C
    rw [prod_insert hw]
    calc
      _ = _ := ho
      _ = K * b * (∏ v ∈ T, (adjointNormFactor A v)⁻¹) *
          ((adjointNormFactor A w)⁻¹ * adjointNormFactor A w) := by rw [inv_mul_cancel₀ h,mul_one]
      _ = _ := by ring
  rw [(adjoint_unit_norm w L σ).2,mul_one]
  unfold C
  rw [mul_right_comm]
  exact hn

/-- Work simultaneously over any finite enlargement U, including S_R.
J is the adjoint value with S deleted throughout. As the vector changes,
J times the exceptional product stays fixed. -/
theorem adjoint_norm_enlargement {ι : Type*} (c : ℝ) (R : V → ℝ)
    (hc : 0 < c) (hr : ∀ v, 0 < R v)
    (s : Finset ι) (S U : Finset P) (hs : S ⊆ U)
    (n : V → ℕ) (he : ∀ v, Even (n v + 1))
    (τ : ∀ w : P, fieldAt w → ℂ) (d : P → ℕ)
    (L : ∀ w ∈ U, TracePlace w (τ w) (d w))
    (σ : ι → ∀ w hw, (L w hw).D.Ω) (A₀ : ι → P → ℝ)
    (g : ι → ∀ w : P, w ∉ S → AdjointGoodData w)
    (B : ι → V → ℝ) (ρ : ι → Finset P → ℂ) (J : ι → ℝ)
    (hn : ∀ T : Finset P, ∀ h : S ⊆ T, ∀ ht : T ⊆ U, ∀ i ∈ s,
      1 = c * ‖ρ i T‖^2 * (J i * (∏ w ∈ S, A₀ i w) * (∏ v, B i v)) *
      (∏ v, (∫ y : ℝˣ, ‖lowestWhittaker ((n v+1)/2) y.val‖^2 ∂mixedRealUnitsMeasure) /
        (R v * B i v)) *
      (∏' w, adjointFiniteRatio T τ d (fun w => L w.val (ht w.property))
        (fun w => σ i w.val (ht w.property)) (adjointNormLocal S (g i) (A₀ i))
        adjointZetaOne adjointZetaTwo (fun v hv => g i v (fun h' => hv (h h'))) w).re) :
    let D := Real.sqrt (absDiscWW F) * ∏ v, projMass (n v)
    let a := fun i => adjointNormParam S (g i)
    let A := fun i => adjointNormLocal S (g i) (A₀ i)
    let b := fun i T => ‖ρ i T‖^2
    let W := fun i => J i / adjointDeletedTwo S
    ∀ i ∈ s,
      (∀ w ∉ S, ‖(a i w:ℂ)‖ = 1) ∧
      0 < D ∧ 0 < adjointMass (b i) D S ∧
      adjointMass (b i) D S * W i = adjointFieldConstant c R / ∏ v, (n v : ℝ) ∧
      (∀ T, S ⊆ T → T ⊆ U → ∀ w (hw : w ∈ U \ S), w ∉ T →
        let h := (mem_sdiff.mp hw).1
        let G := g i w (mem_sdiff.mp hw).2
        (∃ C : ℝ, (1 = C * b i T * (∫ y, ‖adjointNewvector w G.T G.u y‖^2 ∂G.ν)) ∧
          (1 = C * b i (insert w T) *
            (∫ y, ‖whittakerAt w (L w h) (σ i w h) ((L w h).h (σ i w h)) y‖^2 ∂(L w h).P.ν))) ∧
        b i (insert w T) = b i T * (adjointZetaOne w * (A i w / adjointZetaTwo w)) ∧
        adjointMass (b i) D (insert w T) / adjointMass (b i) D T = A i w / adjointZetaTwo w) ∧
      let p := ∏ w ∈ U \ S, adjointWeight (adjointQ w) (2 * (a i w:ℂ).re)
      adjointMass (b i) D U = adjointMass (b i) D S * p ∧ 0 < p ∧
        p ≤ ∏ w ∈ U \ S, (1+(adjointQ w)⁻¹)/(1-(adjointQ w)⁻¹)^2 := by
  intro D a A b W i hi
  have base := adjoint_normalized_event c R hc hr s S n he τ d
    (fun w => L w.val (hs w.property)) (fun j w => σ j w.val (hs w.property))
    A g B ρ J (by
      intro j hj
      rw [show (∏ w ∈ S, A j w) = ∏ w ∈ S, A₀ j w from
        prod_congr rfl (fun w hw => if_pos hw)]
      exact hn S (Subset.refl _) hs j hj) i hi
  obtain ⟨_,_,hD,hm,_,_,_,heq⟩ := base
  let K := c * (J i * (∏ w ∈ S, A₀ i w) * (∏ v, B i v)) *
      (∏ v, (∫ y : ℝˣ, ‖lowestWhittaker ((n v+1)/2) y.val‖^2 ∂mixedRealUnitsMeasure) /
        (R v * B i v))
  have norm (T : Finset P) (h : S ⊆ T) (ht : T ⊆ U) :
      1 = K * b i T * ∏ v ∈ T, (adjointNormFactor (A i) v)⁻¹ := by
    have p := hn T h ht i hi
    rw [adjoint_norm_finite_inverse] at p
    unfold K b A
    exact p.trans (by ring)
  have pair (T : Finset P) (h : S ⊆ T) (ht : T ⊆ U) (w) (hw : w ∈ U \ S) (hw' : w ∉ T) :=
    adjoint_common_norm T w hw' (g i w (mem_sdiff.mp hw).2)
      (L w (mem_sdiff.mp hw).1) (σ i w (mem_sdiff.mp hw).1) (A i)
      (adjoint_norm_local_value S (g i) (A₀ i) w (mem_sdiff.mp hw).2)
      K (b i T) (b i (insert w T)) (norm T h ht)
      (norm _ (h.trans (subset_insert _ _)) (insert_subset (mem_sdiff.mp hw).1 ht))
  refine ⟨?_,hD,hm,heq,?_,?_⟩
  · intro w hw
    simp only [a,adjointNormParam,dif_pos hw]
    exact (g i w hw).ha
  · intro T h ht w hw hw' h' G
    obtain ⟨ho,hn'⟩ := pair T h ht w hw hw'
    have e := adjoint_enlarge w T hw' G (L w h') (σ i w h') (A i w)
      (adjoint_norm_local_value S (g i) (A₀ i) w (mem_sdiff.mp hw).2) _ _ _ D
      (J i) (adjointDeletedTwo T) hD.ne' ho hn'
    exact ⟨⟨_,ho,hn'⟩,e.1,e.2.2.2.2.1⟩
  · refine adjoint_weight_cutoff S U hs (fun w hw => g i w (mem_sdiff.mp hw).2)
      (fun w => 2 * (a i w:ℂ).re) (A i) ?_ ?_ (b i) D hD.ne' ?_
    · intro w hw
      simp only [a,adjointNormParam,dif_pos (mem_sdiff.mp hw).2]
    · exact fun w hw => adjoint_norm_local_value S (g i) (A₀ i) w (mem_sdiff.mp hw).2
    intro T h ht w hw hw'
    exact ⟨_,τ w,d w,L w (mem_sdiff.mp hw).1,σ i w (mem_sdiff.mp hw).1,pair T h ht w hw hw'⟩

end QuadraticTwists.Hilbert.Hecke
