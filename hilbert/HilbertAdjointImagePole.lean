import HilbertAdjointSimplePole
import HilbertAdjointRayTransport

/-! §29, 6920–6958. Compute the deleted values on a signed image using
independently completed Rankin products. Charge missing image poles and
bound all discrepancies, including rows without a residue calculation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Finset
open scoped Classical Topology
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

/-- The formula is used only at rows with a verified simple pole. -/
def adjointImageValue (E : Finset P) (β : P × Fin 3 → ℂ)
    (n : V → ℕ) (R : ℂ → ℂ) (c : ℂ) : ℂ :=
  limUnder (𝓝[≠] (1 : ℂ)) (fun s => (s-1)*R s) / Complex.exp c /
    adjointGammaFactor (fun v => n v + 1) 1 / (idealClassResidue F : ℂ) *
    adjointDeletion E β 1

theorem adjoint_image_pole {E : Finset P} {a : P → ℂˣ} {β : P × Fin 3 → ℂ}
    (ha : ∀ w ∉ E, ‖(a w : ℂ)‖ = 1)
    (hb : ∀ j, j.1 ∈ E → ‖β j‖ ≤ 1) (ht : adjointTripleMatch E a β)
    (n : V → ℕ) (R : ℂ → ℂ) (c : ℂ) (hm : MeromorphicAt R 1)
    (ho : hm.order = ((-1 : ℤ) : WithTop ℤ))
    (matchR : ∀ᶠ s in 𝓝[{s : ℂ | 1 < s.re}] 1,
      R s = Complex.exp (c*s) *
        ((∏' w : P, (1-adjointPrimePower w s)⁻¹ * adjointTriple β w s) *
          (Complex.Gammaℝ s ^ Fintype.card V *
            adjointGammaFactor (fun v => n v + 1) s))) :
    let A := adjointImageValue E β n R c
    (A.re : ℂ) = A ∧ 0 < A.re ∧ adjointRayValue E (fun w => adjointTraceSq (a w)) A := by
  obtain ⟨r,lim,hr,pole⟩ := adjoint_simple_completed β n hm ho c matchR
  obtain ⟨ρ,hρ,hn,eq⟩ := adjoint_extract_rankin n pole hr
  obtain ⟨re,pos,ray,_⟩ := adjoint_rankin_boundary E ha hb ht hρ hn
  have h := (adjoint_arch_pole n).2
  dsimp only [adjointImageValue]
  rw [lim.limUnder_eq, ← eq, mul_div_cancel_right₀ _ h]
  exact ⟨re,pos,ray⟩

theorem adjoint_image_carrier {ι Λ : Type} {E : Finset P}
    {level : P → ℝ} {cuspidal : Λ → Prop} {central : Λ → ℝ → ℂ}
    {conduct : Λ → ℝ} {full : Λ → ℂ → ℂ} {H J : ℝ}
    {h : V → ℕ} {Ω : Finset ι} {a b : ι → P → ℂˣ} {Z W : ι → ℂ}
    (t : ι → ι) (ht : Function.Involutive t)
    (src : adjointCarrierLift E level cuspidal central conduct full H J h Ω a Z)
    (agree : ∀ i ∈ Ω, ∀ w ∉ E, ‖(a i w:ℂ)‖ = 1 ∧ ‖(b (t i) w:ℂ)‖ = 1 ∧
      adjointTraceSq (a i w) = adjointTraceSq (b (t i) w))
    (reg : ∀ l, cuspidal l → (∀ u : ℝ, 0 < u → central l u = 1) →
      DifferentiableOn ℂ (full l) {z | 1 < z.re} ∧ ContinuousAt (full l) 1)
    (D : Finset ι) (data : ∀ i ∈ Ω.image t \ D,
      ∃ (β : P × Fin 3 → ℂ) (n : V → ℕ) (R : ℂ → ℂ) (c : ℂ) (hm : MeromorphicAt R 1),
        (∀ j, j.1 ∈ E → ‖β j‖ ≤ 1) ∧ adjointTripleMatch E (b i) β ∧
        hm.order = ((-1 : ℤ) : WithTop ℤ) ∧
        (∀ᶠ s in 𝓝[{s : ℂ | 1 < s.re}] 1,
          R s = Complex.exp (c*s) *
            ((∏' w : P, (1-adjointPrimePower w s)⁻¹ * adjointTriple β w s) *
              (Complex.Gammaℝ s ^ Fintype.card V *
                adjointGammaFactor (fun v => n v + 1) s))) ∧
        W i = adjointImageValue E β n R c) :
    adjointCarrierLift E level cuspidal central conduct full
      (H + ((Ω.image t ∩ D).card:ℝ)) J h (Ω.image t) b W ∧
    (∀ i ∈ Ω.image t \ D, ((W i).re : ℂ) = W i ∧ 0 < (W i).re) ∧
    (((Ω.image t).filter (fun i => W i ≠ Z (t i))).card:ℝ) ≤ H + ((Ω.image t ∩ D).card:ℝ) := by
  have info (i : ι) (hi : i ∈ Ω.image t \ D) :
      ((W i).re : ℂ) = W i ∧ 0 < (W i).re ∧
      adjointRayValue E (fun w => adjointTraceSq (b i w)) (W i) := by
    obtain ⟨β,n,R,c,hm,hb,hb',ho,prod,eq⟩ := data i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_sdiff.mp hi).1
    rw [eq]
    exact adjoint_image_pole (fun w hw => (agree j hj w hw).2.1) hb hb' n R c hm ho prod
  obtain ⟨lift,err⟩ := adjoint_ray_transport t ht src agree reg D
    (W := W) (fun i hi => (info i hi).2.2)
  refine ⟨lift,fun i hi => ⟨(info i hi).1,(info i hi).2.1⟩,?_⟩
  let A := (Ω.image t \ D).filter (fun i => W i ≠ Z (t i))
  have sub : (Ω.image t).filter (fun i => W i ≠ Z (t i)) ⊆ A ∪ (Ω.image t ∩ D) := by
    intro i hi
    obtain ⟨hm,ne⟩ := mem_filter.mp hi
    by_cases hd : i ∈ D
    · exact mem_union_right _ (mem_inter.mpr ⟨hm,hd⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hm,hd⟩,ne⟩)
  exact le_trans (Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le _ _)))
    (by rw [Nat.cast_add]; exact add_le_add_right err _)

end QuadraticTwists.Hilbert.Hecke
