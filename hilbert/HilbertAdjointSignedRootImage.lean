import HilbertAdjointImagePole
import HilbertAdjointRankinRoots

/-! §29, 6920–6958. Control the exceptional cost on the source
of a signed involution, starting from the four tensor roots on its image. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter
open scoped Classical Topology
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

theorem adjoint_signed_root_match {a b : ℂˣ} (ha : ‖(a:ℂ)‖ = 1)
    (h : b = a ∨ b = -a ∨ b = a⁻¹ ∨ b = -a⁻¹) :
    ‖(b:ℂ)‖ = 1 ∧ adjointTraceSq a = adjointTraceSq b := by
  have hi : ‖((a⁻¹:ℂˣ):ℂ)‖ = 1 := by simp [ha]
  obtain ⟨hin,hneg⟩ := adjoint_trace_inverse a ha
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨ha,rfl⟩
  · exact ⟨by simpa using ha,hneg.symm⟩
  · exact ⟨hi,hin.symm⟩
  · exact ⟨by simpa using hi,hin.symm.trans (adjoint_trace_inverse _ hi).2.symm⟩

theorem adjoint_image_pull_card {ι : Type} (t : ι → ι) (ht : Function.Involutive t)
    (Ω D : Finset ι) :
    (Ω.image t ∩ D).card = (Ω.filter (fun i => t i ∈ D)).card := by
  have h : Ω.image t ∩ D = (Ω.filter (fun i => t i ∈ D)).image t := by
    ext j
    constructor
    · intro hj
      obtain ⟨hm,hd⟩ := mem_inter.mp hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hd⟩,rfl⟩
    · intro hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      obtain ⟨hm,hd⟩ := mem_filter.mp hi
      exact mem_inter.mpr ⟨mem_image_of_mem _ hm,hd⟩
  rw [h,card_image_of_injective _ ht.injective]

theorem adjoint_signed_root_image {ι Λ : Type} {E : Finset P}
    {level : P → ℝ} {cuspidal : Λ → Prop} {central : Λ → ℝ → ℂ}
    {conduct : Λ → ℝ} {full : Λ → ℂ → ℂ} {H J : ℝ}
    {h : V → ℕ} {Ω : Finset ι} {a : ι → P → ℂˣ} {Z W : ι → ℂ}
    (b : ι → P → Fin 2 → ℂˣ) (t : ι → ι) (ht : Function.Involutive t)
    (src : adjointCarrierLift E level cuspidal central conduct full H J h Ω a Z)
    (signed : ∀ i ∈ Ω, ∀ w ∉ E, ‖(a i w:ℂ)‖ = 1 ∧
      (b (t i) w 0 = a i w ∨ b (t i) w 0 = -a i w ∨
       b (t i) w 0 = (a i w)⁻¹ ∨ b (t i) w 0 = -(a i w)⁻¹))
    (reg : ∀ l, cuspidal l → (∀ u : ℝ, 0 < u → central l u = 1) →
      DifferentiableOn ℂ (full l) {z | 1 < z.re} ∧ ContinuousAt (full l) 1)
    (D : Finset ι) (data : ∀ i ∈ Ω, t i ∉ D →
      ∃ (β : P × Fin 3 → ℂ) (n : V → ℕ) (R : ℂ → ℂ) (c : ℂ) (T : P → ℂ → ℂ)
        (hm : MeromorphicAt R 1),
        (∀ j, j.1 ∈ E → ‖β j‖ ≤ 1) ∧ adjointTripleMatch E (a i) β ∧
        (∀ w ∉ E, b (t i) w 0 * b (t i) w 1 = 1) ∧
        hm.order = ((-1 : ℤ) : WithTop ℤ) ∧
        (∀ᶠ s in 𝓝[{s : ℂ | 1 < s.re}] 1, ∀ w ∉ E, T w s =
          ∏ k : Fin 2, ∏ j : Fin 2,
            (1 - ((b (t i) w k : ℂ) / (b (t i) w j : ℂ)) * adjointPrimePower w s)⁻¹) ∧
        (∀ᶠ s in 𝓝[{s : ℂ | 1 < s.re}] 1, ∀ w ∈ E,
          T w s = (1-adjointPrimePower w s)⁻¹ * adjointTriple β w s) ∧
        (∀ᶠ s in 𝓝[{s : ℂ | 1 < s.re}] 1,
          R s = Complex.exp (c*s) * ((∏' w, T w s) *
            ∏ v : V, Complex.Gammaℂ s * Complex.Gammaℂ (s + (n v : ℂ)))) ∧
        W (t i) = adjointImageValue E β n R c) :
    adjointCarrierLift E level cuspidal central conduct full
      (H + ((Ω.filter (fun i => t i ∈ D)).card:ℝ)) J h (Ω.image t) (fun i w => b i w 0) W ∧
    (∀ i ∈ Ω.image t \ D, ((W i).re : ℂ) = W i ∧ 0 < (W i).re) ∧
    (((Ω.image t).filter (fun i => W i ≠ Z (t i))).card:ℝ) ≤
      H + ((Ω.filter (fun i => t i ∈ D)).card:ℝ) := by
  have agree (i : ι) (hi : i ∈ Ω) (w : P) (hw : w ∉ E) :
      ‖(a i w:ℂ)‖ = 1 ∧ ‖(b (t i) w 0:ℂ)‖ = 1 ∧
      adjointTraceSq (a i w) = adjointTraceSq (b (t i) w 0) := by
    obtain ⟨ha,hs⟩ := signed i hi w hw
    exact ⟨ha,adjoint_signed_root_match ha hs⟩
  rw [← adjoint_image_pull_card t ht Ω D]
  apply adjoint_image_carrier (b := fun i w => b i w 0) t ht src agree reg D
  intro j hj
  obtain ⟨hj,nd⟩ := mem_sdiff.mp hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  obtain ⟨β,n,R,c,T,hm,hβ,mat,det,ho,good,bad,prod,val⟩ := data i hi nd
  have hmatch := adjoint_signed_triple (b := fun w => b (t i) w 0) mat (agree i hi)
  refine ⟨β,n,R,c,hm,hβ,hmatch,ho,?_,val⟩
  filter_upwards [good,bad,prod] with s hs hb he
  rw [he, adjoint_rankin_real_roots n s]
  have eq : (fun w => T w s) =
      fun w => (1-adjointPrimePower w s)⁻¹ * adjointTriple β w s := by
    funext w
    by_cases hw : w ∈ E
    · exact hb w hw
    exact (hs w hw).trans (adjoint_rankin_good_roots (a := b (t i)) hmatch w hw (det w hw) s)
  rw [eq]

end QuadraticTwists.Hilbert.Hecke
