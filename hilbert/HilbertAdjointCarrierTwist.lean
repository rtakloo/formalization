import HilbertAdjointRayUnique
import HilbertHarmonicTwistSummands

/-! §29, lines 6840–6855 and 6889–6895. Conjugate self-twists and lift
fibers by an indexing involution. In the lift transport only squared
traces are matched, including at zero and the tempered endpoints. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Finset
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
variable {ι : Type}

section Multipliers
variable {S : Type} [MeasurableSpace S] {μ : Measure S}
local notation "H" => Lp ℂ 2 μ

/-- A quadratic determinant multiplier preserves the entire relation
of a second multiplier sending one summand onto another. -/
theorem adjoint_multiplier_conjugacy
    (Q : ι → Submodule ℂ H) (t : ι → ι)
    (U V : H ≃ₗᵢ[ℂ] H) (f g : S → ℂ)
    (hu : ∀ z, ∀ᵐ x ∂μ, U z x = f x * z x)
    (hv : ∀ z, ∀ᵐ x ∂μ, V z x = g x * z x)
    (act : ∀ i z, U z ∈ Q (t i) ↔ z ∈ Q i) (i j : ι) :
    (∀ z, V z ∈ Q (t j) ↔ z ∈ Q (t i)) ↔
    (∀ z, V z ∈ Q j ↔ z ∈ Q i) := by
  have comm (z : H) : V (U z) = U (V z) := by
    apply Lp.ext
    filter_upwards [hv (U z),hu (V z),hu z,hv z] with x a b c d
    rw [a,b,c,d,mul_left_comm]
  constructor
  · intro h z
    simpa only [comm, act] using h (U z)
  · intro h y
    obtain ⟨z,rfl⟩ := U.surjective y
    rw [comm,act,act]
    exact h z

/-- Keep every possible witness, even when the inducing extension
is not unique. The finite family need not be invariant under t. -/
theorem adjoint_multiplier_exceptions {Χ : Type} [One Χ]
    (Q : ι → Submodule ℂ H) (t : ι → ι) (ht : Function.Involutive t)
    (U : H ≃ₗᵢ[ℂ] H) (V : Χ → H ≃ₗᵢ[ℂ] H)
    (f : S → ℂ) (g : Χ → S → ℂ)
    (hu : ∀ z, ∀ᵐ x ∂μ, U z x = f x * z x)
    (hv : ∀ χ z, ∀ᵐ x ∂μ, V χ z x = g χ x * z x)
    (act : ∀ i z, U z ∈ Q (t i) ↔ z ∈ Q i) (Ω : Finset ι) :
    let D := fun i => ∃ χ : Χ, χ ≠ 1 ∧ ∀ z, V χ z ∈ Q i ↔ z ∈ Q i
    (Ω.image t).filter D = (Ω.filter D).image t ∧
    ((Ω.image t).filter D).card = (Ω.filter D).card := by
  intro D
  have equiv (i : ι) : D (t i) ↔ D i := by
    exact exists_congr fun χ => and_congr_right fun _ =>
      adjoint_multiplier_conjugacy Q t U (V χ) f (g χ) hu (hv χ) act i i
  have eq : (Ω.image t).filter D = (Ω.filter D).image t := by
    ext j
    constructor
    · intro h
      obtain ⟨hm,hd⟩ := mem_filter.mp h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,(equiv i).mp hd⟩,rfl⟩
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hi).1,
        (equiv i).mpr (mem_filter.mp hi).2⟩
  exact ⟨eq,eq ▸ card_image_of_injective _ ht.injective⟩
end Multipliers

variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F

theorem adjoint_signed_triple {E : Finset P} {a b : P → ℂˣ}
    {β : P × Fin 3 → ℂ} (ha : adjointTripleMatch E a β)
    (agree : ∀ w ∉ E, ‖(a w:ℂ)‖ = 1 ∧ ‖(b w:ℂ)‖ = 1 ∧
      adjointTraceSq (a w) = adjointTraceSq (b w)) :
    adjointTripleMatch E b β := by
  let c : P → ℂˣ := fun w => if (b w:ℂ).re = (a w:ℂ).re then a w else -(a w)
  have hc : adjointTripleMatch E c β := by
    intro w hw
    obtain ⟨τ,h₀,h₁,h₂⟩ := ha w hw
    refine ⟨τ,?_,?_,h₂⟩
    · unfold c
      split <;> simpa using h₀
    · unfold c
      split <;> simpa using h₁
  apply adjoint_carrier_triple hc
  intro w hw
  obtain ⟨h₁,h₂,h₃⟩ := agree w hw
  unfold adjointTraceSq at h₃
  unfold c
  split
  · exact ⟨h₁,h₂,by assumption⟩
  · rename_i ne
    refine ⟨by simpa using h₁,h₂,?_⟩
    simp only [Units.val_neg,Complex.neg_re]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₃ with he | he
    · exact (ne (by linarith)).elim
    · linarith

/-- Reuse the same lift witnesses on the twisted image. No cuspidality,
ray, or deleted value condition is imposed on the discarded indices. -/
theorem adjoint_carrier_involution {Λ : Type} {E : Finset P}
    {level : P → ℝ} {cuspidal : Λ → Prop} {central : Λ → ℝ → ℂ}
    {conduct : Λ → ℝ} {full : Λ → ℂ → ℂ} {H J : ℝ}
    {h : InfinitePlace F → ℕ} {Ω : Finset ι} {a b : ι → P → ℂˣ} {Z : ι → ℂ}
    (t : ι → ι) (ht : Function.Involutive t)
    (src : adjointCarrierLift E level cuspidal central conduct full H J h Ω a Z)
    (agree : ∀ i ∈ Ω, ∀ w ∉ E, ‖(a i w:ℂ)‖ = 1 ∧ ‖(b (t i) w:ℂ)‖ = 1 ∧
      adjointTraceSq (a i w) = adjointTraceSq (b (t i) w)) :
    adjointCarrierLift E level cuspidal central conduct full H J h (Ω.image t) b (Z ∘ t) := by
  obtain ⟨Χ,Y,X,lift,tw,β,hy,hx,fib,row⟩ := src
  have back (i : ι) (hi : i ∈ Ω.image t \ Y.image t) : t i ∈ Ω \ Y := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    rw [ht j]
    exact mem_sdiff.mpr ⟨hj,fun e => hn (mem_image_of_mem t e)⟩
  refine ⟨Χ,Y.image t,X,lift ∘ t,fun χ i => t (tw χ (t i)),β ∘ t,
    by rwa [card_image_of_injective _ ht.injective],hx,?_,?_⟩
  · intro i hi j hj he
    obtain ⟨χ,hχ,eq⟩ := fib _ (back i hi) _ (back j hj) he
    exact ⟨χ,hχ,(congrArg t eq).trans (ht j)⟩
  · intro i hi
    have hi' := back i hi
    obtain ⟨cu,ce,bad,mat,ray,val,rest⟩ := row _ hi'
    refine ⟨cu,ce,bad,?_,ray,val,rest⟩
    have he := agree (t i) (mem_sdiff.mp hi').1
    rw [ht i] at he
    exact adjoint_signed_triple mat he

end QuadraticTwists.Hilbert.Hecke
