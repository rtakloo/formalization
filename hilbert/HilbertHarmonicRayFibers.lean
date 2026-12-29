import HilbertAdjointHeckeFiber
import HilbertAdjointDihedralBound
import HilbertAdjointIntrinsicRows

/-! §29, lines 6840–6895. The common central character and the finite
ray quotients give uniform constants before the weight and row are chosen.
Ramakrishnan's twist criterion, induction and local conductor information
remain explicit inputs. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter Topology Asymptotics
open scoped Classical
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 300000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "P" => FinitePlace F
local notation "Xχ" => (mellinClass F →* ℂˣ)
local notation "I₀" => (AdeleRing (𝓞 F) F)ˣ

theorem harmonic_ray_fibers (E : Finset P)
    (K₀ : Xχ → Type) [∀ e, Field (K₀ e)] [∀ e, NumberField (K₀ e)]
    (T : ∀ e, Finset (FinitePlace (K₀ e)))
    (m : ∀ e, FinitePlace (K₀ e) → ℕ)
    (support : ∀ e, ∀ w ∉ T e, m e w = 0) :
    ∃ (X : Finset Xχ) (B : ℕ), 1 ∈ X ∧
    ∀ (ι Λ : Type) (Ω D : Finset ι), D ⊆ Ω →
    ∀ (lift : ι → Λ) (ω : ι → Xχ) (twisted : Xχ → ι → ι → Prop) (agree : ι → ι → P → Prop),
    (∀ i ∈ Ω, ∀ j ∈ Ω, ω i = ω j) →
    (∀ i ∈ Ω \ D, ∀ j ∈ Ω \ D, lift i = lift j → ∀ᶠ w in cofinite, agree i j w) →
    (∀ i ∈ Ω \ D, ∀ j ∈ Ω \ D, (∀ᶠ w in cofinite, agree i j w) → ∃ χ, twisted χ i j) →
    (∀ χ i, ∀ j ∈ Ω, ∀ k ∈ Ω, twisted χ i j → twisted χ i k → j = k) →
    (∀ χ i j, i ∈ Ω → j ∈ Ω → twisted χ i j →
      (∀ x, ω j x = χ (x^2) * ω i x) ∧
      (∃ (U : Finset P) (n : P → ℕ), (∀ w ∉ U, n w = 0) ∧
        ∀ y : I₀, adjointRayIdele n y → χ (y : mellinClass F) = 1) ∧
      ∀ w ∉ E, ∀ y : I₀, (∀ v, 0 < (mellinRealUnit v y).val) →
        ‖(mellinFiniteUnit w y).val‖ = 1 →
        (∀ u, u ≠ w → mellinFiniteUnit u y = 1) → χ (y : mellinClass F) = 1) →
    ∀ ext : ι → Xχ, (∀ i ∈ D, ext i ≠ 1 ∧ twisted (ext i) i i) →
    ∀ sign : ι → InfinitePlace F → Bool,
    (∀ e ∈ X.erase 1, let s := D.filter fun i => ext i = e
      ∃ (χ : ι → mellinClass (K₀ e) →* ℂˣ)
        (arch : (InfinitePlace F → Bool) → InfiniteAdeleRing (K₀ e) → ℂˣ)
        (ν : ι → ∀ w : FinitePlace (K₀ e), (fieldAt w)ˣ →* ℂˣ),
        Set.InjOn χ ↑s ∧
        (∀ i ∈ s, ∀ y : (AdeleRing (𝓞 (K₀ e)) (K₀ e))ˣ,
          χ i (y : mellinClass (K₀ e)) = arch (sign i) y.val.1 *
            ∏ᶠ w, ν i w (mellinFiniteUnit w y)) ∧
        ∀ i ∈ s, ∀ w (u : (fieldAt w)ˣ), ‖u.val‖ = 1 →
          ‖u.val - 1‖ ≤ (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹ ^ m e w → ν i w u = 1) →
    (∀ χ i j, i ∈ Ω → j ∈ Ω → twisted χ i j → ∀ x, χ x ^ 2 = 1) ∧
    D.card ≤ B ∧
    (∀ i ∈ D, ext i ∈ X.erase 1) ∧
    (∀ t : Finset Λ, (Ω.filter fun i => lift i ∈ t).card ≤ B + t.card * X.card) ∧
    ∃ tw : Xχ → ι → ι,
      (∀ i ∈ Ω \ D, ∀ j ∈ Ω \ D, lift i = lift j → ∃ χ ∈ X, tw χ i = j) ∧
      ∀ K : ℝ, 1 ≤ K → (D.card:ℝ) ≤ (B:ℝ) * K^(1/16:ℝ) ∧
      ∀ (t : ι → ι), Function.Involutive t →
      ∀ (G : ℝ) (M : ℕ) (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ)
        (a b : ι → P → ℂˣ) (R : ι → P → ℂ → ℂ),
      (∀ i ∈ Ω \ D, lift i ∈ family (K^(2+1:ℝ))) →
      (∀ i ∈ Ω \ D, ∀ w ∉ E, ‖(a i w:ℂ)‖ = 1 ∧
        (b (t i) w = a i w ∨ b (t i) w = -a i w ∨
          b (t i) w = (a i w)⁻¹ ∨ b (t i) w = -(a i w)⁻¹)) →
      (∀ i ∈ Ω \ D, let f := full (lift i)
        adjointDetModels E (fun w s => R i w (adjointPrimePower w s)) ∧
        adjointDetRay E (a i) (R i) f ∧
        (∃ c < Real.pi/3, ∃ B₁, f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
          𝓟 (Complex.re ⁻¹' Set.Ioo (-1) 2)] fun z => Real.exp (B₁ * Real.exp (c * |z.im|))) ∧
        (∀ z : ℂ, z.re = 2 → ‖f z‖ ≤ K^G) ∧
        (∀ z : ℂ, z.re = -1 → ‖f z‖ ≤ K^G * (2+|z.im|)^M)) →
      adjointImageLift (Χ:=Xχ) E G M B X.card 0 family full K Ω t b := by
  obtain ⟨X,one,fibers⟩ := adjoint_lift_fiber_hecke E
  obtain ⟨B,bound⟩ := adjoint_dihedral_bound X K₀ T m support
  refine ⟨X,B,one,?_⟩
  intro ι Λ Ω D sub lift ω twisted agree same equal ram unique law ext self sign inducing
  let rel := fun χ i j => j ∈ Ω ∧ twisted χ i j
  have quadratic (χ i j) (hi : i ∈ Ω) (hj : j ∈ Ω) (h : twisted χ i j) (x) :
      χ x ^ 2 = 1 := by
    have eq := (law χ i j hi hj h).1 x
    rw [← same i hi j hj,map_pow] at eq
    exact mul_right_cancel (eq.symm.trans (one_mul _).symm)
  obtain ⟨mem,tw,hit,card⟩ := fibers ι Λ Ω D lift ω rel agree same equal
    (fun i hi j hj h => by
      obtain ⟨χ,hχ⟩ := ram i hi j hj h
      exact ⟨χ,(mem_sdiff.mp hj).1,hχ⟩)
    (fun χ i j k h h' => unique χ i j h.1 k h'.1 h.2 h'.2)
    (fun χ i j hi hj h => ⟨fun x => by rw [quadratic χ i j hi hj h.2 x,mul_one,same i hi j hj],
      (law χ i j hi hj h.2).2⟩)
  have hD := bound ι Ω rel mem D sub ext
    (fun i hi => ⟨(self i hi).1,sub hi,(self i hi).2⟩) sign inducing
  refine ⟨quadratic,hD,fun i hi => mem_erase.mpr ⟨(self i hi).1,
    mem i (sub hi) _ ⟨sub hi,(self i hi).2⟩⟩,?_,tw,hit,?_⟩
  · intro t
    have incl : (Ω.filter fun i => lift i ∈ t) ⊆ D ∪ ((Ω \ D).filter fun i => lift i ∈ t) := by
      intro i hi
      obtain ⟨hi,h⟩ := mem_filter.mp hi
      by_cases hd : i ∈ D
      · exact mem_union_left _ hd
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,hd⟩,h⟩)
    exact (card_le_card incl).trans ((card_union_le _ _).trans (Nat.add_le_add hD (card t)))
  intro K hk
  have small : (D.card:ℝ) ≤ (B:ℝ) * K^(1/16:ℝ) :=
    (Nat.cast_le.mpr hD).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow hk (by norm_num)))
  refine ⟨small,?_⟩
  intro t inv G M family full a b R familyMem roots model
  exact ⟨D,∅,X,lift,tw,a,R,small,le_rfl,by simp,inv,familyMem,hit,
    fun i hi _ => roots i hi,model⟩

end QuadraticTwists.Hilbert.Hecke
