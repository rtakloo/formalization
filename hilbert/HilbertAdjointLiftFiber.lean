import HilbertAdjointTwistBound
import HilbertAdjointInducingCount
import HilbertAdjointExceptional
import HilbertMixedFiniteLift

/-! §29, lines 6841–6855 and 6889–6895. The implication from
almost-everywhere equality of adjoint parameters to a character twist
is an explicit input for unitary cuspidal GL₂ representations, from
D. Ramakrishnan, Modularity of the Rankin–Selberg L-series, and
multiplicity one for SL(2), Ann. of Math. (2) 152 (2000), 45–111,
Theorem 4.1.2, p. 90 (arXiv:math/0007203v1). No uniqueness of the
character is used. The conductor sum outside E is the principal
series input from Schmidt §1.2 as in the manuscript. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter
open scoped Classical
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "Xχ" => (mellinClass F →* ℂˣ)
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem adjoint_local_quadratic (χ : Xχ) (ν : ∀ w : P, (fieldAt w)ˣ →* ℂˣ)
    (hχ : ∀ x, χ x ^ 2 = 1)
    (prod : ∀ y : Uˣ, (∀ v, 0 < (mellinRealUnit v y).val) →
      χ (y : mellinClass F) = ∏ᶠ w, ν w (mellinFiniteUnit w y)) :
    ∀ w x, ν w x ^ 2 = 1 := by
  intro w x
  let T : Finset P := {w}
  let f : ∀ v : T, (fieldAt v.val)ˣ := fun v =>
    (mem_singleton.mp v.property : v.val = w).symm ▸ x
  obtain ⟨z,hz,ez⟩ := mixed_finite_lift T f
  let y : Uˣ := ⟨(1,z.val),(1,(z⁻¹).val),Prod.ext (one_mul _) z.val_inv,
    Prod.ext (one_mul _) z.inv_val⟩
  have hv (j : InfinitePlace F) : 0 < (mellinRealUnit j y).val := by
    change 0 < archCoord j 1
    rw [map_one]
    exact zero_lt_one
  have hw : mellinFiniteUnit w y = x := by
    apply Units.ext
    exact ez ⟨w,mem_singleton_self _⟩
  have ht : Function.mulSupport (fun v => ν v (mellinFiniteUnit v y)) ⊆ (T : Set P) := by
    intro v h
    by_contra hn
    have eq : mellinFiniteUnit v y = 1 := by
      apply Units.ext
      exact hz v.maximalIdeal (by rwa [FinitePlace.mk_maximalIdeal])
    exact h (by dsimp only; rw [eq,map_one])
  have H := hχ (y : mellinClass F)
  rw [prod y hv,finprod_eq_prod_of_mulSupport_subset _ ht,show T = {w} from rfl,
    prod_singleton,hw] at H
  exact H

theorem adjoint_lift_fiber (E : Finset P)
    (cond : ∀ w : P, ((fieldAt w)ˣ →* ℂˣ) → ℕ)
    (hc0 : ∀ w ν, cond w ν = 0 ↔ ∀ u, adjointRayUnit w 0 u → ν u = 1)
    (hc : ∀ w ν, (∀ x, ν x ^ 2 = 1) → ∀ m, cond w ν ≤ m →
      ∀ u, adjointRayUnit w m u → ν u = 1)
    (sq : ∀ w ∈ E, ∃ (R : Type) (_ : CommGroup R) (_ : Fintype R)
      (π : (fieldAt w)ˣ →* R), Function.Surjective π ∧ ∀ x, π x = 1 → ∃ y, x = y^2)
    (ray : ∀ m : P → ℕ, (∀ w ∉ E, m w = 0) →
      ∃ (R : Type) (_ : CommGroup R) (_ : Fintype R) (π : mellinClass F →* R),
        Function.Surjective π ∧ ∀ x, π x = 1 → ∃ y : Uˣ,
          (y : mellinClass F) = x ∧ (∀ v, 0 < (mellinRealUnit v y).val) ∧
          ∀ w, adjointRayUnit w (m w) (mellinFiniteUnit w y)) :
    ∃ X : Finset Xχ, (1 : Xχ) ∈ X ∧
    ∀ (ι Λ : Type) (Ω D : Finset ι) (lift : ι → Λ)
      (ω : ι → Xχ) (twisted : Xχ → ι → ι → Prop)
      (agree : ι → ι → P → Prop),
    (∀ i ∈ Ω, ∀ j ∈ Ω, ω i = ω j) →
    (∀ i ∈ Ω \ D, ∀ j ∈ Ω \ D, lift i = lift j → ∀ᶠ w in cofinite, agree i j w) →
    (∀ i ∈ Ω \ D, ∀ j ∈ Ω \ D, (∀ᶠ w in cofinite, agree i j w) → ∃ χ, twisted χ i j) →
    (∀ χ i j k, twisted χ i j → twisted χ i k → j = k) →
    (∀ χ i j, i ∈ Ω → j ∈ Ω → twisted χ i j →
      (∀ x, ω j x = ω i x * χ x ^ 2) ∧
      ∃ ν : ∀ w : P, (fieldAt w)ˣ →* ℂˣ,
        (∀ y : Uˣ, (∀ v, 0 < (mellinRealUnit v y).val) →
          χ (y : mellinClass F) = ∏ᶠ w, ν w (mellinFiniteUnit w y)) ∧
        ∀ w ∉ E, ∃ μ₁ μ₂, cond w μ₁ = 0 ∧ cond w μ₂ = 0 ∧
          cond w (μ₁ * ν w) + cond w (μ₂ * ν w) = 0) →
    (∀ i ∈ Ω, ∀ χ, twisted χ i i → χ ∈ X) ∧
    ∃ tw : Xχ → ι → ι,
      (∀ i ∈ Ω \ D, ∀ j ∈ Ω \ D, lift i = lift j → ∃ χ ∈ X, tw χ i = j) ∧
      ∀ t : Finset Λ, ((Ω \ D).filter (fun i => lift i ∈ t)).card ≤ t.card * X.card := by
  obtain ⟨X,m,_,h1,hX⟩ := adjoint_twist_list E cond hc0 hc sq ray
  refine ⟨X,h1,?_⟩
  intro ι Λ Ω D lift ω twisted agree central same ram unique localData
  have mem (i j : ι) (hi : i ∈ Ω) (hj : j ∈ Ω) (χ : Xχ) (h : twisted χ i j) :
      χ ∈ X := by
    obtain ⟨hw,ν,prod,pair⟩ := localData χ i j hi hj h
    have quad (x) : χ x ^ 2 = 1 := by
      apply mul_left_cancel (a := ω i x)
      rw [← hw x,central i hi j hj,mul_one]
    exact (hX χ ν quad (adjoint_local_quadratic χ ν quad prod) prod pair).2
  refine ⟨fun i hi χ h => mem i i hi hi χ h,?_⟩
  let tw := fun χ i => if h : ∃ j, twisted χ i j then h.choose else i
  have fiber (i) (hi : i ∈ Ω \ D) (j) (hj : j ∈ Ω \ D) (he : lift i = lift j) :
      ∃ χ ∈ X, tw χ i = j := by
    obtain ⟨χ,hχ⟩ := ram i hi j hj (same i hi j hj he)
    refine ⟨χ,mem i j (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 χ hχ,?_⟩
    have h : ∃ k, twisted χ i k := ⟨j,hχ⟩
    unfold tw
    rw [dif_pos h]
    exact unique χ i _ _ h.choose_spec hχ
  exact ⟨tw,fiber,fun t => adjoint_twist_fibers _ t X lift tw fiber⟩


/- Count dihedral rows separately. A nonidentity self-twist labels
the extension, while the inducing characters require their own ray
groups and angular signs. -/
omit [IsTotallyReal F] in
theorem adjoint_lift_dihedral {ι : Type} (Ω : Finset ι)
    (X : Finset Xχ) (twisted : Xχ → ι → ι → Prop)
    (hX : ∀ i ∈ Ω, ∀ χ, twisted χ i i → χ ∈ X)
    (K₀ : Xχ → Type) [∀ e, Field (K₀ e)] [∀ e, NumberField (K₀ e)]
    (R : Xχ → Type) [∀ e, CommGroup (R e)] [∀ e, Fintype (R e)]
    (π : ∀ e, mellinClass (K₀ e) →* R e) (hp : ∀ e ∈ (X.erase 1), Function.Surjective (π e))
    (m : ∀ e, FinitePlace (K₀ e) → ℕ)
    (hr : ∀ e ∈ (X.erase 1), ∀ x, π e x = 1 →
      ∃ y : (AdeleRing (𝓞 (K₀ e)) (K₀ e))ˣ, (y : mellinClass (K₀ e)) = x ∧
        ∀ w : FinitePlace (K₀ e), ‖(mellinFiniteUnit w y).val‖ = 1 ∧
          ‖(mellinFiniteUnit w y).val - 1‖ ≤
            ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹)^(m e w))
    (D : Finset ι) (sub : D ⊆ Ω) (ext : ι → Xχ)
    (self : ∀ i ∈ D, ext i ≠ 1 ∧ twisted (ext i) i i)
    (sign : ι → V → Bool)
    (induce : ∀ e ∈ (X.erase 1),
      let s := D.filter (fun i => ext i = e)
      ∃ (χ : ι → mellinClass (K₀ e) →* ℂˣ)
        (arch : (V → Bool) → InfiniteAdeleRing (K₀ e) → ℂˣ)
        (ν : ι → ∀ w : FinitePlace (K₀ e), (fieldAt w)ˣ →* ℂˣ),
        Set.InjOn χ s ∧
        (∀ i ∈ s, ∀ y : (AdeleRing (𝓞 (K₀ e)) (K₀ e))ˣ,
          χ i (y : mellinClass (K₀ e)) =
            arch (sign i) y.val.1 * ∏ᶠ w, ν i w (mellinFiniteUnit w y)) ∧
        (∀ i ∈ s, ∀ w, ∀ u : (fieldAt w)ˣ, ‖u.val‖ = 1 →
          ‖u.val - 1‖ ≤ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹)^(m e w) →
          ν i w u = 1)) :
    D.card ≤ 2 ^ Fintype.card V * ∑ e ∈ (X.erase 1), Fintype.card (R e) := by
  refine adjoint_inducing_count (F:=F) (X.erase 1) K₀ R π hp m hr D ext ?_ sign induce
  intro i hi
  exact mem_erase.mpr ⟨(self i hi).1,hX i (sub hi) _ (self i hi).2⟩

end QuadraticTwists.Hilbert.Hecke
