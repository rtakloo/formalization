import HilbertMellinClass
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Manuscript v1.tex §29, lines 6874–6878. Count inducing characters
with a fixed infinity type by descending their quotients, then sum over
sign patterns and extension labels. Dedekind independence bounds the
number of characters of a finite quotient by its order. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Classical
set_option maxHeartbeats 1200000

theorem adjoint_ray_fiber {G R ι : Type} [CommGroup G] [CommGroup R] [Fintype R]
    (π : G →* R) (hp : Function.Surjective π)
    (s : Finset ι) (χ : ι → G →* ℂˣ) (hinj : Set.InjOn χ s)
    (h : ∀ i ∈ s, ∀ j ∈ s, ∀ x, π x = 1 → χ i x = χ j x) :
    s.card ≤ Fintype.card R := by
  by_cases hs : s.Nonempty
  · obtain ⟨j,hj⟩ := hs
    let r := Function.surjInv hp
    have hr : Function.RightInverse r π := Function.rightInverse_surjInv hp
    let q := fun i : s => χ i.val / χ j
    have ker (i : s) : π.ker ≤ (q i).ker := by
      intro x hx
      rw [MonoidHom.mem_ker]
      exact div_eq_one.mpr (h i.val i.property j hj x hx)
    let ψ := fun i : s => (Units.coeHom ℂ).comp (π.liftOfRightInverseAux r hr (q i) (ker i))
    have comp (i : s) (x : G) : ψ i (π x) = (q i x : ℂ) := by
      unfold ψ
      rw [MonoidHom.comp_apply,MonoidHom.liftOfRightInverseAux_comp_apply]
      rfl
    have hi : Function.Injective ψ := by
      intro i k he
      apply Subtype.ext
      apply hinj i.property k.property
      apply MonoidHom.ext
      intro x
      have eq : q i x = q k x := Units.ext (by rw [← comp,← comp,he])
      change χ i.val x / χ j x = χ k.val x / χ j x at eq
      exact div_left_inj.mp eq
    simpa only [Fintype.card_coe,Module.finrank_pi] using
      ((linearIndependent_monoidHom R ℂ).comp ψ hi).fintype_card_le_finrank
  simp [not_nonempty_iff_eq_empty.mp hs]

variable {F K ι : Type} [Field F] [NumberField F] [Field K] [NumberField K]
local notation "V" => InfinitePlace F
local notation "P" => FinitePlace K
local notation "U" => AdeleRing (𝓞 K) K

/-- The bound depends on the ray group and on the number of signs.
The infinity factor itself may vary with the weight. -/
theorem adjoint_inducing_signs {R : Type} [CommGroup R] [Fintype R]
    (s : Finset ι) (sign : ι → V → Bool)
    (π : mellinClass K →* R) (hp : Function.Surjective π)
    (m : P → ℕ)
    (hr : ∀ x, π x = 1 → ∃ y : Uˣ, (y : mellinClass K) = x ∧
      ∀ w : P, ‖(mellinFiniteUnit w y).val‖ = 1 ∧
        ‖(mellinFiniteUnit w y).val - 1‖ ≤ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹)^(m w))
    (χ : ι → mellinClass K →* ℂˣ) (hinj : Set.InjOn χ s)
    (arch : (V → Bool) → InfiniteAdeleRing K → ℂˣ)
    (ν : ι → ∀ w : P, (fieldAt w)ˣ →* ℂˣ)
    (hprod : ∀ i ∈ s, ∀ y : Uˣ, χ i (y : mellinClass K) =
      arch (sign i) y.val.1 * ∏ᶠ w, ν i w (mellinFiniteUnit w y))
    (hcond : ∀ i ∈ s, ∀ w : P, ∀ u : (fieldAt w)ˣ, ‖u.val‖ = 1 →
      ‖u.val - 1‖ ≤ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹)^(m w) → ν i w u = 1) :
    s.card ≤ 2 ^ Fintype.card V * Fintype.card R := by
  have cap (t : V → Bool) : (s.filter fun i => sign i = t).card ≤ Fintype.card R := by
    refine adjoint_ray_fiber (G:=mellinClass K) (R:=R) π hp (s.filter fun i => sign i = t) χ (hinj.mono (fun _ h => (mem_filter.mp h).1)) ?_
    intro i hi j hj x hx
    obtain ⟨y,rfl,hy⟩ := hr x hx
    have eq (k : ι) (hk : k ∈ s) : χ k (y : mellinClass K) = arch (sign k) y.val.1 := by
      rw [hprod k hk y,finprod_eq_one_of_forall_eq_one
        (fun w => hcond k hk w _ (hy w).1 (hy w).2),mul_one]
    rw [eq i (mem_filter.mp hi).1,eq j (mem_filter.mp hj).1,
      (mem_filter.mp hi).2,(mem_filter.mp hj).2]
  rw [card_eq_sum_card_fiberwise (s:=s) (f:=sign) (t:=univ) (fun _ _ => mem_univ _)]
  refine (sum_le_sum (fun t _ => cap t)).trans_eq ?_
  simp [Fintype.card_fun]

/-- Keep the extension fields and ray group sizes fixed across weights.
The assignment of an inducing character to each form only has to be
injective within one extension. No uniqueness of induction is used. -/
theorem adjoint_inducing_count {Λ : Type} (labels : Finset Λ)
    (K₀ : Λ → Type) [∀ e, Field (K₀ e)] [∀ e, NumberField (K₀ e)]
    (R : Λ → Type) [∀ e, CommGroup (R e)] [∀ e, Fintype (R e)]
    (π : ∀ e, mellinClass (K₀ e) →* R e) (hp : ∀ e ∈ labels, Function.Surjective (π e))
    (m : ∀ e, FinitePlace (K₀ e) → ℕ)
    (hr : ∀ e ∈ labels, ∀ x, π e x = 1 →
      ∃ y : (AdeleRing (𝓞 (K₀ e)) (K₀ e))ˣ, (y : mellinClass (K₀ e)) = x ∧
        ∀ w : FinitePlace (K₀ e), ‖(mellinFiniteUnit w y).val‖ = 1 ∧
          ‖(mellinFiniteUnit w y).val - 1‖ ≤
            ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹)^(m e w))
    (D : Finset ι) (ext : ι → Λ) (he : ∀ i ∈ D, ext i ∈ labels)
    (sign : ι → V → Bool)
    (induce : ∀ e ∈ labels,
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
    D.card ≤ 2 ^ Fintype.card V * ∑ e ∈ labels, Fintype.card (R e) := by
  rw [card_eq_sum_card_fiberwise (s:=D) (f:=ext) (t:=labels) he,mul_sum]
  refine sum_le_sum fun e h => ?_
  obtain ⟨χ,arch,ν,hinj,hprod,hcond⟩ := induce e h
  exact adjoint_inducing_signs (K:=K₀ e) (R:=R e) _ sign (π e) (hp e h) (m e)
    (hr e h) χ hinj arch ν hprod hcond

end QuadraticTwists.Hilbert.Hecke
