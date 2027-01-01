import Manin.UnitaryActualTorusFinite

/-! §§18, 20 and 35 (v1 lines 5149–5164, 5755–5765 and 7964–7976).
The compactification classes form `X`, the open classes form `B`, and
`L` is the localization kernel in `B`. The coarse quotient is `Q`.
The geometric identification of the Brauer locus and the arithmetic
evaluation and measure comparisons are inputs. -/

namespace Manin

variable {X B Q : Type*} [AddCommGroup X] [AddCommGroup B] [CommGroup Q]
    (ext : X →+ B) (ev : B →+ Additive (Q →* ℂˣ)) {L : AddSubgroup B}

/-- Purity and local vanishing of residues put the localization kernel
inside the image of the compactification classes. -/
theorem unitary_selected_local_le {ι : Type*} {R : ι → Type*} [∀ i, AddCommGroup (R i)]
    (res : B →+ ∀ i, R i) (hlocal : L ≤ res.ker) (hpurity : ext.range = res.ker) :
    L ≤ ext.range := by
  rw [hpurity]
  exact hlocal

variable [Finite X]

/-- The kernel of evaluation on compactification classes maps bijectively
to the localization kernel under restriction. -/
theorem unitary_selected_order (hinj : Function.Injective ext) (hker : ev.ker = L)
    (hle : L ≤ ext.range) :
    Nat.card L * Nat.card (AddMonoidHom.range (N := Additive (Q →* ℂˣ)) (ev.comp ext)) =
      Nat.card X ∧
    Nat.card (AddMonoidHom.range (N := Additive (Q →* ℂˣ)) (ev.comp ext)) =
      Nat.card X / Nat.card L := by
  have hk : Nat.card (AddMonoidHom.rangeRestrict (N := Additive (Q →* ℂˣ)) (ev.comp ext)).ker =
      Nat.card L := by
    rw [AddMonoidHom.ker_rangeRestrict (N := Additive (Q →* ℂˣ)), ← AddMonoidHom.comap_ker, hker]
    calc
      Nat.card (L.comap ext) = Nat.card ((L.comap ext).map ext) :=
        Nat.card_congr ((L.comap ext).equivMapOfInjective ext hinj).toEquiv
      _ = Nat.card L := by rw [AddSubgroup.map_comap_eq_self hle]
  have hp := AddMonoidHom.rangeRestrict_surjective (N := Additive (Q →* ℂˣ)) (ev.comp ext)
  letI := Finite.of_surjective _ hp
  have h := unitary_torus_selected_order _ hp
  rw [hk] at h
  exact h

variable {A : Type*} (ξ : A → Q) {BM : Set A}

omit [Finite X] in
/-- The common kernel of the selected characters is the locus cut out by
all compactification classes, pulled back along the coarse quotient map. -/
theorem unitary_selected_locus :
    brauerSet (fun χ : AddMonoidHom.range (N := Additive (Q →* ℂˣ)) (ev.comp ext) ↦
      fun z ↦ (χ.val.toMul (ξ z) : ℂ)) =
      brauerSet (fun x : X ↦ fun z ↦ ((ev (ext x)).toMul (ξ z) : ℂ)) := by
  ext z
  refine ⟨fun h x ↦ h (AddMonoidHom.rangeRestrict (N := Additive (Q →* ℂˣ)) (ev.comp ext) x),
    ?_⟩
  intro h χ
  obtain ⟨x, rfl⟩ := AddMonoidHom.rangeRestrict_surjective (N := Additive (Q →* ℂˣ))
    (ev.comp ext) χ
  exact h x

/-- Orthogonality for the selected coarse characters, with the geometric
Brauer locus supplied by the evaluation comparison. -/
theorem unitary_selected_orthogonality
    [Fintype (AddMonoidHom.range (N := Additive (Q →* ℂˣ)) (ev.comp ext))]
    (hinj : Function.Injective ext) (hker : ev.ker = L) (hle : L ≤ ext.range)
    (hBM : brauerSet (fun x : X ↦ fun z ↦ ((ev (ext x)).toMul (ξ z) : ℂ)) = BM)
    (z : A) :
    (∑ χ : AddMonoidHom.range (N := Additive (Q →* ℂˣ)) (ev.comp ext),
      (χ.val.toMul (ξ z) : ℂ)) =
      BM.indicator (fun _ ↦ (↑(Nat.card X / Nat.card L) : ℂ)) z := by
  have hsum := sum_brauer_eval
    (ev := fun χ : AddMonoidHom.range (N := Additive (Q →* ℂˣ)) (ev.comp ext) ↦
      fun y ↦ (χ.val.toMul (ξ y) : ℂ))
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) z
  rw [unitary_selected_locus ext ev ξ, hBM, ← Nat.card_eq_fintype_card,
    (unitary_selected_order ext ev hinj hker hle).2] at hsum
  exact hsum

open Filter MeasureTheory
open scoped Topology

variable [MeasurableSpace A] {μ : Measure A}
    {i : ℕ} {τ : ℝ}

/-- After unfolding the selected coefficients, the Tamagawa denominator
cancels the localization factor in the selected order. -/
theorem unitary_selected_integral
    [Fintype (AddMonoidHom.range (N := Additive (Q →* ℂˣ)) (ev.comp ext))]
    (hinj : Function.Injective ext) (hker : ev.ker = L)
    (hle : L ≤ ext.range)
    (hBM : brauerSet (fun x : X ↦ fun z ↦ ((ev (ext x)).toMul (ξ z) : ℂ)) = BM)
    (hs : MeasurableSet BM) (hτ : τ = (i : ℝ) / Nat.card L)
    (a : Additive (Q →* ℂˣ) → ℂ)
    (ha : ∀ χ ∈ AddMonoidHom.range (N := Additive (Q →* ℂˣ)) (ev.comp ext), a χ = (τ : ℂ)⁻¹)
    (f : A → ℂ) (hi : ∀ χ : AddMonoidHom.range (N := Additive (Q →* ℂˣ)) (ev.comp ext),
      Integrable (fun z ↦ f z * (χ.val.toMul (ξ z) : ℂ)) μ) :
    (∑ χ : AddMonoidHom.range (N := Additive (Q →* ℂˣ)) (ev.comp ext),
      a χ.val * ∫ z, f z * (χ.val.toMul (ξ z) : ℂ) ∂μ) =
      (Nat.card X : ℂ) / i * ∫ z in BM, f z ∂μ := by
  let e := fun χ : AddMonoidHom.range (N := Additive (Q →* ℂˣ)) (ev.comp ext) ↦
    fun q ↦ (χ.val.toMul q : ℂ)
  have hset : ξ ⁻¹' brauerSet e = BM := (unitary_selected_locus ext ev ξ).trans hBM
  have hmeas : MeasurableSet (ξ ⁻¹' brauerSet e) := by
    rw [hset]
    exact hs
  have hsum := sum_integral_brauer (ev := e) (ξ := ξ) (fun _ ↦ rfl)
    (fun _ _ _ ↦ rfl) hmeas hi
  rw [hset, ← Nat.card_eq_fintype_card] at hsum
  calc
    _ = (τ : ℂ)⁻¹ * ∑ χ : AddMonoidHom.range (N := Additive (Q →* ℂˣ)) (ev.comp ext),
      ∫ z, f z * e χ (ξ z) ∂μ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun χ _ ↦ by rw [ha χ.val χ.property]
    _ = _ := by
      rw [hsum, ← mul_assoc, hτ, Complex.ofReal_div, Complex.ofReal_natCast,
        Complex.ofReal_natCast, inv_div, div_mul_eq_mul_div, ← Nat.cast_mul,
        (unitary_selected_order ext ev hinj hker hle).1]

/-- With the unselected translated integrals tending to zero, the full
Fourier sum differs from the weighted Brauer integral by a term tending
to zero along the same filter. -/
theorem unitary_selected_limit {T : Type*} {l : Filter T}
    [Fintype (Additive (Q →* ℂˣ))]
    (hinj : Function.Injective ext) (hker : ev.ker = L) (hle : L ≤ ext.range)
    (hBM : brauerSet (fun x : X ↦ fun z ↦ ((ev (ext x)).toMul (ξ z) : ℂ)) = BM)
    (hs : MeasurableSet BM) (hτ : τ = (i : ℝ) / Nat.card L)
    (a : Additive (Q →* ℂˣ) → ℂ)
    (ha : ∀ χ ∈ AddMonoidHom.range (N := Additive (Q →* ℂˣ)) (ev.comp ext), a χ = (τ : ℂ)⁻¹)
    (f : T → A → ℂ)
    (hi : ∀ t (χ : AddMonoidHom.range (N := Additive (Q →* ℂˣ)) (ev.comp ext)),
      Integrable (fun z ↦ f t z * (χ.val.toMul (ξ z) : ℂ)) μ)
    (hz : ∀ χ ∉ AddMonoidHom.range (N := Additive (Q →* ℂˣ)) (ev.comp ext),
      Tendsto (fun t ↦ ∫ z, f t z * (χ.toMul (ξ z) : ℂ) ∂μ) l (𝓝 0)) :
    Tendsto (fun t ↦
      (∑ χ, a χ * ∫ z, f t z * (χ.toMul (ξ z) : ℂ) ∂μ) -
        (Nat.card X : ℂ) / i * ∫ z in BM, f t z ∂μ) l (𝓝 0) := by
  classical
  let p := fun χ ↦ χ ∈ AddMonoidHom.range (N := Additive (Q →* ℂˣ)) (ev.comp ext)
  let g := fun t (χ : Additive (Q →* ℂˣ)) ↦
    a χ * ∫ z, f t z * (χ.toMul (ξ z) : ℂ) ∂μ
  have hzero (χ : {χ // ¬p χ}) : Tendsto (fun t ↦ g t χ.val) l (𝓝 0) := by
    simpa only [mul_zero] using (hz χ.val χ.property).const_mul (a χ.val)
  have hsum := tendsto_finset_sum Finset.univ (fun χ _ ↦ hzero χ)
  rw [Finset.sum_const_zero] at hsum
  refine hsum.congr fun t ↦ ?_
  change (∑ χ : {χ // ¬p χ}, g t χ.val) =
    (∑ χ, g t χ) - (Nat.card X : ℂ) / i * ∫ z in BM, f t z ∂μ
  have hmain : (∑ χ : AddMonoidHom.range (N := Additive (Q →* ℂˣ)) (ev.comp ext),
      g t χ.val) =
      (Nat.card X : ℂ) / i * ∫ z in BM, f t z ∂μ :=
    unitary_selected_integral ext ev ξ hinj hker hle hBM hs hτ a ha (f t) (hi t)
  rw [← hmain]
  exact eq_sub_of_add_eq' (Fintype.sum_subtype_add_sum_subtype p (g t))

end Manin
