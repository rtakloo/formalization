import Manin.UnitaryActualTorusFinite
import Manin.UnitaryActualTorusMeasure
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-! §8, v1 lines 2680–2718. The quotient measure uses the norm-one Haar factor
and ordinary Lebesgue measure in the invariant character basis. The selected
characters extend by one on the real section. The geometric comparison of
Brauer evaluations on the compactification is a separate input. -/

namespace Manin

open Additive Multiplicative MeasureTheory NumberField Set
open scoped Classical

variable {Q J : Type*} [CommGroup Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [MeasurableSpace Q] (L : Q →ₜ* Multiplicative (J → ℝ))
    (s : Multiplicative (J → ℝ) →ₜ* Q) (hs : ∀ u, L (s u) = u)

/-- A character test with a cutoff in the invariant logarithmic coordinates. -/
noncomputable def unitaryTorusFourierTest (θ : Additive (L.toMonoidHom.ker →ₜ* Circle))
    (ψ : (J → ℝ) → ℂ) (x : Q) : ℂ :=
  (↑((unitaryTorusExtend L s hs θ).toMul x) : ℂ) * ψ (L x).toAdd

/-- The unnormalized coefficient against the conjugate character on the class group. -/
noncomputable def unitaryTorusFourierCoeff (μ : Measure Q) (Φ : Q → ℂ)
    (χ : Additive (L.toMonoidHom.ker →ₜ* Circle)) : ℂ :=
  ∫ x, Φ x * (↑((unitaryTorusExtend L s hs χ).toMul x) : ℂ)⁻¹ ∂μ

variable {X : Type*} [CommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    [MeasurableMul X] {dc : Measure X} [dc.IsMulLeftInvariant]

/-- Haar translation annihilates every nontrivial ratio of characters. -/
theorem unitary_torus_fourier_orthogonality (θ χ : X →ₜ* Circle) :
    (∫ x, (θ x : ℂ) * (χ x : ℂ)⁻¹ ∂dc) =
      if χ = θ then (dc.real univ : ℂ) else 0 := by
  by_cases h : χ = θ
  · subst χ
    simp [Circle.coe_ne_zero]
  rw [if_neg h]
  obtain ⟨a, ha⟩ : ∃ a, χ a ≠ θ a := by
    by_contra! he
    exact h (ContinuousMonoidHom.ext he)
  let f := fun x ↦ (θ x : ℂ) * (χ x : ℂ)⁻¹
  have hmul : (θ a : ℂ) * (χ a : ℂ)⁻¹ * (∫ x, f x ∂dc) = ∫ x, f x ∂dc := by
    rw [← integral_const_mul, ← integral_mul_left_eq_self f a]
    apply integral_congr_ae
    filter_upwards with x
    simp only [f, map_mul, Circle.coe_mul, mul_inv]
    ac_rfl
  have hn : (θ a : ℂ) * (χ a : ℂ)⁻¹ ≠ 1 := by
    intro he
    rw [← div_eq_mul_inv, div_eq_one_iff_eq (Circle.coe_ne_zero _)] at he
    exact ha (Circle.coe_inj.mp he.symm)
  exact (mul_eq_zero.mp (show ((θ a : ℂ) * (χ a : ℂ)⁻¹ - 1) * (∫ x, f x ∂dc) = 0 by
    rw [sub_mul, hmul, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr hn)

section Chart

variable [Fintype J] [MeasurableMul₂ Q] [MeasurableInv Q]
    (hL : Measurable fun x ↦ (L x).toAdd) (hm : Measurable fun u ↦ s (ofAdd u))
    {dc : Measure L.toMonoidHom.ker} [IsFiniteMeasure dc] {μ : Measure Q}
    (hμ : (dc.prod volume).map (unitaryTorusMeasureChart L.toMonoidHom
      (fun u ↦ s (ofAdd u)) (fun u ↦ hs (ofAdd u)) hL hm).symm = μ)

include hμ in
/-- The section and the same product measure as in Lemma 7.1 yield the
unnormalized coefficient, including the full norm-one volume. -/
theorem unitary_torus_fourier_coeff [MeasurableMul L.toMonoidHom.ker]
    [dc.IsMulLeftInvariant] (θ χ : Additive (L.toMonoidHom.ker →ₜ* Circle))
    (ψ : (J → ℝ) → ℂ) :
    unitaryTorusFourierCoeff L s hs μ (unitaryTorusFourierTest L s hs θ ψ) χ =
      if χ = θ then (dc.real univ : ℂ) * ∫ x, ψ x else 0 := by
  let e := unitaryTorusMeasureChart L.toMonoidHom (fun u ↦ s (ofAdd u))
    (fun u ↦ hs (ofAdd u)) hL hm
  have he (p : L.toMonoidHom.ker × (J → ℝ)) :
      unitaryTorusNormalize L s hs (e.symm p) = p.1 :=
    congrArg Prod.fst (e.apply_symm_apply p)
  have hf (p : L.toMonoidHom.ker × (J → ℝ)) :
      (L (e.symm p)).toAdd = p.2 := congrArg Prod.snd (e.apply_symm_apply p)
  let f := fun x ↦ (θ.toMul x : ℂ) * (χ.toMul x : ℂ)⁻¹
  rw [unitaryTorusFourierCoeff, ← hμ, integral_map_equiv]
  calc
    _ = ∫ p, f p.1 * ψ p.2 ∂dc.prod volume := by
      apply integral_congr_ae
      filter_upwards with p
      change (θ.toMul (unitaryTorusNormalize L s hs (e.symm p)) : ℂ) *
        ψ (L (e.symm p)).toAdd * (χ.toMul (unitaryTorusNormalize L s hs (e.symm p)) : ℂ)⁻¹ = _
      rw [he, hf, mul_right_comm]
    _ = _ := by
      rw [integral_prod_mul, show (∫ x, f x ∂dc) = _ from
        unitary_torus_fourier_orthogonality θ.toMul χ.toMul]
      by_cases h : χ = θ
      · simp only [h, if_true]
      · rw [if_neg h, if_neg (show χ.toMul ≠ θ.toMul from fun he ↦ h (toMul.injective he)),
          zero_mul]

include hμ in
omit [IsTopologicalGroup Q] in
/-- Left invariance on the full quotient descends to the kernel factor.
The unit cube has volume one, including in rank zero. -/
theorem unitary_torus_fourier_haar [MeasurableMul L.toMonoidHom.ker]
    [μ.IsMulLeftInvariant] : dc.IsMulLeftInvariant := by
  let e := unitaryTorusMeasureChart L.toMonoidHom (fun u ↦ s (ofAdd u))
    (fun u ↦ hs (ofAdd u)) hL hm
  refine ⟨fun a ↦ ?_⟩
  have ht : (dc.map (a * ·)).prod (volume : Measure (J → ℝ)) = dc.prod volume := by
    apply MeasurableEquiv.map_measurableEquiv_injective e.symm
    rw [← Measure.map_id (μ := (volume : Measure (J → ℝ))),
      Measure.map_prod_map _ _ (measurable_const_mul a) measurable_id, Measure.map_id,
      Measure.map_map e.symm.measurable ((measurable_const_mul a).prodMap measurable_id)]
    have he : e.symm ∘ Prod.map (a * ·) id = (a.val * ·) ∘ e.symm := by
      funext p
      exact mul_assoc _ _ _
    rw [he, ← Measure.map_map (measurable_const_mul a.val) e.symm.measurable,
      show (dc.prod volume).map e.symm = μ from hμ, map_mul_left_eq_self]
  ext t _
  have h := congrArg (fun m : Measure (L.toMonoidHom.ker × (J → ℝ)) ↦
    m (t ×ˢ Icc 0 1)) ht
  simpa [Measure.prod_prod, Real.volume_Icc_pi] using h

end Chart

/-- The boundary Jacobian and the norm-one mass give the same scalar
after multiplication by the order of the localization kernel. -/
theorem unitary_torus_fourier_scale {Y : Type*} [MeasurableSpace Y] {dc : Measure Y}
    {ρ : ℝ} {iT sT : ℕ} (hs : 0 < sT) (hmass : dc.real univ = ρ * (iT : ℝ) / sT) :
    (iT : ℂ) * ρ = (sT : ℂ) * dc.real univ := by
  have h : (iT : ℝ) * ρ = (sT : ℝ) * dc.real univ := by
    rw [hmass, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hs.ne'), mul_comm]
  exact_mod_cast h

section Measure

variable {F : Type} [Field F] [NumberField F] {A G M : Type*} [CommGroup G] [CommGroup A]
    [TopologicalSpace A] [MeasurableSpace A] [MeasurableSpace G]
    [MeasurableSingletonClass G] [AddCommGroup M] [Fintype J]
    (ev : M → A →ₜ* NarrowIdele F) (b : Basis J ℤ M) (d : G →* A) (r : M → G →* Fˣ)
    (hd : ∀ m x, ev m (d x) = narrowDiagonal F (r m x))

/-- Use the counting quotient and the canonical norm disintegration of
Lemma 7.1. The index is the one in the boundary change of variables
and the finite group `S` is the first localization kernel. -/
theorem unitary_torus_fourier_measure
    [MeasurableMul₂ (A ⧸ d.range)] [MeasurableInv (A ⧸ d.range)]
    [MeasurableMul (unitaryTorusClassLog ev b d r hd).toMonoidHom.ker]
    (n : ℕ) (e : G × (A ⧸ d.range) ≃ᵐ A)
    {ω₀ ω ω' : Measure A} {μ ν : Measure (A ⧸ d.range)} {ρ : ℝ}
    [SigmaFinite μ] [SigmaFinite ν] [μ.IsMulLeftInvariant]
    (hρ : 0 < ρ) (hω : ω = ENNReal.ofReal (Real.sqrt |(discr F : ℝ)| ^ n)⁻¹ • ω₀)
    (hω' : ω' = ENNReal.ofReal (Real.sqrt |(discr F : ℝ)| ^ n * ρ)⁻¹ • ω₀)
    (hμ : UnitaryTorusCounting d e ω μ) (hν : UnitaryTorusCounting d e ω' ν)
    (hcomp : UnitaryTorusLOYY (UnitaryTorusNormOne ev b) d)
    (σ : Multiplicative (J → ℝ) →ₜ* (A ⧸ d.range))
    (hσ : ∀ u, unitaryTorusClassLog ev b d r hd (σ u) = u)
    (hL : Measurable fun x ↦ (unitaryTorusClassLog ev b d r hd x).toAdd)
    (hm : Measurable fun u ↦ σ (ofAdd u))
    {τ : Measure (unitaryTorusClassLog ev b d r hd).toMonoidHom.ker} [IsFiniteMeasure τ]
    (hcan : UnitaryTorusCanonical (unitaryTorusClassLog ev b d r hd).toMonoidHom
      (fun u ↦ σ (ofAdd u)) (fun u ↦ hσ (ofAdd u)) ν τ)
    {H S : Type*} [Finite H] [Nonempty H] [Finite S] [Nonempty S]
    {P : Type*} [AddCommGroup P] (Λ : AddSubgroup P) (hindex : (P ⧸ Λ) ≃ H)
    (hOno : UnitaryTorusOno (unitaryTorusClassLog ev b d r hd).toMonoidHom τ H S) :
    CompactSpace (unitaryTorusClassLog ev b d r hd).toMonoidHom.ker ∧
      ∃ dc : Measure (unitaryTorusClassLog ev b d r hd).toMonoidHom.ker,
        IsFiniteMeasure dc ∧ dc.IsMulLeftInvariant ∧ 0 < dc.real univ ∧
        (Λ.index : ℂ) * ρ = (Nat.card S : ℂ) * dc.real univ ∧
        (dc.prod volume).map (unitaryTorusMeasureChart
          (unitaryTorusClassLog ev b d r hd).toMonoidHom (fun u ↦ σ (ofAdd u))
          (fun u ↦ hσ (ofAdd u)) hL hm).symm = μ := by
  obtain ⟨hc, dc, hfin, hpos, hmass, hprod⟩ := unitary_torus_measure ev b d r hd n e hρ hω
    hω' hμ hν hcomp (fun u ↦ σ (ofAdd u)) (fun u ↦ hσ (ofAdd u)) hL hm hcan Λ hindex rfl hOno
  letI := hfin
  exact ⟨hc, dc, hfin, unitary_torus_fourier_haar _ σ hσ hL hm hprod, hpos,
    unitary_torus_fourier_scale Nat.card_pos hmass, hprod⟩

end Measure

omit [MeasurableSpace Q] in
/-- Geometric restriction and purity identify the Brauer group with the
boundary kernel. The evaluation comparison and the Brauer locus on the
compactification are supplied independently of the Fourier calculation. -/
theorem unitary_torus_fourier_brauer {C D B Z R : Type*} [AddCommGroup C] [AddCommGroup D]
    [AddCommGroup B] [CommGroup R] [TopologicalSpace R] (r : C →+ D) [Finite r.ker]
    (f : R →ₜ* Q) [Fintype (unitaryTorusSelected L s hs f)]
    (p : r.ker →+ unitaryTorusSelected L s hs f) (hp : Function.Surjective p)
    (e : B ≃+ r.ker) (ev : B → Z → ℂ) (eχ : unitaryTorusSelected L s hs f → Z → ℂ)
    (he : ∀ b z, ev b z = eχ (p (e b)) z)
    (h0 : ∀ z, ev 0 z = 1) (ha : ∀ b c z, ev (b + c) z = ev b z * ev c z)
    (BM : Set Z) (hBM : brauerSet ev = BM) (z : Z) :
    (Nat.card p.ker : ℂ) * (∑ χ, eχ χ z) = BM.indicator (fun _ ↦ (Nat.card B : ℂ)) z := by
  have hsurj : Function.Surjective (fun b ↦ p (e b)) := hp.comp e.surjective
  have hzero (x : Z) : eχ 0 x = 1 := by
    simpa only [he, map_zero] using h0 x
  have hadd (χ θ : unitaryTorusSelected L s hs f) (x : Z) :
      eχ (χ + θ) x = eχ χ x * eχ θ x := by
    obtain ⟨b, rfl⟩ := hsurj χ
    obtain ⟨c, rfl⟩ := hsurj θ
    simpa only [he, map_add] using ha b c x
  have hset : brauerSet eχ = BM := by
    rw [← hBM]
    ext x
    refine ⟨fun h b ↦ (he b x).trans (h _), ?_⟩
    intro h χ
    obtain ⟨b, rfl⟩ := hsurj χ
    exact (he b x).symm.trans (h b)
  rw [sum_brauer_eval hzero hadd, hset, Nat.card_congr e.toEquiv,
    ← (unitary_torus_selected_order p hp).1, Nat.cast_mul,
    Nat.card_eq_fintype_card (α := unitaryTorusSelected L s hs f)]
  by_cases hz : z ∈ BM
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
  · rw [Set.indicator_of_not_mem hz, Set.indicator_of_not_mem hz, mul_zero]

end Manin
