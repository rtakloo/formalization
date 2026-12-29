import HilbertHarmonicRelativeTests
import HilbertHarmonicTableExtension
import HilbertHarmonicUnramifiedLine
import HilbertKOneImage
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

local notation "e" => fun m => L.H.e (projAt w m)
local notation "I₀" => (⟨1,by simp⟩ : InvertibleAt w)

theorem harmonic_level_matrix_mul (r : ℕ) (a b : InvertibleAt w)
    (ha : levelRep w r a) (hb : levelRep w r b) :
    ∃ c, levelRep w r c ∧ e c = e a * e b := by
  have hq : 1 < q := by exact_mod_cast one_lt_absNorm w.maximalIdeal
  have hr : (q^r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hq.le)
  refine ⟨⟨a.val*b.val,by rw [Matrix.det_mul]; exact mul_ne_zero a.prop b.prop⟩,?_,L.H.mul _ _⟩
  obtain ⟨hd,h₁,h₂,h₃,h₄⟩ := ha
  obtain ⟨hd',h₅,h₆,h₇,h₈⟩ := hb
  simp only [levelRep, Matrix.det_mul,norm_mul,hd,hd',one_mul,Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨trivial,?_,?_,?_,?_⟩ <;> apply (IsUltrametricDist.norm_add_le_max _ _).trans <;>
    rw [norm_mul,norm_mul] <;> apply max_le
  · exact mul_le_one₀ h₁ (norm_nonneg _) h₅
  · exact mul_le_one₀ h₂ (norm_nonneg _) (h₇.trans hr)
  · exact mul_le_one₀ h₁ (norm_nonneg _) h₆
  · exact mul_le_one₀ h₂ (norm_nonneg _) h₈
  · exact (mul_le_of_le_one_right (norm_nonneg _) h₅).trans h₃
  · exact (mul_le_of_le_one_left (norm_nonneg _) h₄).trans h₇
  · exact mul_le_one₀ (h₃.trans hr) (norm_nonneg _) h₆
  · exact mul_le_one₀ h₄ (norm_nonneg _) h₈

theorem harmonic_level_id : e I₀ = 1 := by
  have h := L.H.mul I₀ I₀
  have he : (⟨(I₀).val * (I₀).val,by simp⟩ : InvertibleAt w) = I₀ := Subtype.ext (one_mul _)
  rw [he] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

def harmonicDualLevel (r : ℕ) : Subgroup L.D.G where
  carrier := {g | ∃ m, levelRep w r m ∧ e m = g}
  one_mem' := ⟨I₀,by simp [levelRep],harmonic_level_id w L⟩
  mul_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact harmonic_level_matrix_mul w L r a b ha hb
  inv_mem' := by
    rintro _ ⟨a,ha,rfl⟩
    have hd : a.val.adjugate.det = a.val.det := by simp [Matrix.det_adjugate]
    let b : InvertibleAt w := ⟨a.val.adjugate,hd.symm ▸ a.prop⟩
    refine ⟨b,?_,?_⟩
    · obtain ⟨h,h₁,h₂,h₃,h₄⟩ := ha
      refine ⟨hd ▸ h,?_⟩
      simpa [b,Matrix.adjugate_fin_two] using And.intro h₄ (And.intro h₂ (And.intro h₃ h₁))
    · apply eq_inv_of_mul_eq_one_right
      rw [← L.H.mul,← harmonic_level_id w L]
      apply congrArg L.H.e
      symm
      exact Quotient.sound (s:=scalarRel w)
        ⟨Units.mk0 a.val.det a.prop,(Matrix.mul_adjugate a.val).symm⟩


theorem harmonic_dual_level_image (r : ℕ) :
    (harmonicDualLevel w L r : Set L.D.G) = (originalEquiv w L) '' kOneImage w r := by
  rw [kOneImage_eq,Set.image_image]
  ext g
  change (∃ m, levelRep w r m ∧ e m = g) ↔ _
  simp only [Set.mem_image,Set.mem_setOf_eq, Function.comp_apply]
  have he (m : InvertibleAt w) : originalEquiv w L (pglAtHomeo w (projAt w m)) = e m := by
    change L.H.e ((pglAtHomeo w).symm (pglAtHomeo w _)) = _
    rw [Homeomorph.symm_apply_apply]
  simp only [he]

theorem harmonic_dual_level_topology (r : ℕ) :
    IsOpen (harmonicDualLevel w L r : Set L.D.G) ∧
    IsCompact (harmonicDualLevel w L r : Set L.D.G) := by
  have hq : 1 < q := by exact_mod_cast one_lt_absNorm w.maximalIdeal
  have hb (i j : Fin 2) (s : ℝ) (hs : s ≠ 0) :
      IsOpen {m : InvertibleAt w | ‖m.val i j‖ ≤ s} := by
    have hc : Continuous (fun m : InvertibleAt w => m.val i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
    simpa [Set.preimage,Metric.mem_closedBall] using
      (IsUltrametricDist.isOpen_closedBall (0 : K) hs).preimage hc
  have ho : IsOpen {m : InvertibleAt w | levelRep w r m} :=
    ((tt_unit_open w).preimage continuous_subtype_val.matrix_det).inter
      ((hb 0 0 1 one_ne_zero).inter ((hb 0 1 1 one_ne_zero).inter
        ((hb 1 0 _ (inv_ne_zero (pow_ne_zero _ (zero_lt_one.trans hq).ne'))).inter
          (hb 1 1 1 one_ne_zero))))
  have hop : IsOpen (harmonicDualLevel w L r : Set L.D.G) := by
    rw [harmonic_dual_level_image,kOneImage_eq,Set.image_comp]
    exact (originalEquiv w L).toHomeomorph.isOpenMap _
      ((pglAtHomeo w).isOpenMap _ (projective_open w _ ho))
  refine ⟨hop,IsCompact.of_isClosed_subset
    ((integralPGL_compact w).image (originalEquiv w L).continuous)
    ((harmonicDualLevel w L r).isClosed_of_isOpen hop) ?_⟩
  rw [harmonic_dual_level_image,← show kOneImage w 0 = (integralPGL K : Set _) from kOneImage_zero w,
    kOneImage_eq,kOneImage_eq]
  apply Set.image_mono
  apply Set.image_mono
  rintro a ⟨h,h₁,h₂,h₃,h₄⟩
  exact ⟨h,h₁,h₂,h₃.trans (by simpa using inv_le_one_of_one_le₀ (one_le_pow₀ hq.le (n:=r))),h₄⟩

theorem harmonic_dual_level_mass (r : ℕ) :
    0 < L.D.μ.real (harmonicDualLevel w L r) := by
  let H := harmonicDualLevel w L r
  obtain ⟨ho,hc⟩ := harmonic_dual_level_topology w L r
  let f := (H : Set L.D.G).indicator (fun _ => (1:ℂ))
  have hf : SmoothTest L.D f := by
    refine ⟨?_,HasCompactSupport.intro hc (fun _ h => Set.indicator_of_not_mem h _)⟩
    exact ((LocallyConstant.const L.D.G (1:ℂ)).indicator
      (show IsClopen (H : Set L.D.G) from ⟨H.isClosed_of_isOpen ho,ho⟩)).2
  by_cases hn : L.D.μ (H : Set L.D.G) = 0
  · exfalso
    have hz (σ : L.D.Ω) (h : testIntegrable L.D.μ (L.D.ρ σ) f) :
        testAction L.D.μ (L.D.ρ σ) f h = 0 := by
      ext v
      change (∫ g, f g • L.D.ρ σ g v ∂L.D.μ) = 0
      apply integral_eq_zero_of_ae
      have he : ∀ᵐ g ∂L.D.μ, g ∉ H := by rw [ae_iff]; simpa only [not_not] using hn
      filter_upwards [he] with g hg
      rw [show f g = 0 from Set.indicator_of_not_mem hg _,zero_smul]
      rfl
    have ht := (L.hp f hf (by
      intro σ
      dsimp only
      rw [hz,LinearMap.range_zero]
      infer_instance)).2
    have e₀ (σ : L.D.Ω) : imageTrace (0 : L.D.X σ →ₗ[ℂ] L.D.X σ) = 0 := by
      unfold imageTrace
      exact map_zero _
    simp only [hz,e₀,integral_zero] at ht
    exact one_ne_zero ((Set.indicator_of_mem H.one_mem (fun _ => (1:ℂ))).symm.trans ht)
  letI := isOpenPosMeasure_of_mulLeftInvariant_of_compact _ hc hn
  exact level_volume L.D H hc ho

local notation "M" => ambientKirillov w L.D L.ψ L.P L.h L.H
local notation "S" => ambientRealization w L.D L.ψ L.P L.h L.H

/-- Relative newvector data before restriction to the span of translates.
The level groups, their Haar masses and all higher unit samples are derived. -/
structure HarmonicDualData (label : L.D.Ω → LocalLabel) where
  table : ∀ a, LevelTable w M S a (label a).1
  fr : ∀ a, FrickeData w M S (table a) (labelSign (label a).2:ℂ)
  t : K
  ht : t ≠ 0
  common : ∀ a, (fr a).a = t
  base : ∀ a y, 1 ≤ ‖y‖ →
    L.P.W a (oldVector (table a).table 0) y = if ‖y‖ = 1 then 1 else 0
  finite : ∀ r a, FiniteDimensional ℂ (invariantSpace L.D (harmonicDualLevel w L r) a)
  dim : ∀ r a, Module.finrank ℂ (invariantSpace L.D (harmonicDualLevel w L r) a) = r+1-(label a).1
  unram : ∀ a, (label a).1 = 0 → ∃ α β : ℂ, ‖α‖ = 1 ∧ α*β = 1 ∧
    (table a).table.b = (α+β) * (Real.sqrt q:ℂ)⁻¹
  special : ∀ a, (label a).1 = 1 →
    (table a).table.b = (q:ℂ)⁻¹ ∨ (table a).table.b = -(q:ℂ)⁻¹

variable (label : L.D.Ω → LocalLabel) (D : HarmonicDualData w L label)
    (irr : ∀ σ, harmonicHilbertIrred L.D σ)

include D irr in
theorem harmonic_assemble_dual :
    ∃ A : MixedFamily w L, A.label = label ∧
      (∀ a, |A.x a| ≤ satakeRadius q) ∧ (∀ a, (label a).1 ≠ 0 → A.x a = 0) := by
  have hq : 1 < q := by exact_mod_cast one_lt_absNorm w.maximalIdeal
  have param (a : L.D.Ω) : ∃ x : ℝ, |x| ≤ satakeRadius q ∧
      ((label a).1 ≠ 0 → x = 0) ∧
      ((label a).1 = 0 → (D.table a).table.b = (1+((D.table a).table.q:ℂ)⁻¹) * (x:ℂ)) := by
    by_cases h : (label a).1 = 0
    · obtain ⟨α,β,hα,hβ,hb⟩ := D.unram a h
      obtain ⟨x,hx,he⟩ := real_satake_parameter hq α β hα hβ
      exact ⟨x,hx,fun n => (n h).elim,fun _ => by rw [(D.table a).residue,hb,he]⟩
    exact ⟨0,by rw [abs_zero]; exact (satake_radius hq).1,fun _ => rfl,fun n => (h n).elim⟩
  choose x bound unused sat using param
  have sp (a) (h : (label a).1 = 1) :
      (D.table a).table.b^2 = (((D.table a).table.q:ℂ)⁻¹)^2 := by
    rw [(D.table a).residue]
    rcases D.special a h with he|he <;> simp [he]
  have units (a) (j : ℕ) : ∀ᵐ y ∂L.P.ν, ‖y‖ = 1 →
      L.P.W a (oldVector (D.table a).table j) y = if j = 0 then 1 else 0 := by
    refine harmonic_table_translate_units w L (D.table a) (D.fr a) (D.base a) ?_ j
    intro k
    let J := D.fr a
    let u := Units.mk0 (J.a^k) (pow_ne_zero _ J.ne)
    have he : torusAt w M S (J.a^k) (pow_ne_zero _ J.ne) =
        originalEquiv w L (localClass (mellinUnit u)) := by
      let m := shiftRep w J.a J.ne k
      change L.H.e (projAt w m) = L.H.e ((pglAtHomeo w).symm (pglAtHomeo w (projAt w m)))
      rw [Homeomorph.symm_apply_apply]
    rw [he]
    exact harmonic_full_dilation w L a irr u _
  let A := harmonicFamilyOfUnits w L label x D.table units D.fr D.t D.ht D.common
    (harmonicDualLevel w L) (fun _ _ => Iff.rfl)
    (fun r => (harmonic_dual_level_topology w L r).1)
    (fun r => (harmonic_dual_level_topology w L r).2)
    (harmonic_dual_level_mass w L) D.finite D.dim sat sp
  exact ⟨⟨label,x,A,D.unram⟩,rfl,bound,unused⟩

/- §23, lines 5199–5206. The group and Kirillov model are carried by
TracePlace. The remaining Schmidt data are in HarmonicDualData. For
unramified χ the conductor comparison is internal. Otherwise we use
Booker–Lee–Strömbergsson, Lemma 1.4 (1.1), on related pairs. -/
include D irr in
theorem harmonic_dual_tests
    (χ : Kˣ →* ℂ) (sq : ∀ x, χ x ^ 2 = 1)
    (sep : ∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
      (∀ g v, L.D.ρ π g (U v) = U (L.D.ρ σ g v)) → σ = π)
    (hc : Continuous χ)
    (exh : harmonicExhaustiveTemperedDual w L)
    (fell : ∀ σ, harmonicFell L.D σ)
    (r : ℕ)
    (bound : (∀ u : Kˣ, ‖u.val‖ = 1 → χ u = 1) ∨
      (0 < r ∧ ∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
        (∀ g z, L.D.ρ π (originalEquiv w L g) (U z) =
          harmonicLocalDet χ sq g • U (L.D.ρ σ (originalEquiv w L g) z)) →
        (label π).1 ≤ max (label σ).1 (2*r))) :
    ∃ (t : L.D.Ω → L.D.Ω) (V : ∀ σ, L.D.X σ ≃ₗᵢ[ℂ] L.D.X (t σ)),
      Function.Involutive t ∧
      (∀ σ g z, L.D.ρ (t σ) (originalEquiv w L g) (V σ z) =
        harmonicLocalDet χ sq g • V σ (L.D.ρ σ (originalEquiv w L g) z)) ∧
      (∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
        (∀ g z, L.D.ρ π (originalEquiv w L g) (U z) =
          harmonicLocalDet χ sq g • U (L.D.ρ σ (originalEquiv w L g) z)) → t σ = π) ∧
      (∀ R : ℕ, 2 ≤ R → ∃ B : SpectralTest L.D L.h,
        ∀ σ, B.A σ = if (label σ).1 ≤ R then 1 else 0) ∧
      (∀ R : ℕ, L.pl {σ | (label σ).1 ≤ R} < ⊤) ∧
      ∀ c : ℕ, ∀ J : JointLabel → Prop, (∀ p, J p → p.1.1 = c ∨ p.2.1 = c) →
        (∀ δ : ℝ, 0 < δ → localTestConclusion L.D label L.h t r c J δ) ∧
        ((∃ σ, J (twistPair label t σ)) ↔
          0 < L.pl.real {σ | J (twistPair label t σ)}) := by
  obtain ⟨A,hA,_⟩ := harmonic_assemble_dual w L label D irr
  subst label
  apply harmonic_relative_tests w L A χ sq sep hc exh fell irr r
  intro σ π U hU
  rcases bound with unit|⟨_,bls⟩
  · rw [(harmonic_unramified_projective w L A σ π U χ sq unit hU).1]
    exact le_max_left _ _
  exact bls σ π U hU

end QuadraticTwists.Hilbert.Hecke
