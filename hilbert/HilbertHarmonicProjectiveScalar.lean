import HilbertHarmonicPushedHaar
import HilbertMixedIdentityScalar
import HilbertMixedWeylFourier

/-! §23, lines 5336–5348. Local scalar integrals on the projective group. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel mixedUnitCountable
  projMeas projBorel localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "G" => LocalPGL K
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "μ₀" => localHaar w.maximalIdeal
local notation "ν₀" => Exists.choose (mixed_local_haar_exists w)
variable (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (A : MixedFamily w L) (B : SpectralTest L.D L.h)
def harmonicScalarWeyl : (LocalMat K)ˣ :=
  ⟨!![0,-1;1,0],!![0,1;-1,0],by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply],by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]⟩

def harmonicScalarCell (d : Bool) (y : Kˣ) : G :=
  localClass (mellinUnit y) * (if d then localClass (harmonicScalarWeyl w) else 1)

def harmonicScalarTest (g : G) : ℂ := B.f (originalEquiv w L g)
local notation "f₀" => harmonicScalarTest w L B
local notation "C" => harmonicScalarCell w
local notation "N" => fun b : K => localClass (axisUnit b)
local notation "δ₀" => fun d : Bool => cond d (some (0:K)) none
local notation "L₁" => replaceTest w L B

theorem harmonic_scalar_entry (d : Bool) (y : Kˣ) (b : K) :
    mixedOriginal w L₁ (mixedMatrix y.val⁻¹ (δ₀ d) b) =
      f₀ (C d y * N b) := by
  have h := mixedMatrix_invertible y.val⁻¹ (δ₀ d) b (inv_ne_zero y.ne_zero)
  let m : InvertibleAt w := ⟨_,h⟩
  have he : C d y * N b = pglAtHomeo w (projAt w m) := by
    change harmonicScalarCell w d y * localClass (axisUnit b) = localClass (detUnit m)
    cases d
    · simp only [harmonicScalarCell,Bool.false_eq_true,if_false,mul_one,← map_mul]
      apply congrArg localClass
      apply Units.ext
      change (!![y.val,0;0,1] : LocalMat K) * !![1,b;0,1] = mixedMatrix y.val⁻¹ none b
      rw [mixedMatrix_none]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,div_eq_mul_inv,mul_comm]
    · simp only [harmonicScalarCell,if_true,← map_mul]
      apply congrArg localClass
      apply Units.ext
      change (!![y.val,0;0,1] : LocalMat K) * !![0,-1;1,0] * !![1,b;0,1] =
        mixedMatrix y.val⁻¹ (some 0) b
      rw [mixedMatrix_regular]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,div_eq_mul_inv]
  rw [mixedOriginal,dif_pos h,he]
  change B.f (L.H.e (projAt w m)) =
    B.f (L.H.e ((pglAtHomeo w).symm (pglAtHomeo w (projAt w m))))
  rw [Homeomorph.symm_apply_apply]

theorem harmonic_scalar_unipotent (b : K) : f₀ (N b) = B.f (L.P.N b) := by
  have he : N b = pglAtHomeo w (unipAt w b) := by
    unfold unipAt
    change localClass (axisUnit b) = localClass (detUnit _)
    exact congrArg localClass (Units.ext rfl)
  rw [he]
  change B.f (L.H.e ((pglAtHomeo w).symm (pglAtHomeo w (unipAt w b)))) = _
  rw [Homeomorph.symm_apply_apply,L.H.unip]

theorem harmonic_scalar_transport (hν : L.P.ν = harmonicPushedHaar w) (d : Bool) :
    Integrable (fun y => mixedOriginal w L₁ (mixedMatrix y⁻¹ (δ₀ d) 0)) L.P.ν →
    Integrable (fun p : K × K => L.ψ p.2 *
      mixedOriginal w L₁ (mixedMatrix p.1⁻¹ (δ₀ d) p.2)) (L.P.ν.prod μ₀) →
    Integrable (fun y => f₀ (C d y)) ν₀ ∧
    Integrable (fun p : Kˣ × K => L.ψ p.2 * f₀ (C d p.1 * N p.2)) ((ν₀).prod μ₀) ∧
    (∫ y : Kˣ, f₀ (C d y⁻¹) ∂ν₀) = (∫ y, f₀ (C d y) ∂ν₀) ∧
    (∫ y, f₀ (C d y) ∂ν₀) =
      (∫ y, mixedOriginal w L₁ (mixedMatrix y⁻¹ (δ₀ d) 0) ∂L.P.ν) ∧
    (∫ y, ∫ b, L.ψ b * f₀ (C d y * N b) ∂μ₀ ∂ν₀) =
      ∫ y, ∫ b, L.ψ b * mixedOriginal w L₁ (mixedMatrix y⁻¹ (δ₀ d) b) ∂μ₀ ∂L.P.ν := by
  intro hi hj
  letI : (ν₀).IsHaarMeasure := (mixed_local_haar_exists w).choose_spec.1
  letI := mixed_finite_unit_sigma w ν₀
  letI : LocallyCompactSpace Kˣ := (IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).locallyCompactSpace
  have hp : MeasurePreserving (Units.val : Kˣ → K) ν₀ L.P.ν :=
    ⟨(mixed_unit_embedding K).measurable,hν.symm⟩
  have hh := hp.prod (MeasurePreserving.id μ₀)
  have hz : N 0 = 1 := by
    change localClass (axisUnit (0:K)) = 1
    rw [show axisUnit (0:K) = 1 by
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [axisUnit,Matrix.one_apply],map_one]
  refine ⟨?_,?_,integral_inv_eq_self (fun y => f₀ (C d y)) ν₀,?_,?_⟩
  · simpa only [Function.comp_def,harmonic_scalar_entry,hz,mul_one] using
      (hp.integrable_comp hi.aestronglyMeasurable).mpr hi
  · simpa only [Function.comp_def,Prod.map_fst,Prod.map_snd,id_eq,harmonic_scalar_entry] using
      (hh.integrable_comp hj.aestronglyMeasurable).mpr hj
  · rw [← hp.integral_comp (mixed_unit_embedding K)]
    simp only [harmonic_scalar_entry,hz,mul_one]
  rw [← hp.integral_comp (mixed_unit_embedding K)]
  simp only [harmonic_scalar_entry]

local notation "Z₀" => (((1-q⁻¹)⁻¹:ℝ):ℂ)

include A in
theorem harmonic_projective_scalar (hν : L.P.ν = harmonicPushedHaar w) :
    (∫ y, f₀ (C false y) ∂ν₀) = f₀ 1 ∧
    f₀ 1 = (∫ i, (B.A i : ℂ) ∂L.pl) ∧
    Integrable (fun i => (B.A i:ℂ) * (labelSign (A.label i).2:ℂ)) L.pl ∧
    (∫ y, f₀ (C true y) ∂ν₀) =
      (∫ i, (B.A i:ℂ) * (labelSign (A.label i).2:ℂ) ∂L.pl) ∧
    Integrable (fun b => L.ψ b * f₀ (N b)) μ₀ ∧
    (∫ b, L.ψ b * f₀ (N b) ∂μ₀) = Z₀ * f₀ 1 ∧
    ∀ d : Bool, Integrable (fun y => f₀ (C d y)) ν₀ ∧
      Integrable (fun p : Kˣ × K => L.ψ p.2 * f₀ (C d p.1 * N p.2)) ((ν₀).prod μ₀) ∧
      (∫ y : Kˣ, f₀ (C d y⁻¹) ∂ν₀) = (∫ y, f₀ (C d y) ∂ν₀) ∧
      (∫ y, ∫ b, L.ψ b * f₀ (C d y * N b) ∂μ₀ ∂ν₀) =
        Z₀ * ∫ y, f₀ (C d y) ∂ν₀ := by
  have hc := mixed_trace_exact w
  obtain ⟨hi,hid,ha⟩ := mixed_identity_scalar w L₁ hc
  obtain ⟨hs,hw,hwe⟩ := mixed_weyl_scalar w L₁ A.family A.unram hc
  obtain ⟨i₁,j₁,v₁,e₁,t₁⟩ := harmonic_scalar_transport w L B hν false hi
    (mixed_identity_direct_integrable w L₁ hc)
  obtain ⟨i₂,j₂,v₂,e₂,t₂⟩ := harmonic_scalar_transport w L B hν true hw
    (mixed_weyl_direct_joint w L₁ A.family A.unram hc)
  have one : f₀ 1 = B.f 1 := by rw [harmonicScalarTest,map_one]
  refine ⟨(e₁.trans hid).trans one.symm,one.trans ha,hs,e₂.trans hwe,?_,?_,?_⟩
  · simp only [harmonic_scalar_unipotent]
    exact mixed_identity_ww_integrable w L₁ hc
  · simp only [harmonic_scalar_unipotent,one]
    exact mixed_identity_ww w L₁ hc
  intro d
  cases d
  · refine ⟨i₁,j₁,v₁,?_⟩
    rw [t₁,e₁]
    exact (mixed_identity_wt_swap w L₁ hc).trans (congrArg (Z₀ * ·) hid.symm)
  refine ⟨i₂,j₂,v₂,?_⟩
  rw [t₂,e₂]
  exact mixed_weyl_wt w L₁ A.family A.unram hc

end QuadraticTwists.Hilbert.Hecke
