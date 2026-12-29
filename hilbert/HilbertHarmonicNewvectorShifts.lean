import HilbertHarmonicFullDilation
import HilbertLocalFamily

/-! §23, lines 5224–5235. Transport Schmidt's shell values from one
newvector to its oldvectors, with the same inverse uniformizer at every index. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)

theorem harmonic_inverse_uniformizer : ∃ t : Kˣ, ‖t.val‖ = q := by
  obtain ⟨p,hp⟩ := completion_generator w.maximalIdeal
  have hn : ‖(p:K)‖ = q⁻¹ := prime_norm _ _ hp
  have hq : 0 < q := by exact_mod_cast zero_lt_one.trans (one_lt_absNorm w.maximalIdeal)
  have ne : (p:K) ≠ 0 := norm_pos_iff.mp (hn.symm ▸ inv_pos.mpr hq)
  exact ⟨(Units.mk0 (p:K) ne)⁻¹, by rw [Units.val_inv_eq_inv_val,norm_inv,Units.val_mk0,hn,inv_inv]⟩

def harmonicInverseUniformizer : Kˣ := (harmonic_inverse_uniformizer w).choose

variable (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
local notation "M" => ambientKirillov w L.D L.ψ L.P L.h L.H
local notation "R" => ambientRealization w L.D L.ψ L.P L.h L.H
local notation "t" => harmonicInverseUniformizer w

theorem harmonic_torus_representative (u : Kˣ) (j : ℕ) :
    torusAt w M R (u.val^j) (pow_ne_zero _ u.ne_zero) =
      originalEquiv w L (localClass (mellinUnit (u^j))) := by
  let m := shiftRep w u.val u.ne_zero j
  have h : localClass (mellinUnit (u^j)) = pglAtHomeo w (projAt w m) := by
    change localClass (mellinUnit (u^j)) = localClass (detUnit m)
    apply congrArg localClass
    apply Units.ext
    change (!![(u^j).val,0;0,1] : LocalMat K) = diagAt w (u.val^j)
    rw [Units.val_pow_eq_pow_val]
    rfl
  rw [h]
  change L.H.e (projAt w m) = L.H.e ((pglAtHomeo w).symm (pglAtHomeo w (projAt w m)))
  rw [Homeomorph.symm_apply_apply]

variable (σ : L.D.Ω) (v : L.D.X σ)
def harmonicNewShift (j : ℕ) : L.D.X σ :=
  L.D.ρ σ (originalEquiv w L (localClass (mellinUnit ((t)^j)))) v

theorem harmonic_new_shift_zero : harmonicNewShift w L σ v 0 = v := by
  unfold harmonicNewShift
  rw [pow_zero,mixed_mellin_one,map_one,map_one]
  apply (L.D.ρ σ 1).injective
  rw [← L.D.rep,one_mul]

theorem harmonic_new_shift_profile (irr : ∀ i, harmonicHilbertIrred L.D i)
    (a : ℤ → ℂ)
    (base : ∀ n : ℤ, ∀ᵐ y ∂L.P.ν, ‖y‖ = q ^ (-n) → L.P.W σ v y = a n)
    (j : ℕ) (n : ℤ) :
    ∀ᵐ y ∂L.P.ν, ‖y‖ = q ^ (-n) →
      L.P.W σ (harmonicNewShift w L σ v j) y = a (n-j) := by
  have ht : ‖(t).val‖ = q := (harmonic_inverse_uniformizer w).choose_spec
  have hq : 0 < q := by exact_mod_cast zero_lt_one.trans (one_lt_absNorm w.maximalIdeal)
  filter_upwards [harmonic_full_dilation w L σ irr ((t)^j) v,
    (L.H.inv _ ((t)^j).ne_zero).quasiMeasurePreserving.ae (base (n-j))] with y hy hz hu
  refine hy.trans (hz ?_)
  rw [norm_mul,hu,Units.val_pow_eq_pow_val,norm_pow,ht,← zpow_natCast,← zpow_add₀ hq.ne']
  congr 1
  omega

theorem harmonic_new_shift_units (irr : ∀ i, harmonicHilbertIrred L.D i)
    (a : ℤ → ℂ)
    (base : ∀ n : ℤ, ∀ᵐ y ∂L.P.ν, ‖y‖ = q ^ (-n) → L.P.W σ v y = a n)
    (zero : a 0 = 1) (neg : ∀ n < 0, a n = 0) (j : ℕ) :
    ∀ᵐ y ∂L.P.ν, ‖y‖ = 1 →
      L.P.W σ (harmonicNewShift w L σ v j) y = if j = 0 then 1 else 0 := by
  filter_upwards [harmonic_new_shift_profile w L σ v irr a base j 0] with y hy hu
  rw [hy (by simpa using hu)]
  by_cases hj : j = 0
  · simp [hj,zero]
  rw [if_neg hj,neg _ (by omega)]

theorem harmonic_new_level_fricke {c : ℕ} (T : NewvectorTable (L.D.X σ) (L.h σ) c)
    (res : T.q = q) (old : ∀ j, oldVector T j = harmonicNewShift w L σ v j)
    (fix : ∀ m, levelRep w c m → L.D.ρ σ (realizedRep w M R m) v = v)
    (ε : ℂ) (sign : ε^2 = 1)
    (eig : L.D.ρ σ (frickeAt w M R (t).val (t).ne_zero c) v = ε • v) :
    ∃ (B : LevelTable w M R σ c) (J : FrickeData w M R B ε),
      B.table = T ∧ J.a = (t).val := by
  have ht : ‖(t).val‖ = q := (harmonic_inverse_uniformizer w).choose_spec
  have h0 := (old 0).trans (harmonic_new_shift_zero w L σ v)
  have shift (j : ℕ) : oldVector T j =
      L.D.ρ σ (torusAt w M R ((t).val^j) (pow_ne_zero _ (t).ne_zero)) (oldVector T 0) := by
    rw [h0,harmonic_torus_representative,old]
    rfl
  let B : LevelTable w M R σ c := {
    table := T
    residue := res
    translate := fun j => ⟨(t).val^j,pow_ne_zero _ (t).ne_zero,by rw [norm_pow,ht],shift j⟩
    fixed := by
      intro m hm
      rw [h0]
      exact fix m hm }
  have eigen : L.D.ρ σ (frickeAt w M R (t).val (t).ne_zero c) (oldVector T 0) =
      ε • oldVector T 0 := by rw [h0,eig]
  exact ⟨B,⟨(t).val,(t).ne_zero,ht,sign,shift,eigen⟩,rfl,rfl⟩

end QuadraticTwists.Hilbert.Hecke
