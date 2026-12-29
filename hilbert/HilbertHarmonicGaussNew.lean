import HilbertHarmonicGaussTensor
import HilbertHarmonicRamifiedAction

/-! §22, line 5097. Negative local Gauss translates in the twisted new line. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Matrix
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
variable {p : ℕ} [Fact p.Prime] {D : ℤ} [NeZero (rationalModulus D p)]
local notation "w" => harmonicRatPlace p
local notation "K" => ℚ_[p]
local notation "O" => ℤ_[p]
local notation "q" => rationalModulus D p
local notation "R" => ZMod q
local notation "r" => rationalReduction D p
local notation "N" => harmonicShear D p
local notation "E" => Classical.choose (harmonic_completion (p:=p))

variable (hD : rationalFundamental D) (hp : p ∈ D.natAbs.primeFactors)
local notation "χ" => Classical.choose (rational_restriction_primitive hD hp)
local notation "η" => harmonicPadicChar hD hp

section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Matrix (Fin 2) (Fin 2) ℚ_[p] →* Module.End ℂ V) (z : V)

theorem harmonic_gauss_lifts (hf : harmonicIwahoriFixed (p:=p) ρ z)
    (x y : O) (h : r x = r y) : ρ (N x) z = ρ (N y) z := by
  obtain ⟨t,ht⟩ := harmonic_reduction_dvd (D:=D) (x-y) (by rw [map_sub,h,sub_self])
  have hu := hf 1 t 0 1 (by simp) (dvd_zero _)
  have ht' := congrArg (fun a : O => (a:K)) ht
  simp only [PadicInt.coe_sub,PadicInt.coe_mul,PadicInt.coe_natCast] at ht'
  have hn : (q:K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have e : N x = N y * !![((1:O):K),(t:K);((0:O):K),((1:O):K)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [harmonicShear,Matrix.mul_apply,Fin.sum_univ_two]
    field_simp
    linear_combination ht'
  rw [e,map_mul,Module.End.mul_apply,hu]

theorem harmonic_gauss_negative (hf : harmonicIwahoriFixed (p:=p) ρ z) :
    (∑ y : R, χ y • ρ (N (-(y.val:O))) z) =
      χ (-1) • harmonicGaussVector ρ z hD hp := by
  unfold harmonicGaussVector
  rw [Finset.smul_sum]
  symm
  refine Fintype.sum_of_injective (fun u : Rˣ => -u.val)
    (fun _ _ h => Units.ext (neg_injective h)) _ _ ?_ ?_
  · intro i hi
    have hn : ¬ IsUnit i := by
      rintro ⟨u,rfl⟩
      exact hi ⟨-u,by simp⟩
    rw [MulChar.map_nonunit _ hn,zero_smul]
  intro u
  have h : r (-( (-u.val).val : O)) = r (harmonicLift D p u) := by
    rw [map_neg,map_natCast,ZMod.natCast_zmod_val,neg_neg,harmonic_reduce_lift]
  rw [harmonic_gauss_lifts ρ z hf _ _ h,smul_smul,← map_mul,neg_one_mul]
end

variable {τ : ∀ v : FinitePlace ℚ, fieldAt v → ℂ} {d : FinitePlace ℚ → ℕ}
    (M : ∀ v, TracePlace v (τ v) (d v)) (J : ∀ v, MixedFamily v (M v))
    (σ : ∀ v, (M v).D.Ω)
local notation "T" => harmonicRamifiedAction (M w) (σ w) hD hp
set_option quotPrecheck false
local notation "Y" => (M w).D.X (σ w)

theorem harmonic_gauss_new_scalar (irr : harmonicHilbertIrred (M w).D (σ w))
    (z : Y) (hf : harmonicIwahoriFixed (p:=p) T z)
    (ℓ : Y →ₗ[ℂ] ℂ)
    (hℓ : ∀ x : O, ℓ (T (N x) z) = ZMod.stdAddChar (r x)) :
    ∃ b : ℂ, b ≠ 0 ∧ harmonicGaussVector T z hD hp = b • harmonicAxisNew M J σ w := by
  have hc := (harmonic_ramified_sign_of_model M J σ hD hp irr z hf ℓ hℓ).1
  let u := harmonicGaussVector T z hD hp
  obtain ⟨b,hb⟩ := (harmonic_new_line w (M w) (J w) (σ w) _ hc).2.2 u (by
    rw [kOne_fixed_iff w (M w) (J w).family _ (σ w) u,kOneImage_eq]
    rintro _ ⟨m,hm,rfl⟩
    obtain ⟨a,b,x,t,hu,he⟩ := (harmonic_level_completion (p:=p) (2 * rationalExponent D p)
      ((E).mapMatrix m.val)).mp ⟨m,hm,rfl⟩
    change (M w).D.ρ (σ w) ((M w).H.e (projAt w m)) u = u
    rw [harmonic_ramified_action_recover _ _ hD hp,he]
    have h := harmonic_gauss_fixed T z hD hp hf a b x t
    simp only [harmonicPrimeLevel,harmonicDeep,rational_modulus_pow,Nat.cast_pow,← pow_mul,
      mul_comm (rationalExponent D p)] at h ⊢
    exact h hu)
  refine ⟨b,?_,hb.symm⟩
  intro h
  rw [h,zero_smul] at hb
  exact harmonic_gauss_vector_ne T z hD hp ℓ hℓ hb.symm

theorem harmonic_gauss_shear_action (a : (M w).D.Ω)
    (U : (M w).D.X a ≃ₗᵢ[ℂ] Y)
    (tw : ∀ m : InvertibleAt w, ∀ v, (M w).D.ρ (σ w) ((M w).H.e (projAt w m)) (U v) =
      η ((E).mapMatrix m.val).det • U ((M w).D.ρ a ((M w).H.e (projAt w m)) v))
    (v : (M w).D.X a) (y : R) :
    U ((M w).D.ρ a (originalEquiv w (M w)
      (harmonicGaussShear (D:=D) ⟨p,hp⟩ y)) v) = T (N (-(y.val:O))) (U v) := by
  let b := -(y.val : fieldAt w) / q
  let m : InvertibleAt w := ⟨(axisUnit b).val,by simp [axisUnit,Matrix.det_fin_two]⟩
  have he : harmonicGaussShear (D:=D) ⟨p,hp⟩ y = pglAtHomeo w (projAt w m) := by
    change localClass (axisUnit b) = localClass (detUnit m)
    exact congrArg localClass (Units.ext rfl)
  have hg : originalEquiv w (M w) (pglAtHomeo w (projAt w m)) = (M w).H.e (projAt w m) := by
    change (M w).H.e ((pglAtHomeo w).symm (pglAtHomeo w (projAt w m))) = _
    rw [Homeomorph.symm_apply_apply]
  have hx : (E).mapMatrix m.val = N (-(y.val:O)) := by
    change (E).mapMatrix (axisUnit (-(y.val:fieldAt w) / q)).val = _
    generalize y.val = n
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [RingHom.mapMatrix_apply,axisUnit,harmonicShear]
  have ht := tw m v
  rw [harmonic_ramified_action_recover _ _ hD hp] at ht
  have hd : η ((E).mapMatrix m.val).det = 1 := by
    rw [hx]
    simp [harmonicShear,Matrix.det_fin_two]
  rw [hd,one_smul,one_smul,hx] at ht
  rw [he,hg,ht]

theorem harmonic_gauss_shear_new (a : (M w).D.Ω)
    (U : (M w).D.X a ≃ₗᵢ[ℂ] Y)
    (tw : ∀ m : InvertibleAt w, ∀ v, (M w).D.ρ (σ w) ((M w).H.e (projAt w m)) (U v) =
      η ((E).mapMatrix m.val).det • U ((M w).D.ρ a ((M w).H.e (projAt w m)) v))
    (v : (M w).D.X a) (irr : harmonicHilbertIrred (M w).D (σ w))
    (hf : harmonicIwahoriFixed (p:=p) T (U v))
    (ℓ : Y →ₗ[ℂ] ℂ)
    (hℓ : ∀ x : O, ℓ (T (N x) (U v)) = ZMod.stdAddChar (r x)) :
    ∃ b : ℂ, χ (-1) * b ≠ 0 ∧ harmonicGaussVector T (U v) hD hp =
        b • harmonicAxisNew M J σ w ∧
      U (∑ y : R, χ y • (M w).D.ρ a (originalEquiv w (M w)
        (harmonicGaussShear (D:=D) ⟨p,hp⟩ y)) v) =
          (χ (-1) * b) • harmonicAxisNew M J σ w := by
  obtain ⟨b,hb,he⟩ := harmonic_gauss_new_scalar hD hp M J σ irr (U v) hf ℓ hℓ
  refine ⟨b,mul_ne_zero ((isUnit_one.neg.map χ).ne_zero) hb,he,?_⟩
  simp only [map_sum,map_smul,harmonic_gauss_shear_action hD hp M σ a U tw v]
  rw [harmonic_gauss_negative hD hp T (U v) hf,he,smul_smul]

end QuadraticTwists.Hilbert.Hecke
