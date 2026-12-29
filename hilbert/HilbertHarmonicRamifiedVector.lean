import HilbertHarmonicRamifiedAction

/-! §22, lines 5100–5107. Transfer the spherical vector and the
Whittaker functional to the untwisted action. A unit diagonal corrects
the choice of additive character, including at two. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Matrix
open scoped Classical
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 400000
variable {p : ℕ} [Fact p.Prime] {D : ℤ}
local notation "w" => harmonicRatPlace p
local notation "K" => ℚ_[p]
local notation "O" => ℤ_[p]
local notation "A" => Matrix (Fin 2) (Fin 2) K
local notation "E" => Classical.choose (harmonic_completion (p:=p))
local notation "q" => rationalModulus D p
local notation "r" => rationalReduction D p
local notation "N" => harmonicShear D p

theorem harmonic_shear_phase [NeZero (rationalModulus D p)] (ψ : AddChar K ℂ)
    (ker : ∀ t : O, ψ (t:K) = 1) (u : O)
    (hu : ψ ((u:K) / (q:K)) = ZMod.stdAddChar (1:ZMod q)) (x : O) :
    ψ (((u*x:O):K) / (q:K)) = ZMod.stdAddChar (r x) := by
  let n := (r x).val
  have hn : (n:ZMod q) = r x := ZMod.natCast_zmod_val _
  obtain ⟨k,hk⟩ := harmonic_reduction_dvd (D:=D) (x-(n:O)) (by rw [map_sub,map_natCast,hn,sub_self])
  have hx : (x:K) - (n:K) = (q:K)*k := by
    simpa using congrArg (fun t : O => (t:K)) hk
  have he : ((u*x:O):K) / (q:K) = n • ((u:K) / (q:K)) + ((u*k:O):K) := by
    have hq : (q:K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    rw [PadicInt.coe_mul,PadicInt.coe_mul,nsmul_eq_mul]
    field_simp
    linear_combination (u:K)*hx
  rw [he,AddChar.map_add_eq_mul,ker,mul_one,AddChar.map_nsmul_eq_pow,hu,
    ← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_one,hn]

theorem harmonic_shear_unit [NeZero (rationalModulus D p)] (ψ : AddChar K ℂ)
    (prim : IsPrimitiveRoot (ψ (1 / (q:K))) q) :
    ∃ u : Oˣ, ψ ((u.val:K) / (q:K)) = ZMod.stdAddChar (1:ZMod q) := by
  have hs : IsPrimitiveRoot (ZMod.stdAddChar (1:ZMod q)) q := by
    constructor
    · rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_one,ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    · intro n hn
      rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_one] at hn
      exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp
        (ZMod.injective_stdAddChar (by simpa using hn))
  obtain ⟨i,_,hi,he⟩ := prim.isPrimitiveRoot_iff.mp hs
  have hp : p ∣ q := by
    rw [rational_modulus_pow]
    exact dvd_pow_self _ (by unfold rationalExponent; split_ifs <;> decide)
  have hu : IsUnit (i:O) := by
    by_contra h
    obtain ⟨k,hk⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp h)
    have hd : p ∣ i := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp (by
      simpa using congrArg PadicInt.toZMod hk)
    exact (Fact.out : p.Prime).not_dvd_one (hi.gcd_eq_one ▸ Nat.dvd_gcd hd hp)
  refine ⟨hu.unit,?_⟩
  rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,← mul_div_assoc,mul_one] at he
  simpa using he

variable {τ : fieldAt (harmonicRatPlace p) → ℂ} {d : ℕ} (L : TracePlace (harmonicRatPlace p) τ d)
  (J : MixedFamily (harmonicRatPlace p) L) (a σ : L.D.Ω)
  (hD : rationalFundamental D) (hp : p ∈ D.natAbs.primeFactors)
local notation "V" => L.D.X a
local notation "η" => harmonicPadicChar hD hp
local notation "R" => harmonicRamifiedAction L σ hD hp

def harmonicOriginalMatrix : A →* Module.End ℂ V :=
  (harmonicMatrixExtension L a).comp (harmonicRamifiedEquiv p).symm.mapMatrix.toMonoidHom

local notation "T" => harmonicOriginalMatrix L a

theorem harmonic_original_matrix_apply (m : InvertibleAt w) (x : V) :
    T ((E).mapMatrix m.val) x = L.D.ρ a (L.H.e (projAt w m)) x := by
  have he : (harmonicRamifiedEquiv p).symm.mapMatrix ((E).mapMatrix m.val) = m.val :=
    (harmonicRamifiedEquiv p).mapMatrix.symm_apply_apply m.val
  change harmonicMatrixExtension L a ((harmonicRamifiedEquiv p).symm.mapMatrix _) x = _
  rw [he,harmonic_extension_apply L a m.val m.property]

theorem harmonic_original_spherical (ha : (J.label a).1 = 0)
    (i j k l : O) (hu : IsUnit (i*l-j*k)) :
    T !![(i:K),(j:K);(k:K),(l:K)] (oldVector (J.family.table a).table 0) = (oldVector (J.family.table a).table 0) := by
  obtain ⟨m,hm,he⟩ := (harmonic_level_completion (p:=p) 0
    !![(i:K),(j:K);(k:K),(l:K)]).mpr
      ⟨i,j,k,l,by simpa using hu,by simp [harmonicPrimeLevel]⟩
  rw [← he,harmonic_original_matrix_apply]
  exact (J.family.table a).fixed m (by rw [ha]; exact hm)

variable (U : L.D.X a ≃ₗᵢ[ℂ] L.D.X σ)
    (inter : ∀ m : InvertibleAt (harmonicRatPlace p), ∀ y,
      L.D.ρ σ (L.H.e (projAt (harmonicRatPlace p) m)) (U y) =
      harmonicPadicChar hD hp (((harmonic_completion (p:=p)).choose).mapMatrix m.val).det •
        U (L.D.ρ a (L.H.e (projAt (harmonicRatPlace p) m)) y))

include inter in
theorem harmonic_original_intertwine (g : A) (hg : g.det ≠ 0) (x : V) :
    R g (U x) = U (T g x) := by
  obtain ⟨b,hb⟩ := (harmonicRamifiedEquiv p).mapMatrix.surjective g
  change (E).mapMatrix b = g at hb
  subst g
  have hn : b.det ≠ 0 := by
    intro h; rw [← RingHom.map_det,h,map_zero] at hg; exact hg rfl
  let m : InvertibleAt w := ⟨b,hn⟩
  rw [harmonic_ramified_action_apply L σ hD hp m,inter,smul_smul,← sq,
    harmonic_padic_sq hD hp _ hg,one_smul,harmonic_original_matrix_apply L a m]

include inter in
theorem harmonic_ramified_vector [NeZero (rationalModulus D p)]
    (ha : (J.label a).1 = 0) (ψ : AddChar K ℂ) (ker : ∀ t : O, ψ (t:K) = 1)
    (prim : IsPrimitiveRoot (ψ (1 / (q:K))) q)
    (S : Submodule ℂ V) (hz : (oldVector (J.family.table a).table 0) ∈ S)
    (stable : ∀ x : O, ∀ v ∈ S, T (N x) v ∈ S)
    (W : S →ₗ[ℂ] ℂ) (hn : W ⟨(oldVector (J.family.table a).table 0),hz⟩ ≠ 0)
    (wh : ∀ (x : O) (v : S), W ⟨T (N x) v,stable x _ v.property⟩ =
      ψ ((x:K) / (q:K)) * W v) :
    harmonicIwahoriFixed (p:=p) R (U (oldVector (J.family.table a).table 0)) ∧
    ∃ ℓ : L.D.X σ →ₗ[ℂ] ℂ, ∀ x : O, ℓ (R (N x) (U (oldVector (J.family.table a).table 0))) = ZMod.stdAddChar (r x) := by
  have tr := harmonic_original_intertwine L a σ hD hp U inter
  constructor
  · intro i j k l h _
    have hdet : (!![(i:K),(j:K);(k:K),(l:K)] : A).det ≠ 0 := by
      rw [det_fin_two]
      change (i:K)*l - (j:K)*k ≠ 0
      exact PadicInt.coe_ne_zero.mpr h.ne_zero
    rw [tr _ hdet,harmonic_original_spherical L J a ha _ _ _ _ h]
  obtain ⟨u,hu⟩ := harmonic_shear_unit (D:=D) ψ prim
  let B : A := !![(u.val:K),0;0,1]
  have fix : T B (oldVector (J.family.table a).table 0) = (oldVector (J.family.table a).table 0) := by
    simpa [B] using harmonic_original_spherical L J a ha u.val 0 0 1 (by simp)
  have conj (x : O) : B * N x = N (u.val*x) * B := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [B,harmonicShear,Matrix.mul_apply,Fin.sum_univ_two,mul_div_assoc]
  obtain ⟨f,hf⟩ := W.exists_extend
  have extW (v : S) : f v = W v := DFunLike.congr_fun hf v
  refine ⟨(W ⟨(oldVector (J.family.table a).table 0),hz⟩)⁻¹ • (f.comp (T B)).comp U.symm.toLinearEquiv.toLinearMap,?_⟩
  intro x
  change (W ⟨(oldVector (J.family.table a).table 0),hz⟩)⁻¹ * f (T B (U.symm (R (N x) (U (oldVector (J.family.table a).table 0))))) = _
  rw [tr (N x) (by simp [harmonicShear,det_fin_two]),U.symm_apply_apply,
    ← Module.End.mul_apply,← map_mul,conj,map_mul,Module.End.mul_apply,fix]
  let v : S := ⟨(oldVector (J.family.table a).table 0),hz⟩
  have he : f (T (N (u.val*x)) (oldVector (J.family.table a).table 0)) = ψ ((((u.val*x):O):K) / (q:K)) * W v :=
    (extW ⟨_,stable _ _ hz⟩).trans (wh _ v)
  rw [he,harmonic_shear_phase ψ ker _ hu,mul_comm _ (W v),← mul_assoc,
    inv_mul_cancel₀ hn,one_mul]

end QuadraticTwists.Hilbert.Hecke
