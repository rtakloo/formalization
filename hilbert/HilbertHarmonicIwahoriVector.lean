import HilbertHarmonicRamifiedVector
import HilbertHarmonicWhittakerFunctional

/-! §22, lines 5100–5107. The local model at exponents zero and one
from a Whittaker form on the actual smooth vectors. -/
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

theorem harmonic_primitive_of_kernel [NeZero (rationalModulus D p)]
    (ψ : AddChar K ℂ) (ker : ∀ x : K, ψ x = 1 ↔ ‖x‖ ≤ 1) :
    IsPrimitiveRoot (ψ (1 / (q:K))) q := by
  have hq : (q:K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  constructor
  · rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,← mul_div_assoc,mul_one,
      div_self hq,ker,norm_one]
  intro n hn
  rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,← mul_div_assoc,mul_one,ker] at hn
  let b : O := ⟨_,hn⟩
  have eq : (n:O) = b * (q:O) := by
    apply Subtype.ext
    exact (div_mul_cancel₀ (n:K) hq).symm
  apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp
  simpa using congrArg (rationalReduction D p) eq

variable {τ : fieldAt (harmonicRatPlace p) → ℂ} {d : ℕ} (L : TracePlace (harmonicRatPlace p) τ d)
  (J : MixedFamily (harmonicRatPlace p) L) (a σ : L.D.Ω)
  (hD : rationalFundamental D) (hp : p ∈ D.natAbs.primeFactors)
local notation "V" => L.D.X a
local notation "η" => harmonicPadicChar hD hp
local notation "R" => harmonicRamifiedAction L σ hD hp


local notation "T" => harmonicOriginalMatrix L a
local notation "S" => harmonicSmoothDomain L.D a

theorem harmonic_original_iwahori (ha : (J.label a).1 ≤ 1) :
    harmonicIwahoriFixed (p:=p) T (oldVector (J.family.table a).table 0) := by
  intro i j k l hu hk
  rcases Nat.eq_zero_or_pos (J.label a).1 with h|h
  · exact harmonic_original_spherical L J a h i j k l hu
  have he : (J.label a).1 = 1 := by omega
  obtain ⟨b,rfl⟩ := hk
  obtain ⟨m,hm,eq⟩ := (harmonic_level_completion (p:=p) 1
    !![(i:K),(j:K);(((p:O)*b:O):K),(l:K)]).mpr
      ⟨i,j,b,l,by simpa using hu,by simp [harmonicPrimeLevel]⟩
  rw [← eq,harmonic_original_matrix_apply]
  exact (J.family.table a).fixed m (by rw [he]; exact hm)

omit [Fact p.Prime] in
theorem harmonic_original_smooth :
    oldVector (J.family.table a).table 0 ∈ S := by
  have hf := (harmonic_new_line w L J a _ rfl).2.1
  have hl := harmonic_open_translate L.D a _ (J.family.opn (J.label a).1) hf 1
  rw [hf 1 (J.family.levels _).one_mem] at hl
  exact hl

theorem harmonic_original_unipotent (x : K) (v : V) :
    T !![1,x;0,1] v = L.D.ρ a (L.P.N ((harmonicRamifiedEquiv p).symm x)) v := by
  let y := (harmonicRamifiedEquiv p).symm x
  let m : InvertibleAt w := ⟨!![1,y;0,1],by simp [det_fin_two]⟩
  have ey : E y = x := (harmonicRamifiedEquiv p).apply_symm_apply x
  have he : (E).mapMatrix m.val = !![1,x;0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [m,RingHom.mapMatrix_apply,ey]
  have hg : L.H.e (projAt w m) = originalEquiv w L (pglAtHomeo w (projAt w m)) := by
    change _ = L.H.e ((pglAtHomeo w).symm (pglAtHomeo w (projAt w m)))
    rw [Homeomorph.symm_apply_apply]
  have hd : detUnit m = axisUnit y := Units.ext rfl
  rw [← he,harmonic_original_matrix_apply,hg,pglAt_lift,hd,originalEquiv_unipotent]

variable (U : L.D.X a ≃ₗᵢ[ℂ] L.D.X σ)
    (inter : ∀ m : InvertibleAt (harmonicRatPlace p), ∀ y,
      L.D.ρ σ (L.H.e (projAt (harmonicRatPlace p) m)) (U y) =
      harmonicPadicChar hD hp (((harmonic_completion (p:=p)).choose).mapMatrix m.val).det •
        U (L.D.ρ a (L.H.e (projAt (harmonicRatPlace p) m)) y))

include inter in
theorem harmonic_iwahori_model [NeZero (rationalModulus D p)]
    (irr : harmonicHilbertIrred L.D σ) (ha : (J.label a).1 ≤ 1)
    (ψ : AddChar K ℂ) (kernel : ∀ x : K, ψ x = 1 ↔ ‖x‖ ≤ 1)
    (W : S →ₗ[ℂ] ℂ)
    (hn : W ⟨oldVector (J.family.table a).table 0,harmonic_original_smooth L J a⟩ ≠ 0)
    (wh : ∀ x v, W (harmonicSmoothTranslate L.D a (L.P.N x) v) = ψ (E x) * W v) :
    harmonicHilbertIrred L.D σ ∧
    ∃ z : L.D.X σ, harmonicIwahoriFixed (p:=p) R z ∧
      ∃ ℓ : L.D.X σ →ₗ[ℂ] ℂ, ∀ x : O, ℓ (R (N x) z) = ZMod.stdAddChar (r x) := by
  let z := oldVector (J.family.table a).table 0
  have hz : z ∈ S := harmonic_original_smooth L J a
  have hf := harmonic_original_iwahori L J a ha
  refine ⟨irr,U z,?_⟩
  have tr := harmonic_original_intertwine L a σ hD hp U inter
  constructor
  · intro i j k l h hk
    have hdet : (!![(i:K),(j:K);(k:K),(l:K)] : A).det ≠ 0 := by
      rw [det_fin_two]
      change (i:K)*l - (j:K)*k ≠ 0
      exact PadicInt.coe_ne_zero.mpr h.ne_zero
    rw [tr _ hdet,hf _ _ _ _ h hk]
  have ker (t : O) : ψ (t:K) = 1 := (kernel _).mpr t.property
  have prim := harmonic_primitive_of_kernel (D:=D) ψ kernel
  obtain ⟨u,hu⟩ := harmonic_shear_unit (D:=D) ψ prim
  let B : A := !![(u.val:K),0;0,1]
  have fix : T B z = z := by
    simpa [B] using hf u.val 0 0 1 (by simp) (dvd_zero _)
  have conj (x : O) : B * N x = N (u.val*x) * B := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [B,harmonicShear,Matrix.mul_apply,Fin.sum_univ_two,mul_div_assoc]
  obtain ⟨f,hf⟩ := W.exists_extend
  have extW (v : S) : f v = W v := DFunLike.congr_fun hf v
  refine ⟨(W ⟨z,hz⟩)⁻¹ • (f.comp (T B)).comp U.symm.toLinearEquiv.toLinearMap,?_⟩
  intro x
  change (W ⟨z,hz⟩)⁻¹ * f (T B (U.symm (R (N x) (U z)))) = _
  rw [tr (N x) (by simp [harmonicShear,det_fin_two]),U.symm_apply_apply,
    ← Module.End.mul_apply,← map_mul,conj,map_mul,Module.End.mul_apply,fix]
  let v : S := ⟨z,hz⟩
  have he (b : O) : f (T (N b) z) = ψ ((b:K) / (q:K)) * W v := by
    let y := (harmonicRamifiedEquiv p).symm ((b:K)/(q:K))
    have ey : E y = (b:K)/(q:K) := (harmonicRamifiedEquiv p).apply_symm_apply _
    unfold harmonicShear
    rw [harmonic_original_unipotent]
    have hw := wh y v
    rw [ey] at hw
    exact (extW (harmonicSmoothTranslate L.D a (L.P.N y) v)).trans hw
  rw [he,harmonic_shear_phase ψ ker _ hu,mul_comm _ (W v),← mul_assoc,
    inv_mul_cancel₀ hn,one_mul]

end QuadraticTwists.Hilbert.Hecke
