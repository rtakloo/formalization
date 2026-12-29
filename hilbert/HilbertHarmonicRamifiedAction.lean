import HilbertHarmonicRamifiedLevel
import HilbertHarmonicSmoothIrreducible
import HilbertHarmonicRationalAction

/-! §22, lines 5100–5107. Untwist the actual family action over the
rational completion. Singular matrices act by zero. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Matrix
open scoped Classical InnerProductSpace
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 300000
variable {p : ℕ} [Fact p.Prime] {D : ℤ}
local notation "w" => harmonicRatPlace p
local notation "K" => ℚ_[p]
local notation "O" => ℤ_[p]
local notation "F" => fieldAt w
local notation "A" => Matrix (Fin 2) (Fin 2) K
local notation "B" => Matrix (Fin 2) (Fin 2) F
local notation "E" => Classical.choose (harmonic_completion (p:=p))

def harmonicRamifiedEquiv (p : ℕ) [Fact p.Prime] :
    fieldAt (harmonicRatPlace p) ≃+* ℚ_[p] :=
  RingEquiv.ofBijective (harmonic_completion (p:=p)).choose
    (harmonic_completion_bijective (p:=p)).2

section
variable {τ : fieldAt (harmonicRatPlace p) → ℂ} {d : ℕ} (L : TracePlace (harmonicRatPlace p) τ d) (σ : L.D.Ω)
  (hD : rationalFundamental D) (hp : p ∈ D.natAbs.primeFactors)
local notation "V" => L.D.X σ
local notation "η" => harmonicPadicChar hD hp

def harmonicMatrixExtension : B →* Module.End ℂ V where
  toFun m := if h : m.det ≠ 0 then
    (L.D.ρ σ (L.H.e (projAt w ⟨m,h⟩))).toLinearEquiv.toLinearMap else 0
  map_one' := by
    let m : InvertibleAt w := ⟨1,by simp⟩
    have he : L.H.e (projAt w m) = 1 := by
      apply mul_left_cancel (a := L.H.e (projAt w m))
      rw [mul_one,← L.H.mul]
      congr 2
      exact Subtype.ext (one_mul _)
    rw [dif_pos (show (1:B).det ≠ 0 by simp)]
    ext x
    change L.D.ρ σ (L.H.e (projAt w m)) x = x
    rw [he]
    apply (L.D.ρ σ 1).injective
    exact (L.D.rep σ 1 1 x).symm.trans (congrArg (fun g => L.D.ρ σ g x) (one_mul _))
  map_mul' m n := by
    by_cases hm : m.det = 0
    · simp [det_mul,hm]
    by_cases hn : n.det = 0
    · simp [det_mul,hn]
    rw [dif_pos hm,dif_pos hn,dif_pos (show (m*n).det ≠ 0 by rw [det_mul];exact mul_ne_zero hm hn)]
    ext x
    exact (congrArg (fun g => L.D.ρ σ g x) (L.H.mul ⟨m,hm⟩ ⟨n,hn⟩)).trans
      (L.D.rep σ _ _ x)

omit [Fact p.Prime] in
theorem harmonic_extension_apply (m : B) (hm : m.det ≠ 0) (x : V) :
    harmonicMatrixExtension L σ m x = L.D.ρ σ (L.H.e (projAt w ⟨m,hm⟩)) x := by
  simp only [harmonicMatrixExtension,MonoidHom.coe_mk,OneHom.coe_mk,dif_pos hm]
  rfl

def harmonicRamifiedAction : A →* Module.End ℂ V where
  toFun m := η m.det • harmonicMatrixExtension L σ ((harmonicRamifiedEquiv p).symm.mapMatrix m)
  map_one' := by simp
  map_mul' m n := by
    rw [det_mul,map_mul,map_mul,map_mul]
    ext x
    simp [smul_smul,mul_comm]

local notation "R" => harmonicRamifiedAction L σ hD hp

theorem harmonic_ramified_action_apply (m : InvertibleAt w) (x : V) :
    R ((E).mapMatrix m.val) x =
      η ((E).mapMatrix m.val).det • L.D.ρ σ (L.H.e (projAt w m)) x := by
  have he : (harmonicRamifiedEquiv p).symm.mapMatrix ((E).mapMatrix m.val) = m.val :=
    (harmonicRamifiedEquiv p).mapMatrix.symm_apply_apply m.val
  change η _ • harmonicMatrixExtension L σ _ x = _
  rw [he,harmonic_extension_apply L σ m.val m.property]

theorem harmonic_ramified_action_recover (m : InvertibleAt w) (x : V) :
    L.D.ρ σ (L.H.e (projAt w m)) x = η ((E).mapMatrix m.val).det • R ((E).mapMatrix m.val) x := by
  have hn : ((E).mapMatrix m.val).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact map_ne_zero_iff (E) (E).injective |>.mpr m.property
  rw [harmonic_ramified_action_apply,smul_smul,← sq,harmonic_padic_sq hD hp _ hn,one_smul]

theorem harmonic_ramified_action_scalar (t : K) (ht : t ≠ 0) (m : A) :
    R (t • m) = R m := by
  obtain ⟨s,hs⟩ := (harmonic_completion_bijective (p:=p)).2.2 t
  have ns : s ≠ 0 := by intro h; simp [h] at hs; exact ht hs.symm
  let u : InvertibleAt w := ⟨s • (1:B),by simp [det_smul,ns]⟩
  let o : InvertibleAt w := ⟨1,by simp⟩
  have he : projAt w o = projAt w u := by
    apply Quotient.sound (s:=scalarRel w)
    exact ⟨Units.mk0 s ns,rfl⟩
  have hu : (E).mapMatrix u.val = t • (1:A) := by
    ext i j
    by_cases h : i = j <;> simp [h,u,RingHom.mapMatrix_apply,Matrix.smul_apply,hs,Matrix.one_apply]
  have h1 : R (t • (1:A)) = R 1 := by
    have ho : (E).mapMatrix o.val = (1:A) := map_one _
    ext x
    rw [← hu,← ho,harmonic_ramified_action_apply,harmonic_ramified_action_apply,
      he,hu,ho,det_smul,Fintype.card_fin,det_one,mul_one,map_pow,
      harmonic_padic_sq hD hp _ ht,map_one]
  rw [← one_mul m,← smul_mul_assoc,map_mul,h1,map_one,one_mul,one_mul]

theorem harmonic_ramified_action_inner (m : A) (hm : m.det ≠ 0) (u v : V) :
    ⟪R m u,R m v⟫_ℂ = ⟪u,v⟫_ℂ := by
  obtain ⟨a,ha⟩ := (harmonicRamifiedEquiv p).mapMatrix.surjective m
  change (E).mapMatrix a = m at ha
  subst m
  have hn : a.det ≠ 0 := by
    intro h; rw [← RingHom.map_det,h,map_zero] at hm; exact hm rfl
  let b : InvertibleAt w := ⟨a,hn⟩
  rw [harmonic_ramified_action_apply L σ hD hp b,harmonic_ramified_action_apply L σ hD hp b]
  rcases sq_eq_one_iff.mp (harmonic_padic_sq hD hp _ hm) with h|h <;>
    rw [h] <;> simp <;> exact
      (LinearMap.norm_map_iff_inner_map_map (𝕜:=ℂ) (L.D.ρ σ (L.H.e (projAt w b)))).mp
        (L.D.norm σ (L.H.e (projAt w b))) u v

theorem harmonic_ramified_action_irred (irr : harmonicHilbertIrred L.D σ)
    (S : Submodule ℂ V) (hn : S ≠ ⊥) (hc : IsClosed (S : Set V))
    (stable : ∀ m : A, m.det ≠ 0 → ∀ y ∈ S, R m y ∈ S) : S = ⊤ := by
  apply irr S hn hc
  intro g y hy
  obtain ⟨m,rfl⟩ := harmonic_action_surj w L g
  rw [harmonic_ramified_action_recover L σ hD hp]
  apply S.smul_mem
  apply stable _ _ y hy
  rw [← RingHom.map_det]
  exact map_ne_zero_iff (E) (E).injective |>.mpr m.property

end

variable {τ : ∀ v : FinitePlace ℚ, fieldAt v → ℂ} {d : FinitePlace ℚ → ℕ}
    (M : ∀ v, TracePlace v (τ v) (d v)) (J : ∀ v, MixedFamily v (M v))
    (σ : ∀ v, (M v).D.Ω) (hD : rationalFundamental D) (hp : p ∈ D.natAbs.primeFactors)
local notation "T" => harmonicRamifiedAction (M w) (σ w) hD hp

theorem harmonic_ramified_sign_of_model [NeZero (rationalModulus D p)]
    (irr : harmonicHilbertIrred (M w).D (σ w))
    (z : (M w).D.X (σ w)) (hf : harmonicIwahoriFixed (p:=p) T z)
    (ℓ : (M w).D.X (σ w) →ₗ[ℂ] ℂ)
    (hℓ : ∀ x : O, ℓ (T (harmonicShear D p x) z) = ZMod.stdAddChar (rationalReduction D p x)) :
    ((J w).label (σ w)).1 = 2 * rationalExponent D p ∧
    harmonicAxisW M J σ w = harmonicPadicChar hD hp (-1) • harmonicAxisNew M J σ w :=
  harmonic_ramified_sign_of_transport M J σ hD hp T z hf
    (harmonic_ramified_action_scalar _ _ _ _)
    (harmonic_ramified_action_inner _ _ _ _)
    (harmonic_ramified_action_irred _ _ _ _ irr)
    ℓ hℓ (harmonic_ramified_action_recover _ _ _ _)

end QuadraticTwists.Hilbert.Hecke
