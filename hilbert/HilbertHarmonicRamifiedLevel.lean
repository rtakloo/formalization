import HilbertHarmonicRamifiedSign

/-! §22, lines 5100–5107. The rational completion carries every local
level onto the corresponding integral p-adic matrices, including level
zero. This identifies the transported fixed spaces in F732. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Matrix
open scoped Classical InnerProductSpace
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
variable {p : ℕ} [Fact p.Prime]
local notation "w" => harmonicRatPlace p
local notation "K" => ℚ_[p]
local notation "O" => ℤ_[p]
local notation "E" => Classical.choose (harmonic_completion (p:=p))

theorem harmonic_padic_level_iff (i : ℕ) (A : Matrix (Fin 2) (Fin 2) K) :
    (‖A.det‖ = 1 ∧ ‖A 0 0‖ ≤ 1 ∧ ‖A 0 1‖ ≤ 1 ∧ ‖A 1 0‖ ≤ ((p:ℝ)^i)⁻¹ ∧
      ‖A 1 1‖ ≤ 1) ↔
    ∃ a b x t : O, IsUnit (a*t-b*((p:O)^i*x)) ∧ A = harmonicPrimeLevel i a b x t := by
  have unit (a b x t : O) : IsUnit (a*t-b*((p:O)^i*x)) ↔
      ‖(harmonicPrimeLevel i a b x t).det‖ = 1 := by
    rw [PadicInt.isUnit_iff,det_fin_two]
    rfl
  constructor
  · rintro ⟨hd,ha,hb,hc,ht⟩
    have hn : (p:K)^i ≠ 0 := pow_ne_zero _
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hdiv : ‖A 1 0 / (p:K)^i‖ ≤ 1 := by
      rw [norm_div, div_le_one (norm_pos_iff.mpr hn), norm_pow, padicNormE.norm_p,inv_pow]
      exact hc
    let x : O := ⟨_,hdiv⟩
    let a : O := ⟨_,ha⟩
    let b : O := ⟨_,hb⟩
    let t : O := ⟨_,ht⟩
    have he : A = harmonicPrimeLevel i a b x t := by
      ext j k
      fin_cases j <;> fin_cases k <;> first | rfl | exact (mul_div_cancel₀ _ hn).symm
    exact ⟨a,b,x,t,(unit a b x t).mpr (he ▸ hd),he⟩
  · rintro ⟨a,b,x,t,hu,rfl⟩
    refine ⟨(unit a b x t).mp hu,a.2,b.2,?_,t.2⟩
    change ‖(p:K)^i*(x:K)‖ ≤ _
    rw [norm_mul,norm_pow,padicNormE.norm_p,inv_pow]
    exact mul_le_of_le_one_right (by positivity) x.2

theorem harmonic_level_completion (i : ℕ) (A : Matrix (Fin 2) (Fin 2) K) :
    (∃ m : InvertibleAt w, levelRep w i m ∧ (E).mapMatrix m.val = A) ↔
    ∃ a b x t : O, IsUnit (a*t-b*((p:O)^i*x)) ∧ A = harmonicPrimeLevel i a b x t := by
  have norm (z : fieldAt w) : ‖E z‖ = ‖z‖ := (harmonic_completion (p:=p)).choose_spec z
  have eq : (Ideal.absNorm (w).maximalIdeal.asIdeal : ℝ) = (p:ℝ) := by
    exact_mod_cast (harmonic_rat_place p (Fact.out : p.Prime)).2
  rw [← harmonic_padic_level_iff]
  constructor
  · rintro ⟨m,h,rfl⟩
    rw [← RingHom.map_det]
    simpa only [levelRep,eq,RingHom.mapMatrix_apply,
      Matrix.map_apply,norm] using h
  · intro h
    choose B hB using fun j k => (harmonic_completion_bijective (p:=p)).2.2 (A j k)
    let m : Matrix (Fin 2) (Fin 2) (fieldAt w) := Matrix.of B
    have he : (E).mapMatrix m = A := by ext j k; exact hB j k
    rw [← he,← RingHom.map_det] at h
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,norm] at h
    refine ⟨⟨m,norm_ne_zero_iff.mp (h.1.trans_ne one_ne_zero)⟩,?_,he⟩
    rw [levelRep,eq]
    exact h

local notation "P" => FinitePlace ℚ
variable {τ : ∀ v : P, fieldAt v → ℂ} {d : P → ℕ}
    (M : ∀ v, TracePlace v (τ v) (d v)) (J : ∀ v, MixedFamily v (M v))
    (σ : ∀ v, (M v).D.Ω)
local notation "c" => (fun v : P => Prod.fst (MixedFamily.label (J v) (σ v)))

variable {D : ℤ}
variable (hD : rationalFundamental D) (hp : p ∈ D.natAbs.primeFactors)
local notation "η" => harmonicPadicChar hD hp

theorem harmonic_ramified_sign_of_transport [NeZero (rationalModulus D p)]
    (ρ : Matrix (Fin 2) (Fin 2) K →* Module.End ℂ ((M w).D.X (σ w))) (z : ((M w).D.X (σ w)))
    (hf : harmonicIwahoriFixed (p:=p) ρ z)
    (hs : ∀ t : K, t ≠ 0 → ∀ g : Matrix (Fin 2) (Fin 2) K, ρ (t • g) = ρ g)
    (hi : ∀ g : Matrix (Fin 2) (Fin 2) K, g.det ≠ 0 →
      ∀ u v : ((M w).D.X (σ w)), ⟪ρ g u, ρ g v⟫_ℂ = ⟪u,v⟫_ℂ)
    (hir : ∀ S : Submodule ℂ ((M w).D.X (σ w)), S ≠ ⊥ → IsClosed (S : Set ((M w).D.X (σ w))) →
      (∀ g : Matrix (Fin 2) (Fin 2) K, g.det ≠ 0 → ∀ y ∈ S, ρ g y ∈ S) → S = ⊤)
    (ℓ : ((M w).D.X (σ w)) →ₗ[ℂ] ℂ)
    (hℓ : ∀ x : O, ℓ (ρ (harmonicShear D p x) z) = ZMod.stdAddChar (rationalReduction D p x))
    (act : ∀ m : InvertibleAt w, ∀ y : ((M w).D.X (σ w)),
      (M w).D.ρ (σ w) ((M w).H.e (projAt w m)) y =
        η (((harmonic_completion (p:=p)).choose).mapMatrix m.val).det • ρ (((harmonic_completion (p:=p)).choose).mapMatrix m.val) y) :
    c w = 2 * rationalExponent D p ∧
    harmonicAxisW M J σ w = η (-1) • harmonicAxisNew M J σ w := by
  refine harmonic_ramified_family M J σ hD hp ρ z hf hs hi hir ℓ hℓ ?_ act
  intro i y
  rw [kOne_fixed_iff w (M w) (J w).family i (σ w) y, kOneImage_eq]
  constructor
  · intro fix a b x t hu
    obtain ⟨m,hm,he⟩ := (harmonic_level_completion (p:=p) i
      (harmonicPrimeLevel i a b x t)).mpr ⟨a,b,x,t,hu,rfl⟩
    have h : (M w).D.ρ (σ w) ((M w).H.e (projAt w m)) y = y :=
      fix _ ⟨m,hm,rfl⟩
    rw [act,he] at h
    exact h
  · rintro fix _ ⟨m,hm,rfl⟩
    obtain ⟨a,b,x,t,hu,he⟩ := (harmonic_level_completion (p:=p) i
      ((E).mapMatrix m.val)).mp ⟨m,hm,rfl⟩
    change (M w).D.ρ (σ w) ((M w).H.e (projAt w m)) y = y
    rw [act,he]
    exact fix a b x t hu

end QuadraticTwists.Hilbert.Hecke
