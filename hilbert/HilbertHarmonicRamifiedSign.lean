import HilbertHarmonicRamifiedDescent
import HilbertHarmonicIdeleCharacter
import HilbertHarmonicAxisMatrix
import HilbertHarmonicSteinbergTensor

/-! §22, lines 5100–5107. Transfer the doubled conductor line to the
actual member of the mixed family and act on its chosen new vector. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Matrix
open scoped Classical InnerProductSpace
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
local notation "P" => FinitePlace ℚ
variable {τ : ∀ v : P, fieldAt v → ℂ} {d : P → ℕ}
    (M : ∀ v, TracePlace v (τ v) (d v)) (J : ∀ v, MixedFamily v (M v))
    (σ : ∀ v, (M v).D.Ω)
local notation "c" => (fun v : P => Prod.fst (MixedFamily.label (J v) (σ v)))

theorem harmonic_ramified_rep (v : P) :
    ∃ m : InvertibleAt v, m.val = !![0,1;-((harmonicRatNorm v : fieldAt v)^c v),0] ∧
      (M v).D.ρ (σ v) ((M v).H.e (projAt v m)) (harmonicAxisNew M J σ v) =
        harmonicAxisW M J σ v := by
  let N := harmonicAxisConductor {v} c
  have h : 0 < N := harmonic_axis_pos {v} c
  have hn := harmonic_axis_nonzero v N h
  let m : InvertibleAt v := ⟨!![0,1;-(N:fieldAt v),0],by simp [det_fin_two,hn]⟩
  refine ⟨m,?_,?_⟩
  · simp [m,N,harmonicAxisConductor]
  have e : projAt v (harmonicAxisRep v N h) = projAt v m := by
    apply Quotient.sound (s:=scalarRel v)
    refine ⟨Units.mk0 (-(N:fieldAt v)) (neg_ne_zero.mpr hn),?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [harmonicAxisRep,m,Matrix.smul_apply,hn]
  rw [← e]
  exact harmonic_axis_change M J σ {v} v (by simp)

variable {D : ℤ} {p : ℕ} [Fact p.Prime]
local notation "w" => harmonicRatPlace p
local notation "q" => rationalModulus D p
local notation "K" => ℚ_[p]
local notation "O" => ℤ_[p]
variable (hD : rationalFundamental D) (hp : p ∈ D.natAbs.primeFactors)
local notation "η" => harmonicPadicChar hD hp

theorem harmonic_ramified_family [NeZero (rationalModulus D p)]
    (ρ : Matrix (Fin 2) (Fin 2) K →* Module.End ℂ ((M w).D.X (σ w))) (z : ((M w).D.X (σ w)))
    (hf : harmonicIwahoriFixed (p:=p) ρ z)
    (hs : ∀ t : K, t ≠ 0 → ∀ g : Matrix (Fin 2) (Fin 2) K, ρ (t • g) = ρ g)
    (hi : ∀ g : Matrix (Fin 2) (Fin 2) K, g.det ≠ 0 →
      ∀ u v : ((M w).D.X (σ w)), ⟪ρ g u, ρ g v⟫_ℂ = ⟪u,v⟫_ℂ)
    (hir : ∀ S : Submodule ℂ ((M w).D.X (σ w)), S ≠ ⊥ → IsClosed (S : Set ((M w).D.X (σ w))) →
      (∀ g : Matrix (Fin 2) (Fin 2) K, g.det ≠ 0 → ∀ y ∈ S, ρ g y ∈ S) → S = ⊤)
    (ℓ : ((M w).D.X (σ w)) →ₗ[ℂ] ℂ)
    (hℓ : ∀ x : O, ℓ (ρ (harmonicShear D p x) z) = ZMod.stdAddChar (rationalReduction D p x))
    (hU : ∀ i y, y ∈ ((fun i => invariantSpace (M w).D ((J w).family.levels i) (σ w))) i ↔ ∀ a b x t : O, IsUnit (a*t-b*((p:O)^i*x)) →
      η (harmonicPrimeLevel i a b x t).det • ρ (harmonicPrimeLevel i a b x t) y = y)
    (act : ∀ m : InvertibleAt w, ∀ y : ((M w).D.X (σ w)),
      (M w).D.ρ (σ w) ((M w).H.e (projAt w m)) y =
        η (((harmonic_completion (p:=p)).choose).mapMatrix m.val).det • ρ (((harmonic_completion (p:=p)).choose).mapMatrix m.val) y) :
    c w = 2 * rationalExponent D p ∧
    harmonicAxisW M J σ w = η (-1) • harmonicAxisNew M J σ w := by
  letI : ∀ i, FiniteDimensional ℂ (((fun i => invariantSpace (M w).D ((J w).family.levels i) (σ w))) i) := fun i => (J w).family.finite i (σ w)
  have dim : ∀ i, Module.finrank ℂ (((fun i => invariantSpace (M w).D ((J w).family.levels i) (σ w))) i) = i+1-c w := fun i => (J w).family.dim i (σ w)
  obtain ⟨hc,_,_,sign,_⟩ :=
    harmonic_ramified_comparison ρ z hD hp hf hs hi ((fun i => invariantSpace (M w).D ((J w).family.levels i) (σ w))) hU hir ℓ hℓ (c w) dim
  refine ⟨hc,?_⟩
  have mem : harmonicAxisNew M J σ w ∈ ((fun i => invariantSpace (M w).D ((J w).family.levels i) (σ w))) (2*rationalExponent D p) := by
    rw [← hc]
    apply (kOne_fixed_iff w (M w) (J w).family _ (σ w) _).mpr
    intro g hg
    rw [kOneImage_eq] at hg
    obtain ⟨m,hm,rfl⟩ := hg
    exact ((J w).family.table (σ w)).fixed m hm
  obtain ⟨m,hm,ha⟩ := harmonic_ramified_rep M J σ w
  have he : ((harmonic_completion (p:=p)).choose).mapMatrix m.val = !![(0:K),1;-((q:K)^2),0] := by
    rw [hm, hc, (harmonic_rat_place p (Fact.out : p.Prime)).2, rational_modulus_pow]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [RingHom.mapMatrix_apply, mul_comm 2 (rationalExponent D p), pow_mul]
  rw [← ha, act, he]
  exact sign _ mem

end QuadraticTwists.Hilbert.Hecke
