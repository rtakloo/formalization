import HilbertHarmonicRationalIndex
import HilbertMellinContinuation
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-! §30, lines 7022–7046. Obtain the global equation used in the sign
argument from a classical Fricke eigenfunction at the conductor of
the image, without assuming an equation for its L-function. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Filter MeasureTheory Asymptotics
open scoped Topology Classical
set_option maxHeartbeats 1600000

variable {F : ℝ → ℂ} {N : ℝ} {r : ℕ} {e : ℂ}

/-- The slash operator for the Fricke matrix on the imaginary axis,
written without division by the automorphy factor. -/
def harmonicFrickeAxis (F : ℝ → ℂ) (N : ℝ) (r : ℕ) (e : ℂ) : Prop :=
  ∀ t : ℝ, 0 < t → F ((N*t)⁻¹) =
    e * (N:ℂ)^r * (Complex.I * t)^(2*r) * F t

theorem harmonic_fricke_mellin (hN : 0 < N) (h : harmonicFrickeAxis F N r e)
    (u : ℂ) :
    (N:ℂ)^u * mellin F u =
      (Complex.I^(2*r) * e) * (N:ℂ)^r * mellin F ((↑(2*r : ℕ):ℂ) - u) := by
  let c := Complex.I^(2*r) * e * (N:ℂ)^r
  have eq : mellin (fun t : ℝ => F ((N*t)⁻¹)) (-u) =
      mellin (fun t : ℝ => c • ((t:ℂ)^(↑(2*r : ℕ):ℂ) • F t)) (-u) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [h t ht, Complex.cpow_natCast, smul_eq_mul, c, mul_pow]
    ring
  rw [mellin_comp_mul_left (fun t => F t⁻¹) (-u) hN, mellin_comp_inv,
    neg_neg, mellin_const_smul, mellin_cpow_smul, smul_eq_mul, smul_eq_mul,
    neg_add_eq_sub] at eq
  exact eq

/-- Unfold in a right half-plane. The Dirichlet and Fourier series
use the same unnormalized coefficients and strictly positive frequencies. -/
theorem harmonic_mellin_unfold {a : ℕ → ℂ} {u z : ℂ}
    (expansion : ∀ t ∈ Set.Ioi (0:ℝ), HasSum
      (fun i => a i * Real.exp (-(2*Real.pi*((i:ℝ)+1))*t)) (F t))
    (hu : 0 < u.re)
    (dir : HasSum (fun i => a i / (↑((i:ℝ)+1):ℂ)^u) z) :
    mellin F u = Complex.Gamma u / (↑(2*Real.pi:ℝ):ℂ)^u * z := by
  have hs : Summable (fun i => ‖a i‖ / (2*Real.pi*((i:ℝ)+1))^u.re) := by
    convert dir.summable.norm.div_const ((2*Real.pi)^u.re) using 1
    funext i
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    ring
  refine (hasSum_mellin (fun i => Or.inr (by positivity)) hu expansion hs).unique ?_
  convert dir.mul_left (Complex.Gamma u / (↑(2*Real.pi:ℝ):ℂ)^u) using 1
  funext i
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
  ring

/-- Classical cuspidal data and the right-half-plane series in
unitary normalization. No functional equation is part of these data. -/
def harmonicAxisData (F : ℝ → ℂ) (r : ℕ) (L : ℂ → ℂ) : Prop :=
  LocallyIntegrableOn F (Set.Ioi 0) ∧
  (∀ x : ℝ, F =O[atTop] (· ^ x)) ∧
  (∀ x : ℝ, F =O[𝓝[>] 0] (· ^ x)) ∧
  Differentiable ℂ L ∧
  ∃ (a : ℕ → ℂ) (B : ℝ),
    (∀ t ∈ Set.Ioi (0:ℝ), HasSum
      (fun i => a i * Real.exp (-(2*Real.pi*((i:ℝ)+1))*t)) (F t)) ∧
    (∀ z : ℂ, B < z.re → HasSum
      (fun i => a i / (↑((i:ℝ)+1):ℂ)^(z + ((r:ℂ)-1/2))) (L z))

variable {L : ℂ → ℂ}

theorem harmonic_axis_completion (hr : 0 < r) (h : harmonicAxisData F r L)
    (z : ℂ) (hz : z.re = 1/2) :
    Complex.Gammaℂ (z + ((↑(2*r:ℕ):ℂ)-1)/2) * L z =
      2 * mellin F ((r:ℂ) + (z-1/2)) := by
  obtain ⟨hc,ht,hb,hL,a,B,expansion,dir⟩ := h
  let P := fun s : ℂ => mellin F ((r:ℂ) + s)
  have hp : Differentiable ℂ P := by
    intro s
    let u := (r:ℂ) + s
    have hm : DifferentiableAt ℂ (mellin F) u :=
      mellin_differentiableAt_of_isBigO_rpow hc (ht (-(u.re+1))) (by linarith)
        (hb (-(u.re-1))) (by linarith)
    have hc' : DifferentiableAt ℂ (fun z : ℂ => (r:ℂ) + z) s := by fun_prop
    exact DifferentiableAt.comp (g := mellin F) (f := fun z : ℂ => (r:ℂ)+z) s hm hc'
  have right (s : ℂ) (hs : max 0 B < s.re) :
      P s = 1 * (((1:ℝ):ℂ)^s * mellinGamma (fun _ : Unit => r) s * L (s+1/2)) := by
    have d := dir (s+1/2) (by simp; linarith [(max_lt_iff.mp hs).2])
    rw [show s + 1/2 + ((r:ℂ)-1/2) = r + s by ring] at d
    have hu : 0 < ((r:ℂ) + s).re := by
      rw [Complex.add_re,Complex.natCast_re]
      exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (max_lt_iff.mp hs).1
    simpa [mellinGamma,P] using harmonic_mellin_unfold expansion hu d
  have hs : -1 < (z-1/2).re := by simp [hz]
  have ht' := mellin_continuation (fun _ : Unit => r) (fun _ => hr) 1
    zero_lt_one 1 P L hp hL (max 0 B) right (z-1/2) hs
  simp [P,mellinGamma] at ht'
  rw [← one_div (2:ℂ)] at ht'
  rw [ht', Complex.Gammaℂ_def, Complex.cpow_neg,
    show z + ((↑(2*r:ℕ):ℂ)-1)/2 = (r:ℂ) + (z-1/2) by push_cast; ring]
  ring

theorem harmonic_fricke_unitary (hN : 0 < N) (h : harmonicFrickeAxis F N r e)
    (z : ℂ) :
    (N:ℂ)^(z/2) * mellin F ((r:ℂ) + (z-1/2)) =
      (Complex.I^(2*r) * e) * ((N:ℂ)^((1-z)/2) * mellin F ((r:ℂ) + (1-z-1/2))) := by
  let u := (r:ℂ) + (z-1/2)
  have hn : (N:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  have eq := harmonic_fricke_mellin hN h u
  rw [show (↑(2*r:ℕ):ℂ)-u = r+(1-z-1/2) by unfold u; push_cast; ring] at eq
  have he : (N:ℂ)^u * (N:ℂ)^((1-z)/2) = (N:ℂ)^(z/2) * (N:ℂ)^r := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hn, ← Complex.cpow_add _ _ hn]
    congr 1
    unfold u
    ring
  apply mul_left_cancel₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hn) : (N:ℂ)^u ≠ 0)
  calc
    _ = (N:ℂ)^(z/2) * ((N:ℂ)^u * mellin F u) := by unfold u; ring
    _ = _ := by
      rw [eq]
      linear_combination -(Complex.I^(2*r) * e * mellin F ((r:ℂ) + (1-z-1/2))) * he

/-- The classical data at the conductor and product of local eigenvalues
give exactly the completion and sign of the image used by F596. -/
theorem harmonic_standard_of_axis {P : Type} (q : P → ℕ) (b : P → LocalLabel)
    (hr : 0 < r) (h : harmonicAxisData F r L)
    (hn : 0 < harmonicStandardConductor 1 q b)
    (fr : harmonicFrickeAxis F (harmonicStandardConductor 1 q b) r
      (∏' v, (labelSign (b v).2:ℂ))) :
    harmonicStandardFE 1 q (fun _ : Unit => 2*r) b L := by
  unfold harmonicStandardFE
  intro N Λ z hz
  have hz' : (1-z).re = 1/2 := by rw [Complex.sub_re,Complex.one_re,hz]; ring
  simp only [Λ, harmonicStandardRoot, Fintype.prod_unique]
  rw [mul_assoc _ _ (L z), mul_assoc _ _ (L (1-z)),
    harmonic_axis_completion hr h z hz, harmonic_axis_completion hr h (1-z) hz']
  unfold N
  linear_combination 2 * harmonic_fricke_unitary hn fr z

open NumberField
local notation "P" => FinitePlace ℚ

variable {τ : ∀ v : P, fieldAt v → ℂ} {d : P → ℕ}
    (M : ∀ v, TracePlace v (τ v) (d v)) (J : ∀ v, MixedFamily v (M v))
    (σ : ∀ v, (M v).D.Ω) (E : Finset P)

def harmonicAxisNew (v : P) : (M v).D.X (σ v) :=
  oldVector ((J v).family.table (σ v)).table 0

def harmonicAxisW (v : P) : (M v).D.X (σ v) :=
  let B := (J v).family.fricke (σ v)
  (M v).D.ρ (σ v) ((M v).H.e (projAt v
    (frickeRep v B.a B.ne ((J v).label (σ v)).1))) (harmonicAxisNew M J σ v)

/-- Multilinear evaluation on the new tensor. Only the nonspherical
factors need to be moved. -/
theorem harmonic_axis_local_product
    (φ : MultilinearMap ℂ (fun v : E => (M v).D.X (σ v)) ℂ) :
    φ (fun v => harmonicAxisW M J σ v) =
      (∏ v ∈ E, (labelSign ((J v).label (σ v)).2:ℂ)) *
        φ (fun v => harmonicAxisNew M J σ v) := by
  have eig (v : P) : harmonicAxisW M J σ v =
      (labelSign ((J v).label (σ v)).2:ℂ) • harmonicAxisNew M J σ v :=
    ((J v).family.fricke (σ v)).eigen
  simp_rw [eig]
  rw [φ.map_smul_univ, smul_eq_mul]
  congr 1
  exact Finset.prod_attach E (fun v => (labelSign ((J v).label (σ v)).2:ℂ))

/-- A criterion for the FE premise of F611. The only transformation
input is change of variables by the global Fricke matrix, with the
finite matrices still acting on the tensor. No sign is assumed. -/
theorem harmonic_rat_axis_fe (n : ℕ)
    (outside : ∀ v ∉ E, ((J v).label (σ v)).1 = 0)
    (φ : ℝ → MultilinearMap ℂ (fun v : E => (M v).D.X (σ v)) ℂ)
    (data : harmonicAxisData (fun t => φ t (fun v => harmonicAxisNew M J σ v)) (n+1) L)
    (matrix : let C := ∏ v ∈ E, (harmonicRatNorm v:ℝ)^((J v).label (σ v)).1
              ∀ t : ℝ, 0 < t →
                φ ((C*t)⁻¹) (fun v => harmonicAxisNew M J σ v) =
                  (C:ℂ)^(n+1) * (Complex.I*t)^(2*(n+1)) *
                    φ t (fun v => harmonicAxisW M J σ v)) :
    harmonicStandardFE 1 (fun p : Nat.Primes => p.val) (fun _ : Unit => 2*(n+1))
      (fun p => (J (harmonicRatPlace p.val)).label (σ (harmonicRatPlace p.val))) L := by
  let b := fun v => (J v).label (σ v)
  let C := ∏ v ∈ E, (harmonicRatNorm v:ℝ)^(b v).1
  have hc : harmonicStandardConductor 1 harmonicRatNorm b = C := by
    unfold harmonicStandardConductor
    rw [one_pow,one_mul,tprod_eq_prod (s:=E) (fun v hv => by
      rw [show (b v).1 = 0 from outside v hv,pow_zero])]
  have hm (v) (hv : v ∉ E) : (labelSign (b v).2:ℂ) = 1 := by
    have he : (b v).2 = true :=
      family_admissible v (M v).D (M v).ψ (M v).P (M v).h (M v).H
        (J v).label (J v).x (J v).family (σ v) (outside v hv)
    simp [he,labelSign]
  apply (harmonic_rat_fe n b L).mpr
  apply harmonic_standard_of_axis harmonicRatNorm b (Nat.succ_pos n) data
  · rw [hc]
    exact Finset.prod_pos fun v _ => pow_pos (by exact_mod_cast (harmonic_rat_prime v).pos) _
  rw [hc,tprod_eq_prod hm]
  intro t ht
  refine (matrix t ht).trans ?_
  rw [harmonic_axis_local_product]
  unfold C b
  simp only [Nat.succ_eq_add_one]
  ring

end QuadraticTwists.Hilbert.Hecke
