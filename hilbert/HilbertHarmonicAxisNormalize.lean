import HilbertHarmonicAxisTranslate

/-! §22, v1 lines 5090–5093. Nonzero upper-half-plane evaluation forces
the first coefficient of a simultaneous eigenvector to be nonzero.
Divide by it to recover the prescribed classical twist with its original
Fourier normalization and the shift by half the weight minus one half. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Complex Filter Function.Periodic
local notation "I∞" => comap Complex.im atTop
set_option maxHeartbeats 900000

variable {q k : ℕ} {eig : ℕ → ℂ} {f : ℂ → ℂ}

/-- The twist comparison is unnecessary for nonvanishing. A single nonzero
evaluation anywhere in the upper half-plane suffices. -/
theorem harmonic_first_of_translate
    (per : Function.Periodic f 1) (hol : DifferentiableOn ℂ f {z | 0 < z.im})
    (hz : ZeroAtFilter I∞ f) (ev : ∃ z : ℂ, 0 < z.im ∧ f z ≠ 0)
    (good : ∀ p : ℕ, p.Prime → ¬ p ∣ q → harmonicTranslateLaw f p ((p:ℂ)^k) (eig p))
    (bad : ∀ p : ℕ, p.Prime → p ∣ q → harmonicTranslateLaw f p 0 0) :
    harmonicQCoefficient f 0 ≠ 0 := by
  intro h
  have hall (m : ℕ) (hm : 0 < m) : harmonicAxisPositive f m = 0 := by
    refine harmonic_classical_unique (q:=q) (k:=k) (eig:=eig) (b:=fun _ => 0)
      (a:=harmonicAxisPositive f) h ?_ ?_ m hm
    · intro p hp hg
      refine ⟨harmonic_translate_T f per hol hz p hp.pos k _ (good p hp hg), ?_⟩
      intro j _
      simp
    · intro p hp hd j hj
      exact ⟨harmonic_translate_U_zero f per hol hz p hp.pos (bad p hp hd) j hj,rfl⟩
  have hzero (m : ℕ) : harmonicTaylor f m = 0 := by
    cases m with
    | zero => simp [harmonicTaylor,cuspFunction_zero_of_zero_at_inf one_pos hz]
    | succ i => exact (harmonic_taylor_positive f (Nat.succ_pos i)).trans (hall _ (Nat.succ_pos i))
  obtain ⟨z,hz',hne⟩ := ev
  have hs := harmonic_taylor_expansion f per hol hz z hz'
  simp only [hzero, zero_mul] at hs
  exact hne (hs.unique hasSum_zero)

/-- For the F671 lift the nonzero witness is an evaluation of the underlying
automorphic function on the chosen component. -/
theorem harmonic_upper_eval_ne (n : ℕ) (φ : TraceQuotient ℚ → ℂ)
    (z : ℂ) (hs : 0 < z.im)
    (he : φ (leftProjection (MonoidHom.range (diagonalPGL ℚ))
      (harmonicRealLift (z-I))) ≠ 0) : harmonicUpperAxis n φ z ≠ 0 := by
  exact mul_ne_zero (inv_ne_zero (pow_ne_zero _
    (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne'))) he

variable {χ : DirichletCharacter ℂ q} {c : ℕ → ℂ} {r : ℕ}
  {N : ℝ} {e : ℂ} {F : ℝ → ℂ} {L : ℂ → ℂ}

/-- The normalized Fourier expansion on the positive axis. -/
theorem harmonic_twisted_fourier_div
    (hχ : χ.IsQuadratic) (hc : c 1 = 1)
    (good : ∀ p : ℕ, p.Prime → ¬ p ∣ q →
      harmonicClassicalT k p c (eig p) ∧ harmonicClassicalT k p (harmonicAxisPositive f) (χ p * eig p))
    (bad : ∀ p : ℕ, p.Prime → p ∣ q → ∀ m : ℕ, 0 < m → harmonicAxisPositive f (p*m) = 0)
    (hf : harmonicFourierAxis (harmonicQCoefficient f) F)
    (ha : harmonicQCoefficient f 0 ≠ 0) :
    harmonicFourierAxis (fun i => χ (↑(i+1:ℕ)) * c (i+1))
      (fun t => F t / harmonicQCoefficient f 0) := by
  intro t ht
  convert (hf t ht).div_const (harmonicQCoefficient f 0) using 1
  funext i
  have h := harmonic_classical_twist_coeff hχ hc good bad (i+1) (Nat.succ_pos i)
  simp only [harmonicAxisPositive, Nat.add_sub_cancel] at h
  simp only [harmonicFourierTerm, h]
  field_simp
  ring

/-- The original classical L-function is given by its series in a right
half-plane. The resulting normalized axis data include both cusp estimates,
and the continuation identity holds also at the central point. -/
theorem harmonic_twist_axis_normalize
    (per : Function.Periodic f 1) (hol : DifferentiableOn ℂ f {z | 0 < z.im})
    (hz : ZeroAtFilter I∞ f) (ev : ∃ z : ℂ, 0 < z.im ∧ f z ≠ 0)
    (hχ : χ.IsQuadratic) (hc : c 1 = 1)
    (good : ∀ p : ℕ, p.Prime → ¬ p ∣ q →
      harmonicClassicalT (2*r-1) p c (eig p) ∧
      harmonicTranslateLaw f p ((p:ℂ)^(2*r-1)) (χ p * eig p))
    (bad : ∀ p : ℕ, p.Prime → p ∣ q → harmonicTranslateLaw f p 0 0)
    (axis : ∀ t : ℝ, 0 < t → f (t*I) = F t)
    (hn : 0 < N) (fr : harmonicFrickeAxis F N r e)
    (hL : Differentiable ℂ L) (B : ℝ)
    (dir : ∀ s : ℂ, B < s.re → HasSum
      (fun i : ℕ => χ (↑(i+1:ℕ)) * c (i+1) / (↑((i:ℝ)+1):ℂ)^s) (L s)) :
    let A := harmonicQCoefficient f 0
    A ≠ 0 ∧
    harmonicAxisData (fun t => F t / A) r (fun z => L (z + ((r:ℂ)-1/2))) ∧
    (∀ z : ℂ, harmonicAxisContinuation F r z / A = L (z + ((r:ℂ)-1/2))) ∧
    harmonicAxisContinuation F r (1/2) / A = L r := by
  intro A
  have ha : A ≠ 0 := harmonic_first_of_translate (k:=2*r-1)
    (eig:=fun p => χ p * eig p) per hol hz ev (fun p hp hg => (good p hp hg).2) bad
  have hg (p : ℕ) (hp : p.Prime) (hd : ¬ p ∣ q) :=
    And.intro (good p hp hd).1
      (harmonic_translate_T f per hol hz p hp.pos _ _ (good p hp hd).2)
  have hb (p : ℕ) (hp : p.Prime) (hd : p ∣ q) :=
    harmonic_translate_U_zero f per hol hz p hp.pos (bad p hp hd)
  have hf : harmonicFourierAxis (harmonicQCoefficient f) F := by
    intro t ht
    rw [← axis t ht]
    exact harmonic_q_expansion f per hol hz t ht
  have hcont := harmonic_classical_twist_axis hχ hc hg hb hf hn fr hL B dir
  have hall (z : ℂ) : harmonicAxisContinuation F r z / A = L (z + ((r:ℂ)-1/2)) := by
    rw [hcont]
    exact mul_div_cancel_left₀ _ ha
  refine ⟨ha, ?_, hall, ?_⟩
  · have hfr : harmonicFrickeAxis (fun t => F t / A) N r e := by
      intro t ht
      dsimp only
      rw [fr t ht, mul_div_assoc]
    have hder : Differentiable ℂ (fun z : ℂ => L (z + ((r:ℂ)-1/2))) :=
      hL.comp (differentiable_id.add_const _)
    apply harmonic_axis_data_given (harmonic_twisted_fourier_div hχ hc hg hb hf ha)
      hn hfr hder (B+1)
    intro z hz'
    apply dir
    simp
    linarith [Nat.cast_nonneg (α:=ℝ) r]
  · rw [hall]
    congr 1
    ring

end QuadraticTwists.Hilbert.Hecke
