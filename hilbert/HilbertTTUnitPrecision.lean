import HilbertTTResiduePrecision
import HilbertTTExceptionalFamily

/-! §27, v1 lines 6112–6123. Write t=d*u with d fixed and u a unit.
Keeping the norm of 1-t fixed preserves the determinant shell.
The precision below is independent of d and both torus coordinates. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsLocalRing
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "O" => w.maximalIdeal.adicCompletionIntegers F
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

theorem tt_unit_entries (d z : K) (u v : O) (p : Kˣ × Kˣ)
    (hu : ‖(u:K)‖ = 1) (hv : ‖(v:K)‖ = 1)
    (hd : ‖1-d*(u:K)‖ = ‖1-d*(v:K)‖) :
    let M := z • ttRegularMatrix (d*(u:K)) p
    let N := z • ttRegularMatrix (d*(v:K)) p
    ‖M.det‖ = ‖N.det‖ ∧
    (∀ i j, ‖M i j‖ = ‖N i j‖) ∧
    (∀ i j, ‖M i j - N i j‖ ≤ ‖M i j‖ * ‖(u:K)-(v:K)‖) := by
  intro M N
  refine ⟨?_,?_,?_⟩
  · simp only [M,N,Matrix.det_smul,ttRegularMatrix_det,norm_mul,hd]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [M,N,ttRegularMatrix,norm_mul,hu,hv]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [M,N,ttRegularMatrix,← mul_sub,norm_mul,hu,mul_assoc] <;> positivity

def ttPrimitive (M : M₂) : Prop :=
  (∀ i j, ‖M i j‖ ≤ 1) ∧ ∃ i j, ‖M i j‖ = 1

theorem tt_unit_primitive (d z : K) (u v : O) (p : Kˣ × Kˣ)
    (hu : ‖(u:K)‖ = 1) (hv : ‖(v:K)‖ = 1)
    (hd : ‖1-d*(u:K)‖ = ‖1-d*(v:K)‖) :
    ttPrimitive w (z • ttRegularMatrix (d*(u:K)) p) ↔
    ttPrimitive w (z • ttRegularMatrix (d*(v:K)) p) := by
  have he := (tt_unit_entries w d z u v p hu hv hd).2.1
  unfold ttPrimitive
  simp only [he]

theorem tt_unit_precision (f : ProjectiveAt w → ℂ)
    (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    ∃ n : ℕ, 0 < n ∧ ∀ (d : K) (u v : O) (p : Kˣ × Kˣ) (M N : InvertibleAt w),
      M.val = ttRegularMatrix (d*(u:K)) p → N.val = ttRegularMatrix (d*(v:K)) p →
      ‖(u:K)‖ = 1 → ‖(v:K)‖ = 1 → ‖1-d*(u:K)‖ = ‖1-d*(v:K)‖ →
      Ideal.Quotient.mk ((maximalIdeal O)^n) u = Ideal.Quotient.mk ((maximalIdeal O)^n) v →
      f (projAt w M) = f (projAt w N) := by
  obtain ⟨C,hC,hn,hi,hl⟩ := tt_integral_lift w f hf.continuous hc
  have hR : ∃ R : ℕ, ∀ X ∈ C, (q^R)⁻¹ ≤ ‖X.det‖ := by
    rcases C.eq_empty_or_nonempty with h | h
    · exact ⟨0,by simp [h]⟩
    have hdet : Continuous (fun X : M₂ => ‖X.det‖) := by
      simp only [Matrix.det_fin_two]
      fun_prop
    obtain ⟨X,hX,hmin⟩ := hC.exists_isMinOn h hdet.continuousOn
    have hq : 1 < q := by
      exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
    obtain ⟨R,hsmall⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr (hn X hX))
      (inv_lt_one_of_one_lt₀ hq)
    rw [inv_pow] at hsmall
    exact ⟨R,fun Y hY => hsmall.le.trans (hmin hY)⟩
  obtain ⟨R,hR⟩ := hR
  obtain ⟨n,hpos,hprec⟩ := tt_residue_precision w R f hf
  refine ⟨n,hpos,?_⟩
  intro d u v p M N hM hN hu hv hd hres
  by_cases h : f (projAt w M) = 0 ∧ f (projAt w N) = 0
  · exact h.1.trans h.2.symm
  obtain ⟨z,hz⟩ : ∃ z : Kˣ, (z:K) • M.val ∈ C ∨ (z:K) • N.val ∈ C := by
    by_cases hm : f (projAt w M) = 0
    · obtain ⟨z,hz⟩ := hl N (fun he => h ⟨hm,he⟩)
      exact ⟨z,Or.inr hz⟩
    obtain ⟨z,hz⟩ := hl M hm
    exact ⟨z,Or.inl hz⟩
  let A := (z:K) • M.val
  let B := (z:K) • N.val
  have he : ‖A.det‖ = ‖B.det‖ ∧ (∀ i j, ‖A i j‖ = ‖B i j‖) ∧
      (∀ i j, ‖A i j - B i j‖ ≤ ‖A i j‖ * ‖(u:K)-(v:K)‖) := by
    unfold A B
    rw [hM,hN]
    exact tt_unit_entries w d z u v p hu hv hd
  have ha : (q^R)⁻¹ ≤ ‖A.det‖ ∧ ∀ i j, ‖A i j‖ ≤ 1 := by
    rcases hz with hz | hz
    · exact ⟨hR A hz,hi A hz⟩
    · simp only [he.1,he.2.1]
      exact ⟨hR B hz,hi B hz⟩
  have hb (i j : Fin 2) : ‖B i j‖ ≤ 1 := (he.2.1 i j).ge.trans (ha.2 i j)
  let U : ttBoundedReps w R := ⟨fun i j => ⟨A i j,(completion_le _ _).mp (ha.2 i j)⟩,ha.1⟩
  let V : ttBoundedReps w R := ⟨fun i j => ⟨B i j,(completion_le _ _).mp (hb i j)⟩,ha.1.trans he.1.le⟩
  have h1 : projAt w M = projAt w (ttBoundedLift w R U) :=
    Quotient.sound (s := scalarRel w) ⟨z,rfl⟩
  have h2 : projAt w N = projAt w (ttBoundedLift w R V) :=
    Quotient.sound (s := scalarRel w) ⟨z,rfl⟩
  rw [h1,h2]
  apply hprec
  intro i j
  have hdiff := (level_congruence w n ((u:K)-(v:K))).mpr ⟨_,Ideal.Quotient.eq.mp hres,rfl⟩
  have hbound := (he.2.2 i j).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (ha.2 i j)).trans hdiff)
  obtain ⟨x,hx,ex⟩ := (level_congruence w n _).mp hbound
  exact Ideal.Quotient.eq.mpr ((show x = U.val i j - V.val i j from Subtype.ext ex) ▸ hx)

end QuadraticTwists.Hilbert.Hecke
