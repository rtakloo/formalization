import HilbertKOneIdeal
import HilbertConductorAxis

/-! §27, v1 lines 6112–6123. On integral matrices with determinant
order at most R, local constancy on the projective group implies
one positive residue precision. This includes primitive representatives. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsLocalRing Metric
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "O" => w.maximalIdeal.adicCompletionIntegers F
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "X" => Fin 2 → Fin 2 → O

def ttIntegralMatrix (M : X) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j => (M i j : K)

def ttBoundedReps (R : ℕ) : Set (X) :=
  {M | (q^R)⁻¹ ≤ ‖(ttIntegralMatrix w M).det‖}

def ttBoundedLift (R : ℕ) (M : ttBoundedReps w R) : InvertibleAt w :=
  ⟨ttIntegralMatrix w M.val, by
    have hq : 0 < q := by
      exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
    exact norm_pos_iff.mp ((inv_pos.mpr (pow_pos hq R)).trans_le M.property)⟩

theorem tt_bounded_compact (R : ℕ) : IsCompact (ttBoundedReps w R) := by
  letI : CompactSpace O := axis_compact w
  have h : Continuous (fun M : X => ‖(ttIntegralMatrix w M).det‖) := by
    simp only [ttIntegralMatrix,Matrix.det_fin_two,Matrix.of_apply]
    fun_prop
  exact (isClosed_le continuous_const h).isCompact

theorem tt_residue_precision (R : ℕ) (f : ProjectiveAt w → ℂ) (hf : IsLocallyConstant f) :
    ∃ n : ℕ, 0 < n ∧ ∀ M N : ttBoundedReps w R,
      (∀ i j, Ideal.Quotient.mk ((maximalIdeal O)^n) (M.val i j) =
        Ideal.Quotient.mk ((maximalIdeal O)^n) (N.val i j)) →
      f (projAt w (ttBoundedLift w R M)) = f (projAt w (ttBoundedLift w R N)) := by
  letI := isCompact_iff_compactSpace.mp (tt_bounded_compact w R)
  have hL : Continuous (ttBoundedLift w R) := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    simp only [ttIntegralMatrix, Matrix.of_apply]
    exact continuous_subtype_val.comp ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))
  let g := f ∘ projAt w ∘ ttBoundedLift w R
  have hg : IsLocallyConstant g :=
    hf.comp_continuous ((continuous_quotient_mk' (s := scalarRel w)).comp hL)
  obtain ⟨δ,hδ,hcover⟩ := lebesgue_number_lemma_of_metric
    (show IsCompact (Set.univ : Set (ttBoundedReps w R)) from isCompact_univ)
    (fun c => hg.isOpen_fiber c) (fun x _ => Set.mem_iUnion.mpr ⟨g x,rfl⟩)
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hδ (inv_lt_one_of_one_lt₀ hq)
  have hsmall : (q^(n+1))⁻¹ < δ := by
    rw [← inv_pow]
    exact (pow_le_pow_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ hq).le
      (Nat.le_succ n)).trans_lt hn
  refine ⟨n+1,Nat.succ_pos _,?_⟩
  intro M N he
  obtain ⟨c,hc⟩ := hcover N (Set.mem_univ _)
  have hm : M ∈ ball N δ := by
    rw [mem_ball, Subtype.dist_eq,dist_pi_lt_iff hδ]
    intro i
    rw [dist_pi_lt_iff hδ]
    intro j
    change dist (M.val i j : K) (N.val i j : K) < δ
    rw [dist_eq_norm]
    exact ((level_congruence w (n+1) _).mpr
      ⟨_,Ideal.Quotient.eq.mp (he i j),rfl⟩).trans_lt hsmall
  exact (show g M = c from hc hm).trans (show g N = c from hc (mem_ball_self hδ)).symm

end QuadraticTwists.Hilbert.Hecke
