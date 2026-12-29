import HilbertScalarLift
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Real Finset
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "O" => w.maximalIdeal.adicCompletionIntegers F
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
attribute [local instance] localMeas localBorel localProper hHaar pairSigma pairInv
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

theorem matrix_locus_open (r : ℕ) : IsOpen {M : M₂ | integralMatrix w M r} := by
  have hq : 0 < q := by exact_mod_cast (zero_lt_one.trans
    (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))
  have hd : Continuous (fun M : M₂ => M.det) := by
    simp only [Matrix.det_fin_two]
    fun_prop
  have he : {M : M₂ | integralMatrix w M r} =
      ⋃ t : K, (fun M : M₂ => t^2 * M.det) ⁻¹' Metric.sphere 0 (q^(-(r:ℝ))) ∩
        ⋂ i : Fin 2, ⋂ j : Fin 2, (fun M : M₂ => t * M i j) ⁻¹' Metric.closedBall 0 1 := by
    ext M
    simp [integralMatrix,Metric.mem_sphere,Metric.mem_closedBall,dist_zero_right,norm_mul,norm_pow]
  rw [he]
  refine isOpen_iUnion fun t => IsOpen.inter
    ((IsUltrametricDist.isOpen_sphere _ (Real.rpow_pos_of_pos hq _).ne').preimage
      (continuous_const.mul hd)) ?_
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).preimage (by fun_prop)

theorem matrix_exponent (M : M₂) (hM : M.det ≠ 0) : ∃ r, integralMatrix w M r := by
  obtain ⟨a,_,ha⟩ := exists_max_image (univ : Finset (Fin 2 × Fin 2))
    (fun z => ‖M z.1 z.2‖) univ_nonempty
  let t := (M a.1 a.2)⁻¹
  have hn : M a.1 a.2 ≠ 0 := by
    intro h
    have he : M = 0 := by
      ext i j
      exact norm_le_zero_iff.mp (by simpa [h] using ha (i,j) (mem_univ _))
    exact hM (by rw [he]; simp)
  have hb (i j) : ‖t * M i j‖ ≤ 1 := by
    unfold t; rw [norm_mul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hn),mul_one]
    exact ha (i,j) (mem_univ _)
  have hh (i j) : t * M i j ∈ O := (completion_le _ _).mp (hb i j)
  have hd : (t • M).det ∈ O := by
    rw [Matrix.det_fin_two]
    exact sub_mem (mul_mem (hh 0 0) (hh 1 1)) (mul_mem (hh 0 1) (hh 1 0))
  obtain ⟨r,hr⟩ := integral_order w _ ((completion_le _ _).mpr hd)
    (by rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hn)) hM)
  rw [Matrix.det_smul,norm_mul,norm_pow,Fintype.card_fin] at hr
  exact ⟨r,t,hr,hb⟩

theorem compact_cover (C : Set M₂) (hc : IsCompact C) (hn : ∀ M ∈ C, M.det ≠ 0) :
    ∃ l : Finset ℕ, ∀ M : M₂, (∃ s : K, s • M ∈ C) → ∃ i ∈ l, integralMatrix w M i := by
  obtain ⟨l,hl⟩ := hc.elim_finite_subcover (fun r => {M | integralMatrix w M r})
    (matrix_locus_open w) (fun M h => Set.mem_iUnion.mpr (matrix_exponent w M (hn M h)))
  refine ⟨l,?_⟩
  rintro M ⟨s,hs⟩
  obtain ⟨i,hi,ht⟩ := Set.mem_iUnion₂.mp (hl hs)
  obtain ⟨t,he,hb⟩ := ht
  rw [Matrix.det_smul,norm_mul,norm_pow,Fintype.card_fin] at he
  exact ⟨i,hi,t*s,by rw [norm_mul,mul_pow,mul_assoc,he],fun j k => by rw [mul_assoc]; exact hb j k⟩

end QuadraticTwists.Hilbert.Hecke
