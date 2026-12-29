import HilbertSignedDiagonal

/-! §§23–25. One residue step for balls of any attained radius in a
finite completion, by disjoint translates indexed by the residue ring. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory IsLocalRing Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "O" => w.maximalIdeal.adicCompletionIntegers F
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "R" => O ⧸ maximalIdeal O
local notation "π" => Ideal.Quotient.mk (maximalIdeal O)
local notation "μv" => localHaar w.maximalIdeal
attribute [local instance] localMeas localBorel localProper hHaar

theorem norm_residue (x : K) : ‖x‖ < 1 ↔ ‖x‖ ≤ q⁻¹ := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  constructor
  · intro hx
    by_cases he : x = 0
    · rw [he,norm_zero]; exact inv_nonneg.mpr (zero_le_one.trans hq.le)
    obtain ⟨i,hi⟩ := integral_order w x hx.le he
    have hn : i ≠ 0 := by
      intro e
      simp [hi,e] at hx
    rw [hi,Real.rpow_neg (zero_le_one.trans hq.le),Real.rpow_natCast]
    exact one_div_le_one_div_of_le (zero_lt_one.trans hq) (le_self_pow₀ hq.le hn) |>
      (fun h => by simpa using h)
  exact fun h => h.trans_lt (inv_lt_one_of_one_lt₀ hq)

theorem residue_equal (x y : O) : π x = π y ↔ ‖(x:K) - (y:K)‖ ≤ q⁻¹ := by
  rw [Ideal.Quotient.eq,← norm_residue,completion_lt]
  exact Valuation.mem_maximalIdeal_iff K Valued.v

theorem residue_tile (a : K) (ha : a ≠ 0) (x : K) (y : O) :
    ‖x - a*(y:K)‖ ≤ ‖a‖ * q⁻¹ ↔ ∃ z : O, (z:K) = x/a ∧ π z = π y := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  rw [show x - a*(y:K) = a*(x/a - (y:K)) by field_simp, norm_mul,
    mul_le_mul_left (norm_pos_iff.mpr ha)]
  constructor
  · intro hx
    have hz : ‖x/a‖ ≤ 1 := by
      have h := (IsUltrametricDist.norm_add_le_max (x/a - (y:K)) (y:K)).trans
        (max_le (hx.trans (inv_lt_one_of_one_lt₀ hq).le) ((completion_le _ _).mpr y.property))
      rwa [sub_add_cancel] at h
    exact ⟨⟨x/a,(completion_le _ _).mp hz⟩,rfl,(residue_equal w _ y).mpr hx⟩
  rintro ⟨z,hz,he⟩
  rw [← hz]
  exact (residue_equal w z y).mp he

set_option maxHeartbeats 1200000 in
theorem residue_volume (a : K) (ha : a ≠ 0) :
    (μv).real (Metric.closedBall (0:K) ‖a‖) =
      q * (μv).real (Metric.closedBall (0:K) (‖a‖ * q⁻¹)) := by
  have hq : 1 < Ideal.absNorm w.maximalIdeal.asIdeal :=
    NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  haveI : Finite R := Nat.finite_of_card_ne_zero (by
    rw [completion_card]
    exact (zero_lt_one.trans hq).ne')
  letI := Fintype.ofFinite R
  have hc : Fintype.card R = Ideal.absNorm w.maximalIdeal.asIdeal :=
    Nat.card_eq_fintype_card.symm.trans (completion_card w.maximalIdeal)
  choose lift hl using (show Function.Surjective π from Ideal.Quotient.mk_surjective)
  let B := Metric.closedBall (0:K) (‖a‖ * q⁻¹)
  let A := fun i : R => (fun x : K => x + -(a*(lift i:K))) ⁻¹' B
  have hm (i) : MeasurableSet (A i) :=
    (measurable_add_const _) Metric.isClosed_closedBall.measurableSet
  have he (i) : μv (A i) = μv B := measure_preimage_add_right _ _ _
  have hmem (x : K) (i : R) :
      x ∈ A i ↔ ∃ z : O, (z:K) = x/a ∧ π z = i := by
    change x + -(a*(lift i:K)) ∈ Metric.closedBall (0:K) (‖a‖ * q⁻¹) ↔ _
    rw [← sub_eq_add_neg,Metric.mem_closedBall,dist_zero_right,residue_tile w a ha,hl]
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,hu,eu⟩ := (hmem x i).mp hx
    obtain ⟨v,hv,ev⟩ := (hmem x j).mp hy
    exact hij (eu.symm.trans ((congrArg π (Subtype.ext (hu.trans hv.symm))).trans ev))
  have hu : Metric.closedBall (0:K) ‖a‖ = ⋃ i, A i := by
    ext x
    have hb : ‖x‖ ≤ ‖a‖ ↔ x/a ∈ O := by
      rw [← show ‖x/a‖ ≤ 1 ↔ x/a ∈ O from completion_le _ _,norm_div,
        div_le_iff₀ (norm_pos_iff.mpr ha),one_mul]
    rw [Metric.mem_closedBall,dist_zero_right,hb,Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨_,(hmem _ _).mpr ⟨⟨x/a,h⟩,rfl,rfl⟩⟩
    rintro ⟨i,hi⟩
    obtain ⟨u,hx,_⟩ := (hmem x i).mp hi
    rw [← hx]
    exact u.property
  have hf : μv B ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  rw [hu,measureReal_iUnion_fintype hd hm (fun i => by rw [he]; exact hf)]
  simp only [measureReal_def,he,sum_const,card_univ,hc,nsmul_eq_mul]
  rfl

end QuadraticTwists.Hilbert.Hecke
