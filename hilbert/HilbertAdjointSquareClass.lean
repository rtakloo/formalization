import HilbertAdjointLiftFiber
import HilbertLocalHaar
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Algebra.Order.Archimedean.Basic

/-! §29, v1 lines 6850–6853: "At the remaining places the local square
class groups are finite". This is the hypothesis `sq` of
`adjoint_twist_list` and `adjoint_lift_fiber`. In a complete ultrametric
field every 1+4x with ‖x‖ < 1 is a square, by the contraction
z ↦ x − z² (also at dyadic places). Compactness of the annulus
1 ≤ ‖y‖ ≤ ‖p‖⁻² then gives finitely many classes modulo squares. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Classical

/-- The subgroup of squares of the unit group. -/
def adjointSquares (K : Type) [Field K] : Subgroup Kˣ := (powMonoidHom 2 : Kˣ →* Kˣ).range

theorem adjoint_unit_square {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (x : K) (hx : ‖x‖ < 1) : ∃ z : K, ‖z‖ ≤ ‖x‖ ∧ 1 + 4 * x = (1 + 2 * z) ^ 2 := by
  let f : K → K := fun z => x - z ^ 2
  let s : Set K := Metric.closedBall (0:K) ‖x‖
  have hs : Set.MapsTo f s s := by
    intro z hz
    have hz' : ‖z‖ ≤ ‖x‖ := mem_closedBall_zero_iff.mp hz
    apply mem_closedBall_zero_iff.mpr
    have h2 : ‖z ^ 2‖ ≤ ‖x‖ := by
      rw [norm_pow,sq]
      exact (mul_le_mul hz' (hz'.trans hx.le) (norm_nonneg _) (norm_nonneg _)).trans_eq
        (mul_one _)
    change ‖x - z ^ 2‖ ≤ ‖x‖
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl (by rwa [norm_neg]))
  have hf : ContractingWith ‖x‖₊ (hs.restrict f s s) := by
    refine ⟨?_,LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    · rw [← NNReal.coe_lt_coe,coe_nnnorm,NNReal.coe_one]
      exact hx
    have ha : ‖a.val‖ ≤ ‖x‖ := mem_closedBall_zero_iff.mp a.property
    have hb : ‖b.val‖ ≤ ‖x‖ := mem_closedBall_zero_iff.mp b.property
    have e : f a.val - f b.val = (b.val + a.val) * (b.val - a.val) := by
      simp only [f]
      ring
    change dist (f a.val) (f b.val) ≤ ‖x‖ * dist a.val b.val
    rw [dist_eq_norm,dist_eq_norm,e,norm_mul,norm_sub_rev b.val a.val]
    exact mul_le_mul_of_nonneg_right
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb ha)) (norm_nonneg _)
  obtain ⟨z,hz,hfix,_⟩ := hf.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hs
    (x := 0) (Metric.mem_closedBall_self (norm_nonneg _)) (edist_ne_top _ _)
  have h : x - z ^ 2 = z := hfix
  exact ⟨z,mem_closedBall_zero_iff.mp hz,by linear_combination 4 * h⟩

theorem adjoint_square_quotient {K : Type} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [ProperSpace K] (p : K) (hp0 : p ≠ 0) (hp : ‖p‖ < 1) (h4 : (4:K) ≠ 0) :
    ∃ (R : Type) (_ : CommGroup R) (_ : Fintype R) (π : Kˣ →* R),
      Function.Surjective π ∧ ∀ x, π x = 1 → ∃ y, x = y ^ 2 := by
  have hpp : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  let ρ : ℝ := (‖p‖⁻¹) ^ 2
  have hρ : 1 < ρ := one_lt_pow₀ ((one_lt_inv₀ hpp).mpr hp) two_ne_zero
  have hpρ : ‖p‖ ^ 2 * ρ = 1 := by
    change ‖p‖ ^ 2 * (‖p‖⁻¹) ^ 2 = 1
    rw [inv_pow]
    exact mul_inv_cancel₀ (pow_ne_zero 2 hpp.ne')
  let A : Set K := Metric.closedBall 0 ρ ∩ {y | 1 ≤ ‖y‖}
  have hA : IsCompact A :=
    (isCompact_closedBall 0 ρ).inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨t,hts,htf,hcov⟩ := hA.finite_cover_balls (norm_pos_iff.mpr h4)
  let g : t → Kˣ ⧸ adjointSquares K := fun c =>
    if h : c.val = 0 then 1 else QuotientGroup.mk (Units.mk0 c.val h)
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨n,hn1,hn2⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr x.ne_zero) hρ
    let Q : Kˣ := (Units.mk0 p hp0) ^ n
    let m : ℝ := (‖p‖ ^ n) ^ 2
    have hm : 0 ≤ m := sq_nonneg _
    have key : m * ρ ^ n = 1 := by
      change (‖p‖ ^ n) ^ 2 * ρ ^ n = 1
      rw [← zpow_natCast (‖p‖ ^ n) 2,← zpow_mul,mul_comm n,zpow_mul,zpow_natCast,← mul_zpow,
        hpρ,one_zpow]
    have nx : ‖((x * Q ^ 2 : Kˣ) : K)‖ = ‖(x:K)‖ * m := by
      simp only [Q,m,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_zpow_eq_zpow_val,
        Units.val_mk0,norm_mul,norm_pow,norm_zpow]
    have h1 : 1 ≤ ‖(x:K)‖ * m :=
      (by rw [mul_comm,key] : (1:ℝ) = ρ ^ n * m).trans_le (mul_le_mul_of_nonneg_right hn1 hm)
    have h2 : ‖(x:K)‖ * m ≤ ρ := by
      refine (mul_le_mul_of_nonneg_right hn2.le hm).trans_eq ?_
      rw [zpow_add_one₀ (zero_lt_one.trans hρ).ne',mul_right_comm,mul_comm (ρ ^ n),key,one_mul]
    have hxA : ((x * Q ^ 2 : Kˣ) : K) ∈ A :=
      ⟨mem_closedBall_zero_iff.mpr (nx.trans_le h2),(h1.trans_eq nx.symm : (1:ℝ) ≤ _)⟩
    obtain ⟨c,hc,hball⟩ := Set.mem_iUnion₂.mp (hcov hxA)
    have hc1 : 1 ≤ ‖c‖ := (hts hc).2
    have hc0 : c ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hc1)
    have h4c : (4:K) * c ≠ 0 := mul_ne_zero h4 hc0
    have hd : ‖((x * Q ^ 2 : Kˣ) : K) - c‖ < ‖(4:K)‖ := by
      rwa [Metric.mem_ball,dist_eq_norm] at hball
    have hv : ‖(((x * Q ^ 2 : Kˣ) : K) - c) * (4 * c)⁻¹‖ < 1 := by
      rw [norm_mul,norm_inv,norm_mul,← div_eq_mul_inv,
        div_lt_one (mul_pos (norm_pos_iff.mpr h4) (zero_lt_one.trans_le hc1))]
      exact hd.trans_le (le_mul_of_one_le_right (norm_nonneg _) hc1)
    obtain ⟨z,_,hz⟩ := adjoint_unit_square _ hv
    have hI := mul_inv_cancel₀ h4c
    have hsq : ((x * Q ^ 2 : Kˣ) : K) = c * (1 + 2 * z) ^ 2 := by
      rw [← hz]
      linear_combination (-(((x * Q ^ 2 : Kˣ) : K) - c)) * hI
    have hy : 1 + 2 * z ≠ 0 := by
      intro h0
      rw [h0] at hsq
      exact (x * Q ^ 2).ne_zero (hsq.trans (by ring))
    have hu : x * Q ^ 2 = Units.mk0 c hc0 * (Units.mk0 (1 + 2 * z) hy) ^ 2 := by
      apply Units.ext
      rw [hsq]
      simp only [Units.val_mul,Units.val_pow_eq_pow_val,Units.val_mk0]
    refine ⟨⟨c,hc⟩,?_⟩
    change (if h : c = 0 then 1 else QuotientGroup.mk (Units.mk0 c h)) = _
    rw [dif_neg hc0]
    apply QuotientGroup.eq.mpr
    refine MonoidHom.mem_range.mpr ⟨Units.mk0 (1 + 2 * z) hy * Q⁻¹,?_⟩
    rw [powMonoidHom_apply,eq_inv_mul_iff_mul_eq,mul_pow,inv_pow,← mul_assoc,← hu,
      mul_inv_cancel_right]
  haveI : Finite t := htf.to_subtype
  haveI : Finite (Kˣ ⧸ adjointSquares K) := Finite.of_surjective g hg
  refine ⟨Kˣ ⧸ adjointSquares K,inferInstance,Fintype.ofFinite _,
    QuotientGroup.mk' (adjointSquares K),QuotientGroup.mk'_surjective _,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := MonoidHom.mem_range.mp ((QuotientGroup.eq_one_iff x).mp hx)
  exact ⟨y,hy.symm⟩

/-- Finiteness of the square class group of every finite completion, in
the form required by `adjoint_twist_list` and `adjoint_lift_fiber`. -/
theorem adjoint_local_square_classes {F : Type} [Field F] [NumberField F] (w : FinitePlace F) :
    ∃ (R : Type) (_ : CommGroup R) (_ : Fintype R) (π : (fieldAt w)ˣ →* R),
      Function.Surjective π ∧ ∀ x, π x = 1 → ∃ y, x = y ^ 2 := by
  haveI := completion_proper w.maximalIdeal
  obtain ⟨p,hp⟩ := completion_generator w.maximalIdeal
  have hn := prime_norm w.maximalIdeal p hp
  have hq : (1:ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hlt : ‖(p : fieldAt w)‖ < 1 := by
    rw [hn]
    exact inv_lt_one_of_one_lt₀ hq
  have hp0 : (p : fieldAt w) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hn]
    exact inv_pos.mpr (zero_lt_one.trans hq)
  have h4 : (4 : fieldAt w) ≠ 0 := by
    intro h
    apply (show (4:F) ≠ 0 by norm_num)
    apply (algebraMap F (fieldAt w)).injective
    rw [map_ofNat,h,map_zero]
  exact adjoint_square_quotient (p : fieldAt w) hp0 hlt h4

/-- The simultaneous conductor depth of all quadratic characters of a
finite completion, with no remaining square-class hypothesis. -/
theorem adjoint_local_quadratic_depth {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (cond : ((fieldAt w)ˣ →* ℂˣ) → ℕ) :
    ∃ m : ℕ, ∀ ν : (fieldAt w)ˣ →* ℂˣ, (∀ x, ν x ^ 2 = 1) → cond ν ≤ m := by
  obtain ⟨R,gr,fr,π,hp,hs⟩ := adjoint_local_square_classes w
  exact adjoint_square_class_depth π hp hs cond

end QuadraticTwists.Hilbert.Hecke
