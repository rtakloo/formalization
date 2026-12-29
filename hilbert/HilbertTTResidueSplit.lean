import HilbertTTExceptionalMass

/-! §27, v1 lines 6142–6146. On fixed valuation strata write the two
coordinates as d*u and e*v. Use two independent reductions modulo the
same power of the maximal ideal, keeping the absolute value of their
sum fixed. The scales need not be powers of a chosen uniformizer. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsLocalRing MeasureTheory WithZeroMulInt
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped QuotientGroup
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "O" => w.maximalIdeal.adicCompletionIntegers F
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
attribute [local instance] localMeas localBorel localProper
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

theorem tt_residue_card (n : ℕ) :
    Nat.card (O ⧸ (maximalIdeal O)^n) = (Ideal.absNorm w.maximalIdeal.asIdeal)^n := by
  letI := completion_dvr w.maximalIdeal
  obtain ⟨p,hp⟩ := completion_generator w.maximalIdeal
  have hir := completion_prime w.maximalIdeal p hp
  have hn : maximalIdeal O ≠ ⊥ := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer p).mp hir]
    exact mt Ideal.span_singleton_eq_bot.mp hir.ne_zero
  rw [← Submodule.cardQuot_apply,cardQuot_pow_of_prime hn,
    Submodule.cardQuot_apply,completion_card]

theorem tt_coordinate_norms (s z y : K) (hy : y ≠ 0) (hs : s ≠ 1) (h : s = -z/y) :
    ‖s/(1-s)‖ = ‖z‖ / ‖z+y‖ ∧ ‖1+s/(1-s)‖ = ‖y‖ / ‖z+y‖ := by
  have h1 : 1-s = (z+y)/y := by rw [h]; field_simp; ring
  have h2 : 1+s/(1-s) = (1-s)⁻¹ := by
    have := sub_ne_zero.mpr hs.symm
    field_simp
  rw [h2,h1,h,div_div_div_cancel_right₀ hy,inv_div,norm_div,norm_neg,norm_div]
  exact ⟨rfl,rfl⟩

theorem tt_ratio_precision (n : ℕ) (d e : K) (hd : d ≠ 0) (he : e ≠ 0)
    (u v a b : O) (hu : ‖(u:K)‖ = 1) (hb : ‖(b:K)‖ = 1)
    (hv : ‖(v:K)‖ = 1)
    (h1 : Ideal.Quotient.mk ((maximalIdeal O)^n) u = Ideal.Quotient.mk ((maximalIdeal O)^n) a)
    (h2 : Ideal.Quotient.mk ((maximalIdeal O)^n) v = Ideal.Quotient.mk ((maximalIdeal O)^n) b) :
    ‖1 - (-(d*(a:K))/(e*(b:K))) / (-(d*(u:K))/(e*(v:K)))‖ ≤ (q^n)⁻¹ := by
  have hz : (u:K) ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
  have hy : (v:K) ≠ 0 := norm_ne_zero_iff.mp (hv.symm ▸ one_ne_zero)
  have hx : (b:K) ≠ 0 := norm_ne_zero_iff.mp (hb.symm ▸ one_ne_zero)
  have h : Ideal.Quotient.mk ((maximalIdeal O)^n) (u*b) =
      Ideal.Quotient.mk ((maximalIdeal O)^n) (a*v) := by rw [map_mul,map_mul,h1,h2]
  have eq : 1 - (-(d*(a:K))/(e*(b:K))) / (-(d*(u:K))/(e*(v:K))) =
      ((u:K)*b-(a:K)*v)/((u:K)*b) := by field_simp; ring
  rw [eq,norm_div,norm_mul,hu,hb,one_mul,div_one]
  exact (level_congruence w n _).mpr ⟨_,Ideal.Quotient.eq.mp h,rfl⟩

theorem tt_residue_split (f : ProjectiveAt w → ℂ) (hf : IsLocallyConstant f)
    (hc : HasCompactSupport f) :
    ∃ n : ℕ, 0 < n ∧ Finite (O ⧸ (maximalIdeal O)^n) ∧
    ∀ (ν : Measure Kˣ) [ν.IsHaarMeasure], ν (Units.val ⁻¹' unitShell w) = 1 →
    ∀ (d e : K) (_hd : d ≠ 0) (_he : e ≠ 0) (u v a b : O),
      ‖(u:K)‖ = 1 → ‖(v:K)‖ = 1 → ‖(a:K)‖ = 1 → ‖(b:K)‖ = 1 →
      ‖d*(u:K)+e*(v:K)‖ = ‖d*(a:K)+e*(b:K)‖ →
      Ideal.Quotient.mk ((maximalIdeal O)^n) u = Ideal.Quotient.mk ((maximalIdeal O)^n) a →
      Ideal.Quotient.mk ((maximalIdeal O)^n) v = Ideal.Quotient.mk ((maximalIdeal O)^n) b →
      ∀ (s t : K) (hs : s ≠ 1) (ht : t ≠ 1),
      s = -(d*(u:K))/(e*(v:K)) → t = -(d*(a:K))/(e*(b:K)) →
      Integrable (ttRegularValue w f s hs) (ν.prod ν) ∧
      Integrable (ttRegularValue w f t ht) (ν.prod ν) ∧
      (∫ p, ttRegularValue w f s hs p ∂ν.prod ν) =
        ∫ p, ttRegularValue w f t ht p ∂ν.prod ν := by
  obtain ⟨n,hn,hp⟩ := tt_integral_precision w f hf hc
  have hq : 1 < Ideal.absNorm w.maximalIdeal.asIdeal := one_lt_absNorm w.maximalIdeal
  refine ⟨n,hn,Nat.finite_of_card_ne_zero (by rw [tt_residue_card]; exact pow_ne_zero _ (by omega)),?_⟩
  intro ν hν mass d e hd he u v a b hu hv ha hb hsum h1 h2 s t hs ht hst htt
  have hy : e*(v:K) ≠ 0 := mul_ne_zero he (norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero))
  have hx : e*(b:K) ≠ 0 := mul_ne_zero he (norm_ne_zero_iff.mp (by rw [hb]; exact one_ne_zero))
  have hs0 : s ≠ 0 := by
    rw [hst]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hd
      (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)))) hy
  obtain ⟨hA,hB⟩ := tt_coordinate_norms w _ _ _ hy hs hst
  obtain ⟨hA',hB'⟩ := tt_coordinate_norms w _ _ _ hx ht htt
  have val (x y : K) (h : ‖x‖ = ‖y‖) : Valued.v x = Valued.v y :=
    (toNNReal_strictMono (one_lt_absNorm_nnreal w.maximalIdeal)).injective (NNReal.coe_injective h)
  have hU := val (t/(1-t)) (s/(1-s)) (by rw [hA',hA,hsum,norm_mul,norm_mul,ha,hu])
  have hV := val (1+t/(1-t)) (1+s/(1-s)) (by rw [hB',hB,hsum,norm_mul,norm_mul,hb,hv])
  have hdn := sub_ne_zero.mpr hs.symm
  have hunit (x : K) (h : x ≠ 0) : ∃ i, Valued.v x = ttVal i :=
    tt_layer_cover Valued.v (Units.mk0 x h)
  obtain ⟨A,hord⟩ := hunit _ (div_ne_zero hs0 hdn)
  obtain ⟨B,hord'⟩ := hunit (1+s/(1-s)) (by
    rw [show 1+s/(1-s) = (1-s)⁻¹ by field_simp]
    exact inv_ne_zero hdn)
  obtain ⟨_,_,_,hm⟩ := tt_exceptional_mass w f hf.continuous hc
  have hi := (hm ν mass s hs A B hord hord').1
  have hr : ‖1-t/s‖ ≤ (q^n)⁻¹ := by
    rw [hst,htt]
    exact tt_ratio_precision w n d e hd he u v a b hu hb hv h1 h2
  obtain ⟨hi',heq⟩ := hp s t hs0 hs ht A B hord hord' (hU.trans hord) (hV.trans hord') hr ν
  exact ⟨hi,hi'.mp hi,heq⟩

end QuadraticTwists.Hilbert.Hecke
