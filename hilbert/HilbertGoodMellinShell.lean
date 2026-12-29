import HilbertAdjointSphericalVector
import HilbertTTSphericalMass
import HilbertMellinGood

/-! §§24–25. The unramified Mellin integral for Re u > 0 with
multiplicative unit mass one. The two geometric series allow
repeated Satake parameters. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Multiplicative
open NumberField.RingOfIntegers.HeightOneSpectrum
attribute [local instance] localMeas localBorel localProper
set_option maxHeartbeats 1000000

theorem good_satake_series (α : ℂˣ) (ha : ‖(α:ℂ)‖ = 1) (t : ℂ) (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ => satakeSum α (α:ℂ)⁻¹ n * t^n)
      ((1 - (α:ℂ)*t)⁻¹ * (1 - (α:ℂ)⁻¹*t)⁻¹) := by
  have a := hasSum_geometric_of_norm_lt_one (show ‖(α:ℂ)*t‖ < 1 by simpa [norm_mul,ha])
  have b := hasSum_geometric_of_norm_lt_one (show ‖(α:ℂ)⁻¹*t‖ < 1 by simpa [norm_mul,ha])
  have h := hasSum_sum_range_mul_of_summable_norm b.summable.norm a.summable.norm
  rw [b.tsum_eq,a.tsum_eq,mul_comm (1 - (α:ℂ)⁻¹*t)⁻¹] at h
  refine h.congr_fun fun n => ?_
  rw [satakeSum,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [mul_pow,mul_pow]
  have e : t^n = t^j * t^(n-j) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [e]
  ring

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "v₀" => (Valued.v : Valuation K ℤₘ₀)

theorem good_mellin_scale (u : ℂ) (n : ℕ) :
    (shellWeight w n : ℂ) * (↑(q ^ (-(n:ℝ))) : ℂ) ^ (u - 1/2) =
      ((q:ℂ) ^ (-u)) ^ n := by
  have hp : 1 < q := by exact_mod_cast one_lt_absNorm w.maximalIdeal
  have hq : 0 < q := zero_lt_one.trans hp
  rw [shellWeight,Complex.ofReal_cpow hq.le,← Complex.cpow_mul_ofReal_nonneg hq.le,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hq.ne'),← Complex.cpow_mul_nat]
  push_cast
  congr 1
  ring

theorem good_mellin_shell (W : LocalPGL K → ℂ) (α : ℂˣ) (ha : ‖(α:ℂ)‖ = 1)
    (ν : Measure Kˣ) [ν.IsHaarMeasure] (mass : ν (Units.val ⁻¹' unitShell w) = 1)
    (hneg : ∀ i : ℤ, i < 0 → ∀ y ∈ ttLayer v₀ i, W (shiftAt w (y:K) y.ne_zero) = 0)
    (hpos : ∀ n : ℕ, ∀ y ∈ ttLayer v₀ n,
      W (shiftAt w (y:K) y.ne_zero) = sphericalWhittaker w α n)
    (u : ℂ) (hu : 0 < u.re) :
    Integrable (fun y : Kˣ => W (shiftAt w (y:K) y.ne_zero) * (‖(y:K)‖ : ℂ) ^ (u-1/2)) ν ∧
    goodMellin w W (ν.map Units.val) (u-1/2) = goodEuler w α (α:ℂ)⁻¹ u := by
  letI : BorelSpace Kˣ := by
    constructor
    change MeasurableSpace.comap Units.val (localMeas _) = borel Kˣ
    rw [BorelSpace.measurable_eq (α := K), ← borel_comap,
      ← (Units.isEmbedding_val₀ (G₀ := K)).isInducing.eq_induced]
  letI : SecondCountableTopology Kˣ := Units.isEmbedding_val₀.secondCountableTopology
  letI : (v₀).IsDiscrete := by
    obtain ⟨p,hp'⟩ := completion_generator w.maximalIdeal
    exact ⟨⟨p,hp'⟩⟩
  have he : ttLayer v₀ 0 = Units.val ⁻¹' unitShell w := by
    ext a
    change Valued.v (a:K) = ttVal 0 ↔ ‖(a:K)‖ = 1
    rw [show ttVal 0 = 1 by simp [ttVal],le_antisymm_iff,le_antisymm_iff (a := ‖(a:K)‖),
      ← not_lt (a := Valued.v (a:K)),← not_lt (a := ‖(a:K)‖),completion_lt w.maximalIdeal,completion_le w.maximalIdeal]
  have hm : MeasurableSet (ttLayer v₀ 0) := by
    rw [he]
    exact (isClosed_eq continuous_norm continuous_const).measurableSet.preimage
      Units.continuous_val.measurable
  have hμ : ν (ttLayer v₀ 0) = 1 := he.symm ▸ mass
  let t := (q:ℂ)^(-u)
  have hp : 1 < q := by exact_mod_cast one_lt_absNorm w.maximalIdeal
  have ht : ‖t‖ < 1 := by
    rw [show t = _ from rfl,Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hp),Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp (neg_neg_of_pos hu)
  let a := fun n : ℕ => satakeSum α (α:ℂ)⁻¹ n * t^n
  have hs := good_satake_series α ha t ht
  let f := fun y : Kˣ => W (shiftAt w (y:K) y.ne_zero) * (‖(y:K)‖ : ℂ) ^ (u-1/2)
  let S := fun n : ℕ => ttLayer v₀ n
  have m (n : ℕ) : MeasurableSet (S n) := (tt_layer_mass v₀ ν hm hμ n).1
  have d : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro y hi hj
    exact hij (Int.ofNat_inj.mp ((ttVal_eq i j).mp (Eq.trans (Eq.symm hi) hj)))
  have c (n : ℕ) : Set.EqOn f (fun _ => a n) (S n) := by
    intro y hy
    unfold f a t
    rw [hpos n y hy,(tt_norm_val w _ n).mpr hy,sphericalWhittaker,satake_laurent _ α.ne_zero,
      mul_comm (shellWeight w n : ℂ),mul_assoc,good_mellin_scale]
  have hi (n : ℕ) : IntegrableOn f (S n) ν := by
    rw [integrableOn_congr_fun (c n) (m n),integrableOn_const]
    simp [S,(tt_layer_mass v₀ ν hm hμ n).2]
  have hI (n : ℕ) : (∫ y in S n, f y ∂ν) = a n := by
    rw [setIntegral_congr_fun (m n) (c n),setIntegral_const,measureReal_def]
    simp [S,(tt_layer_mass v₀ ν hm hμ n).2]
  have hnrm (n : ℕ) : (∫ y in S n, ‖f y‖ ∂ν) = ‖a n‖ := by
    rw [setIntegral_congr_fun (m n) (g := fun _ => ‖a n‖)
      (fun y hy => congrArg norm (c n hy)),setIntegral_const,measureReal_def]
    simp [S,(tt_layer_mass v₀ ν hm hμ n).2]
  have hU := integrableOn_iUnion_of_summable_integral_norm hi (by
    simp_rw [hnrm]
    exact hs.summable.norm)
  have hF : (⋃ n, S n).indicator f = f := by
    funext y
    by_cases hy : y ∈ ⋃ n, S n
    · exact Set.indicator_of_mem hy _
    rw [Set.indicator_of_not_mem hy]
    obtain ⟨i,hi'⟩ := tt_layer_cover v₀ y
    have hn : i < 0 := by
      by_contra! h
      exact hy (Set.mem_iUnion.mpr ⟨i.toNat,by unfold S; rw [Int.toNat_of_nonneg h]; exact hi'⟩)
    simp [f,hneg i hn y hi']
  have hM := MeasurableSet.iUnion m
  have hT := (hasSum_integral_iUnion m d hU).tsum_eq
  simp_rw [hI] at hT
  rw [← integral_indicator hM,hF] at hT
  have hInt := hU.integrable_indicator hM
  rw [hF] at hInt
  refine ⟨hInt,?_⟩
  have emb := (IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).measurableEmbedding
  rw [goodMellin,emb.integral_map]
  simp only [dif_pos (Units.ne_zero _)]
  refine hT.symm.trans ?_
  simpa only [a,t,goodEuler,Complex.ofReal_natCast] using hs.tsum_eq

end QuadraticTwists.Hilbert.Hecke
