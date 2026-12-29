import HilbertGoodMellinShell
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.RingTheory.Coprime.Lemmas

/-! §24, lines 5427–5448. Each norm fibre contributes at most
the integral rank of the number field. This gives absolute convergence
and a nonzero incomplete Euler product on the open right half-plane
Re u > 1, independently of the exceptional set. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset IsDedekindDomain
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical
set_option maxHeartbeats 900000
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F

theorem good_norm_card (s : Finset P) (n : ℕ) (hn : 1 < n)
    (h : ∀ w ∈ s, Ideal.absNorm w.maximalIdeal.asIdeal = n) :
    s.card ≤ Module.finrank ℤ (𝓞 F) := by
  have hd : (∏ w ∈ s, w.maximalIdeal.asIdeal) ∣ Ideal.span {(n : 𝓞 F)} := by
    refine Finset.prod_dvd_of_coprime (fun w _ v _ hne => ?_) fun w hw => ?_
    · exact Ideal.isCoprime_of_isMaximal fun e =>
        hne (FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext e))
    · rw [Ideal.dvd_iff_le,← h w hw]
      exact Ideal.span_singleton_absNorm_le _
  have hp := map_dvd Ideal.absNorm hd
  have he : (n : 𝓞 F) = algebraMap ℤ (𝓞 F) (n : ℤ) := by simp
  rw [map_prod,prod_congr rfl h,prod_const,Ideal.absNorm_span_singleton,he,
    Algebra.norm_algebraMap_of_basis (Module.finBasis ℤ (𝓞 F)) (n:ℤ),Fintype.card_fin,Int.natAbs_pow,Int.natAbs_natCast] at hp
  exact (pow_le_pow_iff_right₀ hn).mp (Nat.le_of_dvd (by positivity) hp)

theorem good_norm_summable (σ : ℝ) (hs : 1 < σ) :
    Summable (fun w : P => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)^(-σ)) := by
  let q := fun w : P => Ideal.absNorm w.maximalIdeal.asIdeal
  let d := (Module.finrank ℤ (𝓞 F) : ℝ)
  have ht := (Real.summable_nat_rpow.mpr (show -σ < -1 by linarith)).mul_left d
  refine summable_of_sum_le (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun s =>
    le_trans ?_ (ht.sum_le_tsum (s.image q) (fun _ _ => by unfold d; positivity)))
  rw [← sum_fiberwise_of_maps_to (fun i => mem_image_of_mem q (s:=s) (a:=i))]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
  let t := s.filter (fun w => q w = q v)
  have he (w : P) (hw : w ∈ t) : Ideal.absNorm w.maximalIdeal.asIdeal = q v :=
    (mem_filter.mp hw).2
  have hc := good_norm_card t (q v) (one_lt_absNorm v.maximalIdeal) he
  rw [sum_congr (s₂:=t) rfl (g:=fun _ => (q v:ℝ)^(-σ)) (fun i hi => by rw [he i hi]),
    sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

theorem good_euler_bound (a b : ℂ) (r : ℝ) (ha : ‖a‖ = r) (hb : ‖b‖ = r) (hr : r ≤ 1/2) :
    (1-a)⁻¹ * (1-b)⁻¹ ≠ 0 ∧ ‖(1-a)⁻¹ * (1-b)⁻¹ - 1‖ ≤ 6*r := by
  have aux (z : ℂ) (hz : ‖z‖ = r) :
      1-z ≠ 0 ∧ ‖(1-z)⁻¹‖ ≤ 2 ∧ ‖(1-z)⁻¹ - 1‖ ≤ 2*r := by
    have h : 1/2 ≤ ‖1-z‖ := by
      have h := norm_sub_norm_le (1:ℂ) z
      rw [norm_one,hz] at h
      linarith
    have hn := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) h)
    have hi : ‖(1-z)⁻¹‖ ≤ 2 := by
      rw [norm_inv,inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hn)]
      linarith
    refine ⟨hn,hi,?_⟩
    rw [show (1-z)⁻¹ - 1 = (1-z)⁻¹ * z by field_simp,norm_mul,← hz]
    exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)
  obtain ⟨an,ai,ad⟩ := aux a ha
  obtain ⟨bn,_,bd⟩ := aux b hb
  refine ⟨mul_ne_zero (inv_ne_zero an) (inv_ne_zero bn),?_⟩
  rw [show (1-a)⁻¹ * (1-b)⁻¹ - 1 = (1-a)⁻¹ * ((1-b)⁻¹ - 1) + ((1-a)⁻¹ - 1) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  nlinarith [mul_le_mul_of_nonneg_right ai (norm_nonneg ((1-b)⁻¹ - 1))]

theorem good_euler_product (E : Finset P) (α : {w : P // w ∉ E} → ℂ)
    (ha : ∀ w, ‖α w‖ = 1) (u : ℂ) (hu : 1 < u.re) :
    let f := fun w : {w : P // w ∉ E} => goodEuler w.val (α w) (α w)⁻¹ u
    Summable (fun w => ‖f w - 1‖) ∧ ∃ z : ℂ, z ≠ 0 ∧ HasProd f z := by
  intro f
  let r := fun w : {w : P // w ∉ E} => (Ideal.absNorm w.val.maximalIdeal.asIdeal : ℝ)^(-u.re)
  have bound (w) : f w ≠ 0 ∧ ‖f w - 1‖ ≤ 6 * r w := by
    let q := (Ideal.absNorm w.val.maximalIdeal.asIdeal : ℝ)
    have hq : 2 ≤ q := by unfold q; exact_mod_cast (show 2 ≤ Ideal.absNorm w.val.maximalIdeal.asIdeal from one_lt_absNorm w.val.maximalIdeal)
    have hp : 0 < q := by linarith
    have ht : ‖(Ideal.absNorm w.val.maximalIdeal.asIdeal : ℂ)^(-u)‖ = r w := by
      rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hp,Complex.neg_re]
    apply good_euler_bound
    · rw [norm_mul,ha,one_mul,ht]
    · rw [norm_mul,norm_inv,ha,inv_one,one_mul,ht]
    · change q^(-u.re) ≤ 1/2
      refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ q)
        (by linarith : -u.re ≤ -1)).trans ?_
      rw [Real.rpow_neg hp.le,Real.rpow_one,one_div]
      exact inv_anti₀ (by norm_num) hq
  have hs : Summable (fun w => ‖f w - 1‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => (bound w).2)
      (((good_norm_summable (F:=F) u.re hu).subtype (fun w => w ∉ E)).mul_left 6)
  have hl := Complex.summable_log_one_add_of_summable hs.of_norm
  simp only [add_sub_cancel] at hl
  exact ⟨hs,_,Complex.exp_ne_zero _,Complex.hasProd_of_hasSum_log (fun w => (bound w).1) hl.hasSum⟩

end QuadraticTwists.Hilbert.Hecke
