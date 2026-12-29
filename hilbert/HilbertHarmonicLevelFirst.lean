import HilbertHarmonicLevelClear
import HilbertHarmonicAxisLevelU

/-! §30, lines 7022–7025. At any nonzero rational level, a nonzero
holomorphic vector satisfying either the T or the U eigenrelation at
each prime has nonzero first Fourier coefficient. In particular U need
not act by zero at an original level prime. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Complex Filter Function.Periodic
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

theorem harmonic_mixed_first {f : ℂ → ℂ}
    (per : Function.Periodic f 1) (hol : DifferentiableOn ℂ f {z | 0 < z.im})
    (hz : ZeroAtFilter (Filter.comap Complex.im Filter.atTop) f)
    (ev : ∃ z : ℂ, 0 < z.im ∧ f z ≠ 0)
    (law : ∀ p : ℕ, p.Prime → ∃ d e : ℂ, harmonicTranslateLaw f p d e) :
    harmonicAxisPositive f 1 ≠ 0 := by
  intro h
  have hall (m : ℕ) (hm : 0 < m) : harmonicAxisPositive f m = 0 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases he : m = 1
      · exact he.symm ▸ h
      obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd he
      have hk : 0 < k := Nat.pos_of_mul_pos_left hm
      have lt : k < p*k := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hk
      obtain ⟨d,e,hl⟩ := law p hp
      have hs := harmonic_translate_equation f per hol hz p hp.pos d e hl k hk
      rw [ih k lt hk,mul_zero] at hs
      by_cases hd : p ∣ k
      · rw [if_pos hd,ih _ (lt_of_le_of_lt (Nat.div_le_self k p) lt)
          (Nat.div_pos (Nat.le_of_dvd hk hd) hp.pos),mul_zero,add_zero] at hs
        exact hs
      rw [if_neg hd,mul_zero,add_zero] at hs
      exact hs
  have hzero (m : ℕ) : harmonicTaylor f m = 0 := by
    cases m with
    | zero => simp [harmonicTaylor,cuspFunction_zero_of_zero_at_inf one_pos hz]
    | succ i => exact (harmonic_taylor_positive f (Nat.succ_pos i)).trans (hall _ (Nat.succ_pos i))
  obtain ⟨z,hz',hne⟩ := ev
  have hs := harmonic_taylor_expansion f per hol hz z hz'
  simp only [hzero,zero_mul] at hs
  exact hne (hs.unique hasSum_zero)

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  finitePGLHaar_isHaar
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))

variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "Q" => TraceQuotient ℚ
variable (n : ℕ) (N : Ideal (𝓞 ℚ)) (hn : N ≠ 0)
    (v : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) N) (hv : v ≠ 0)
    (φ : Q → ℂ) (hc : Continuous φ)
    (rep : ⇑v.val =ᵐ[traceVolume (finitePGLHaar ℚ) ν] φ)

include hn hv hc rep

theorem harmonic_level_raw_eval :
    ∃ z : ℂ, 0 < z.im ∧ φ (q (harmonicRealLift (z-Complex.I))) ≠ 0 := by
  obtain ⟨z,hz,he⟩ := harmonic_component_eval ν n N hn
    (harmonic_component_dense N hn) v hv φ hc rep
  refine ⟨z,hz,?_⟩
  intro h
  exact he (by rw [harmonicUpperAxis,h,mul_zero])

theorem harmonic_level_first
    (law : ∀ p : ℕ, p.Prime → ∃ d e : ℂ, harmonicTranslateLaw (harmonicUpperAxis n φ) p d e) :
    harmonicAxisPositive (harmonicUpperAxis n φ) 1 ≠ 0 := by
  have ev := harmonic_component_eval ν n N hn (harmonic_component_dense N hn) v hv φ hc rep
  let w : harmonicFiniteSmooth ν (fun _ => 2*n+1) :=
    ⟨v.val,harmonic_level_incl ν (fun _ => 2*n+1) N hn v.property⟩
  have he : ⇑(harmonicRealization ν (fun _ => 2*n+1) w) = φ :=
    Measure.eq_of_ae_eq ((harmonic_realization_ae ν (fun _ => 2*n+1) w).symm.trans rep)
      (harmonicRealization ν (fun _ => 2*n+1) w).continuous hc
  rw [← he] at ev law ⊢
  have per := harmonic_axis_period n _ N
    ((harmonic_realization_level ν (fun _ => 2*n+1) N w).mp v.property)
  exact harmonic_mixed_first per (harmonic_upper_hol n _ (harmonic_realization_point ν _ w))
    (harmonic_strip_zero _ per (harmonic_upper_strip ν n w)) ev law

theorem harmonic_level_eigen_first
    (eigen : ∀ p : ℕ, ∀ hp : p.Prime, ∃ l : ℂ,
      (∀ x : Q, (∑ j ∈ Finset.range p, φ (quotientRight (diagonalPGL ℚ).range
        (harmonicGoodRep j p (by exact_mod_cast hp.ne_zero)) x)) +
        φ (quotientRight (diagonalPGL ℚ).range
          (harmonicGoodRep 0 (p:ℚ)⁻¹ (by exact inv_ne_zero (by exact_mod_cast hp.ne_zero))) x) =
          (Real.sqrt p : ℂ) * l * φ x) ∨
      (∀ x : Q, (∑ j ∈ Finset.range p, φ (quotientRight (diagonalPGL ℚ).range
        (harmonicGoodRep j p (by exact_mod_cast hp.ne_zero)) x)) = (Real.sqrt p : ℂ) * l * φ x)) :
    harmonicAxisPositive (harmonicUpperAxis n φ) 1 ≠ 0 := by
  apply harmonic_level_first ν n N hn v hv φ hc rep
  intro p hp
  obtain ⟨l,h|h⟩ := eigen p hp
  · exact ⟨_,_,harmonic_good_translate n p hp.pos φ l h⟩
  exact ⟨_,_,harmonic_level_U_translate n p hp.pos φ l h⟩

end QuadraticTwists.Hilbert.Hecke
