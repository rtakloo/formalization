import QuadraticTwists.MovingGaussian
import QuadraticTwists.MovingComparison
import QuadraticTwists.SharpSizeLaw
import QuadraticTwists.WindowSurplus

/-! # Upper tail of the central logarithm for varying twists (§18) -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve Transfer TraceError Finset Filter Topology Real Gaussian ShortGaussian MeasureTheory
open scoped Classical
attribute [local instance] satoTate_probability

theorem normal_left (l : ℝ) : normalMass (Set.Iic l) = Φ l := by
  have he : bell = fun x : ℝ => exp (-(1/2:ℝ)*x^2) := by
    funext x; unfold bell; congr 1; ring
  have h := integral_add_compl (measurableSet_Iic (a := (0:ℝ))) bell_integrable
  rw [Set.compl_Iic] at h
  have ht : (∫ x in Set.Ioi (0:ℝ), bell x) = √(2*π)/2 := by
    rw [he,integral_gaussian_Ioi,show π/(1/2:ℝ) = 2*π by ring]
  have hu : (∫ x, bell x) = √(2*π) := by
    rw [he,integral_gaussian,show π/(1/2:ℝ) = 2*π by ring]
  have hi := intervalIntegral.integral_Iic_sub_Iic
    (bell_integrable.integrableOn (s := Set.Iic (0:ℝ)))
    (bell_integrable.integrableOn (s := Set.Iic l))
  change normalMass (Set.Iic l) = 1/2 + (∫ x in (0:ℝ)..l, bell x) / √(2*π)
  rw [normalMass,← hi]
  have hp : 0 < √(2*π) := by positivity
  rw [sub_div,show (∫ x in Set.Iic (0:ℝ), bell x) / √(2*π) = 1/2 from
    (div_eq_iff hp.ne').mpr (by linarith only [h,ht,hu])]
  ring

def below (J : ℕ → Instance) (l : ℝ) (k : ℕ) :=
  univ.filter fun i => (J k).X.central i = 0 ∨ centralLog (J k) i < l

variable (J : ℕ → Instance) (E : PrimeEstimates) (H : FirstMoment.External)
    (hh : SecondStart.Hecke) {δ M : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (T : Inputs (fun k => (J k).F)) (D : Ramanujan) (hn : CentralNonnegative J)
    (L : MethodOfMoments) (l : ℝ)
include E H hh hd hd' hm hw hq hs T hn L

theorem below_surplus (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (G : Cube P → ℝ) (hc : Continuous G) (hG : ∀ z, 0 ≤ G z) :
    let w := fun k i => weight (J k).F i * G (coords P hp D (J k).F i)
    Moments.Lower (fun k => (∑ i ∈ below J l k, w k i) - Φ l * ∑ i, w k i) 0 := by
  intro w
  let m := ∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)
  have ht : Tendsto (fun k => ∑ i, w k i) atTop (𝓝 m) := by
    simpa only [mul_one] using harmonic_vertical J P hp D hh H.petersson hw T.pos
      satoTate satoTate_ortho G hc
  have hv (k i) : 0 ≤ w k i := mul_nonneg (T.pos k i).le (hG _)
  have hl : Tendsto (fun ξ : ℝ => m * Φ (l-2*ξ) - Φ l * m) (𝓝[>] 0) (𝓝 0) := by
    have he : Continuous (fun ξ : ℝ => m * Φ (l-2*ξ) - Φ l * m) :=
      (continuous_const.mul (continuous_Φ.comp (continuous_const.sub
        (continuous_const.mul continuous_id)))).sub continuous_const
    simpa [mul_comm m] using he.continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto
  apply Moments.lower_of_limit hl
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  change 0 < ξ at hξ
  have ha : (0:ℝ)<1/4 := by norm_num
  have hb : (1:ℝ)/4<1/3 := by norm_num
  have hu := moving_loghi J P E hp hd hd' hm hw hq H hh hs T.pos D hn ha hb hξ
  obtain ⟨C,hC⟩ := (isCompact_range hc).bddAbove
  have hz := short_intervals J P E hp hd hm ha hb hw hq H.petersson hh T.pos D G hc hG L
    (Set.Iic (l-2*ξ)) Set.ordConnected_Iic
  rw [normal_left] at hz
  have hh' := (hz.sub (hu.const_mul C)).sub (ht.const_mul (Φ l))
  rw [mul_zero,sub_zero] at hh'
  intro p hp'
  filter_upwards [hh'.eventually_const_lt hp'] with k hk
  let A := univ.filter fun i => (coord J P (1/4)).Z k i ∈ Set.Iic (l-2*ξ)
  let R := movingHigh J P (1/4) ξ k
  have hsub : A ⊆ below J l k ∪ R := by
    intro i hi
    have hi' : (coord J P (1/4)).Z k i ≤ l-2*ξ := (mem_filter.mp hi).2
    by_cases h : (J k).X.central i = 0 ∨ centralLog (J k) i < l
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨hne,hle⟩ := not_or.mp h
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hne,by linarith⟩)
  have h₁ := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hv k i)
  have h₂ : ∑ i ∈ below J l k ∪ R, w k i ≤
      (∑ i ∈ below J l k, w k i) + ∑ i ∈ R, w k i := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => hv k i)
  have h₃ : ∑ i ∈ R, w k i ≤ C * ∑ i ∈ R, weight (J k).F i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (hC (Set.mem_range_self _))
      (T.pos k i).le).trans_eq (mul_comm _ _)
  refine hk.trans_le (sub_le_sub ?_ le_rfl)
  exact sub_le_iff_le_add.mpr (h₁.trans (h₂.trans (add_le_add le_rfl h₃)))


end QuadraticTwists.Arithmetic.Joint.LogTilt
