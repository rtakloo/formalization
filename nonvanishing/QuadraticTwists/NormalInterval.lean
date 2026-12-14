import QuadraticTwists.CrossGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Normal mass for arbitrary real intervals in Lemma 16.1 -/
noncomputable section
namespace QuadraticTwists.Gaussian
open Real Set MeasureTheory Filter Topology
open scoped Classical

def bell (x : ℝ) := exp (-(x^2)/2)
def normalMass (s : Set ℝ) := (∫ x in s, bell x) / √(2*π)

theorem bell_integrable : Integrable bell := by
  have he : bell = fun x : ℝ => exp (-(1/2:ℝ)*x^2) := by
    funext x; unfold bell; congr 1; ring
  rw [he]
  exact integrable_exp_neg_mul_sq (by norm_num)

theorem normal_univ : normalMass univ = 1 := by
  have he : bell = fun x : ℝ => exp (-(1/2:ℝ)*x^2) := by
    funext x; unfold bell; congr 1; ring
  rw [normalMass,setIntegral_univ,he,integral_gaussian,
    show π/(1/2:ℝ) = 2*π by ring,div_self (by positivity)]

theorem normal_empty : normalMass ∅ = 0 := by simp [normalMass]

theorem normal_open {l u : ℝ} (h : l ≤ u) :
    normalMass (Ioo l u) = Φ u - Φ l := by
  have hc : Continuous bell := by unfold bell; fun_prop
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 l (μ := volume)) (hc.intervalIntegrable l u)
  rw [normalMass,setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le h]
  unfold Φ
  unfold bell at *
  rw [← he]
  ring

theorem bounded_interval {s : Set ℝ} (hs : s.OrdConnected) (hn : s.Nonempty)
    (hl : BddBelow s) (hu : BddAbove s) :
    sInf s ≤ sSup s ∧ Ioo (sInf s) (sSup s) ⊆ s ∧ s ⊆ Icc (sInf s) (sSup s) ∧
      normalMass s = Φ (sSup s) - Φ (sInf s) := by
  have he := csInf_le_csSup hl hu hn
  have lo : Ioo (sInf s) (sSup s) ⊆ s := by
    intro x hx
    obtain ⟨l,hsl,hx'⟩ := exists_lt_of_csInf_lt hn hx.1
    obtain ⟨u,hsu,hx''⟩ := exists_lt_of_lt_csSup hn hx.2
    exact hs.out hsl hsu ⟨hx'.le,hx''.le⟩
  have hi : s ⊆ Icc (sInf s) (sSup s) := fun x hx => ⟨csInf_le hl hx,le_csSup hu hx⟩
  refine ⟨he,lo,hi,?_⟩
  have hae : s =ᵐ[volume] Ioo (sInf s) (sSup s) := by
    filter_upwards [Ioo_ae_eq_Icc (μ := volume) (a := sInf s) (b := sSup s)] with x hx
    exact propext ⟨fun h => (iff_of_eq hx).mpr (hi h),fun h => lo h⟩
  rw [← normal_open he,normalMass,normalMass,setIntegral_congr_set hae]

def truncateSet (s : Set ℝ) (n : ℕ) := s ∩ Ioo (-(n:ℝ)) n

theorem normal_truncate {s : Set ℝ} (hs : s.OrdConnected) :
    Tendsto (fun n => normalMass (truncateSet s n)) atTop (𝓝 (normalMass s)) := by
  have hm (n) : MeasurableSet (truncateSet s n) := hs.measurableSet.inter measurableSet_Ioo
  have he : Tendsto (fun n => ∫ x, (truncateSet s n).indicator bell x)
      atTop (𝓝 (∫ x, s.indicator bell x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖bell x‖)
      (fun n => bell_integrable.aestronglyMeasurable.indicator (hm n)) bell_integrable.norm
    · exact fun n => ae_of_all _ fun x => norm_indicator_le_norm_self bell x
    · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |x|)] with n hn
      have h : x ∈ Ioo (-(n:ℝ)) n := abs_lt.mp hn
      simp [Set.indicator,truncateSet,h]
  simp_rw [integral_indicator (hm _),integral_indicator hs.measurableSet] at he
  exact he.div_const _

end QuadraticTwists.Gaussian
