import HilbertRealDecay

/-! §24, Hexagon v1 lines 5475–5487, 5522–5527. The relative input
is the integrability statement following Knightly–Li (16), p. 9, for
k = n+1 > 2. Left translation by the class of diag(−1,1) accounts
for the other component. No formal degree integral is assumed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Topology Complex Filter

theorem realTest_cont (n : ℕ) (even : Even (n+1)) : Continuous (realTestPGL n even) := by
  apply (QuotientGroup.isQuotientMap_mk realScalars).continuous_iff.mpr
  change Continuous (fun g : RealMatˣ => realProjector n g.val)
  have hv : Continuous (fun g : RealMatˣ => g.val) := Units.continuous_val
  have entry (i j : Fin 2) : Continuous (fun g : RealMatˣ => g.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hv)
  have det : Continuous (fun g : RealMatˣ => g.val.det) := by
    simp only [Matrix.det_fin_two]
    exact ((entry 0 0).mul (entry 1 1)).sub ((entry 0 1).mul (entry 1 0))
  have den : Continuous (fun g : RealMatˣ => realDen g.val) :=
    ((Complex.continuous_ofReal.comp (entry 0 1)).neg.add (Complex.continuous_ofReal.comp (entry 1 0))).add
      (continuous_const.mul ((Complex.continuous_ofReal.comp (entry 0 0)).add (Complex.continuous_ofReal.comp (entry 1 1))))
  apply continuous_iff_continuousAt.mpr
  intro g
  rcases lt_or_gt_of_ne (real_det_ne g) with hd | hd
  · refine (continuousAt_const (y := (0:ℂ))).congr ?_
    filter_upwards [det.continuousAt.eventually (gt_mem_nhds hd)] with a ha
    exact (if_neg (not_lt.mpr (le_of_lt ha))).symm
  have hn := (den_compare hd).1.trans_le (den_compare hd).2.1
  let c := (n:ℂ)/(4*Real.pi) * (2*I)^(n+1)
  have hnum : Continuous (fun a : RealMatˣ => c * (Real.sqrt a.val.det:ℂ)^(n+1)) :=
    continuous_const.mul ((Complex.continuous_ofReal.comp det.sqrt).pow _)
  refine (hnum.continuousAt.div (den.pow (n+1)).continuousAt
    (pow_ne_zero _ (norm_pos_iff.mp hn))).congr ?_
  filter_upwards [det.continuousAt.eventually (lt_mem_nhds hd)] with a ha
  exact (if_pos ha).symm

def realPGLMeas : MeasurableSpace RealPGL := borel _
attribute [local instance] realPGLMeas

theorem realPGLBorel : BorelSpace RealPGL := ⟨rfl⟩
attribute [local instance] realPGLBorel

theorem radial_integrable {μ : Measure RealPGL} [μ.IsMulLeftInvariant]
    {n : ℕ} (hn : 3 ≤ n) (even : Even (n+1))
    (kl : Integrable (realTestPGL n even) μ) :
    Integrable (fun g => (realHeight g)⁻¹^(n+1)) μ := by
  have hp : 0 < realDegree n := by
    have h : 0 < n := by omega
    unfold realDegree
    positivity
  have ht := ((measurePreserving_mul_left μ (realClass realFlip)).integrable_comp
    kl.aestronglyMeasurable).mpr kl
  refine ((kl.norm.add ht.norm).div_const (realDegree n)).mono' ?_ ?_
  · exact ((realHeight_cont.inv₀ (fun g => (height_pos g).ne')).pow _).aestronglyMeasurable
  apply Eventually.of_forall
  intro g
  have hg := height_pos g
  rw [Real.norm_eq_abs,abs_of_pos (by positivity), le_div_iff₀ hp,mul_comm]
  exact real_decay_lower n even g

end QuadraticTwists.Hilbert.Hecke
