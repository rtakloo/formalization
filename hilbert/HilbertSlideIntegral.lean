import HilbertSlideKernel

/-! §27. Differentiate the one-dimensional integral on a common open
neighborhood. Domination is uniform in the shift parameter. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Phase
open Real Set MeasureTheory Filter Topology
variable {A : ℝ → ℝ} {V h s B : ℝ}

def good (V h s : ℝ) := V/8 < V*s ∧ V/8 < V*s-h

theorem good_near (hs : good V h s) : ∀ᶠ z in 𝓝 s, good V h z :=
  ((continuous_const.mul continuous_id).continuousAt.eventually
    (lt_mem_nhds hs.1)).and
    (((continuous_const.mul continuous_id).sub continuous_const).continuousAt.eventually
    (lt_mem_nhds hs.2))

theorem good_lower (hs : good V h s) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    V/8 ≤ V*s-t*h := by
  nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr hs.2.le),
    mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hs.1.le)]

theorem kernel_cont (ha : ContinuousOn A (Icc 0 1)) (hv : 0 < V) (hs : good V h s) (n : ℕ) :
    ContinuousOn (kernel A V h n s) (Icc 0 1) := by
  unfold kernel
  apply ((ha.mul continuousOn_const).mul continuousOn_const).div
    ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).sqrt.pow _)
  intro t ht
  have : 0 < V*s-t*h := by linarith [good_lower hs ht]
  dsimp
  positivity

def avgK (A : ℝ → ℝ) (V h : ℝ) (n : ℕ) (s : ℝ) :=
  ∫ t in Ioc (0:ℝ) 1, kernel A V h n s t

theorem avg_step (ha : ContinuousOn A (Icc 0 1)) (hv : 0 < V)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |A t| ≤ B * (√V)^3) (hs : good V h s) (n : ℕ) :
    HasDerivAt (avgK A V h n) (avgK A V h (n+1) s) s := by
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (good_near hs)
  have hi {z} (hz : good V h z) (i : ℕ) :
      Integrable (kernel A V h i z) (volume.restrict (Ioc 0 1)) :=
    (kernel_cont ha hv hz i).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ht : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), t ∈ Icc (0:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h' => Ioc_subset_Icc_self h'
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kernel A V h n) (F' := kernel A V h (n+1))
    (bound := fun _ => 64*B*|weight (n+1)| * 8^(n+1)) hδ
    ((good_near hs).mono fun z hz => (hi hz n).aestronglyMeasurable)
    (hi hs n) (hi hs (n+1)).aestronglyMeasurable ?_ ?_ ?_).2
  · exact ht.mono fun t ht z hz => kernel_bound A _ hv (good_lower (hd hz) ht) (hb t ht)
  · exact integrableOn_const.mpr (Or.inr (by simp))
  · exact ht.mono fun t ht z hz => kernel_step A V h n (by linarith [good_lower (hd hz) ht])

theorem avg_iterate {f : ℝ → ℝ} (ha : ContinuousOn A (Icc 0 1)) (hv : 0 < V)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |A t| ≤ B * (√V)^3)
    (hf : ∀ z, good V h z → deriv f z = avgK A V h 0 z)
    (n : ℕ) (hs : good V h s) :
    iteratedDeriv (n+1) f s = avgK A V h n s := by
  induction n generalizing s with
  | zero => simpa using hf s hs
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact (EventuallyEq.deriv_eq ((good_near hs).mono fun z hz => ih hz)).trans
      (avg_step ha hv hb hs n).deriv

end QuadraticTwists.Hilbert.Phase
