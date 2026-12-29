import HilbertTestOrbit

/-! §23. Averaging a compact family of point masses on either side
of a test still gives a single smooth compact test. Local constancy
and the tube lemma give a finite orbit over the integration support.
The finite linear combination is taken in the space of simultaneous
operators, with the same coefficients for every representation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Filter
open scoped Topology Classical
variable (D : TestDual)

theorem translation_neighborhood {f : D.G → ℂ} (hf : SmoothTest D f) :
    ∀ᶠ g in 𝓝 (1 : D.G), ∀ x, f (g*x) = f x ∧ f (x*g) = f x := by
  let A := {p : D.G × D.G | f (p.1*p.2) = f p.2 ∧ f (p.2*p.1) = f p.2}
  have ha : IsOpen A := by
    have h1 := hf.1.comp_continuous (continuous_fst.mul continuous_snd)
    have h2 := hf.1.comp_continuous (continuous_snd.mul continuous_fst)
    have h3 := hf.1.comp_continuous (continuous_snd (X:=D.G))
    simpa only [Pi.sub_apply,Function.comp_apply,sub_eq_zero,A] using
      ((h1.sub h3).isOpen_fiber 0).inter ((h2.sub h3).isOpen_fiber 0)
  have hsub : ({1} : Set D.G) ×ˢ tsupport f ⊆ A := by
    rintro ⟨g,x⟩ ⟨hg,_⟩
    change g = 1 at hg
    simp [A,hg]
  obtain ⟨U,V,hu,_,h1,hv,hA⟩ := generalized_tube_lemma isCompact_singleton hf.2.isCompact ha hsub
  have h0 := hu.mem_nhds (Set.singleton_subset_iff.mp h1)
  have hinv : ∀ᶠ g in 𝓝 (1:D.G), g⁻¹ ∈ U := by
    exact (continuous_inv.tendsto (1:D.G)).eventually (by simpa using h0)
  filter_upwards [h0,hinv] with g hg hg' x
  by_cases hx : f x = 0
  · constructor
    · by_cases hy : f (g*x) = 0
      · exact hy.trans hx.symm
      have e : f (g⁻¹*(g*x)) = f (g*x) :=
        (hA (a:=(g⁻¹,g*x)) ⟨hg',hv (subset_tsupport f hy)⟩).1
      exact (by simpa only [inv_mul_cancel_left] using e.symm)
    by_cases hy : f (x*g) = 0
    · exact hy.trans hx.symm
    have e : f ((x*g)*g⁻¹) = f (x*g) :=
      (hA (a:=(g⁻¹,x*g)) ⟨hg',hv (subset_tsupport f hy)⟩).2
    simpa only [mul_inv_cancel_right] using e.symm
  exact hA (a:=(g,x)) ⟨hg,hv (subset_tsupport f hx)⟩

theorem point_orbits {T : FamilyOp D} (ht : T ∈ testSpace D) :
    IsLocallyConstant (fun g => pointMass D g * T) ∧
    IsLocallyConstant (fun g => T * pointMass D g) := by
  obtain ⟨f,hf,he⟩ := ht
  have hs := translation_neighborhood D hf
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have hn : Tendsto (fun u : D.G => u⁻¹*g) (𝓝 g) (𝓝 1) := by
      simpa using (continuous_inv.mul (continuous_const (y:=g))).tendsto g
    filter_upwards [hn.eventually hs] with u hu
    have eq (y) : f (u⁻¹*y) = f (g⁻¹*y) := by
      simpa only [mul_assoc,mul_inv_cancel_left] using (hu (g⁻¹*y)).1
    funext σ
    ext v
    rw [point_left_action D he,point_left_action D he]
    simp_rw [eq]
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hn : Tendsto (fun u : D.G => g*u⁻¹) (𝓝 g) (𝓝 1) := by
    simpa using ((continuous_const (y:=g)).mul continuous_inv).tendsto g
  filter_upwards [hn.eventually hs] with u hu
  have eq (y) : f (y*u⁻¹) = f (y*g⁻¹) := by
    simpa only [← mul_assoc,inv_mul_cancel_right] using (hu (y*g⁻¹)).2
  funext σ
  ext v
  rw [point_right_action D he,point_right_action D he]
  simp_rw [eq]

variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] {g : Y → ℂ}

theorem finite_average_test (hg : Continuous g) (hc : HasCompactSupport g)
    (R : Y → FamilyOp D) (hr : IsLocallyConstant R) (ht : ∀ y, R y ∈ testSpace D)
    (A : FamilyOp D) (ha : ∀ σ v, A σ v = ∫ y, g y • R y σ v ∂μ) :
    A ∈ testSpace D := by
  have hi : Integrable g μ := hg.integrable_of_hasCompactSupport hc
  let S := fun p : FamilyOp D => {y | R y = p}
  obtain ⟨t,hts⟩ := hc.isCompact.elim_finite_subcover (fun y => S (R y))
    (fun y => hr.isOpen_fiber _) (fun y _ => Set.mem_iUnion.mpr ⟨y,rfl⟩)
  let s := t.image R
  have hm (y : Y) (hy : g y ≠ 0) : R y ∈ s := by
    obtain ⟨z,hz,e⟩ := Set.mem_iUnion₂.mp (hts (subset_tsupport g hy))
    exact Finset.mem_image.mpr ⟨z,hz,(show R y = R z from e).symm⟩
  have i (p) : Integrable ((S p).indicator g) μ :=
    hi.indicator (hr.isOpen_fiber p).measurableSet
  let C := fun p => ∫ y, (S p).indicator g y ∂μ
  have e : A = ∑ p ∈ s, C p • p := by
    funext σ
    ext v
    have e0 (y) : g y • R y σ v = ∑ p ∈ s, (S p).indicator g y • p σ v := by
      by_cases hy : g y = 0
      · simp [Set.indicator,hy]
      rw [Finset.sum_eq_single_of_mem (R y) (hm y hy)]
      · rw [Set.indicator_of_mem (show y ∈ S (R y) from rfl)]
      intro p _ hp
      rw [Set.indicator_of_not_mem (show y ∉ S p from Ne.symm hp),zero_smul]
    rw [ha,Finset.sum_apply,LinearMap.sum_apply]
    simp_rw [e0]
    rw [integral_finset_sum s (fun p _ => (i p).smul_const (p σ v))]
    exact Finset.sum_congr rfl fun p _ => integral_smul_const _ _
  rw [e]
  refine (testSpace D).sum_mem fun p hp => (testSpace D).smul_mem _ ?_
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hp
  exact ht y

theorem average_test (hg : Continuous g) (hc : HasCompactSupport g)
    (N : Y → D.G) (hN : Continuous N)
    (U : FamilyOp D) (hu : ∀ σ v, U σ v = ∫ y, g y • D.ρ σ (N y) v ∂μ) :
    twoSidedAverage D U := by
  intro T ht
  obtain ⟨hl,hr⟩ := point_orbits D ht
  obtain ⟨h1,h2⟩ := test_left D ht
  constructor
  · apply finite_average_test D μ hg hc (fun y => pointMass D (N y) * T)
      (hl.comp_continuous hN) (fun y => h1 (N y))
    intro σ v
    exact hu σ (T σ v)
  apply finite_average_test D μ hg hc (fun y => T * pointMass D (N y))
    (hr.comp_continuous hN) (fun y => h2 (N y))
  intro σ v
  obtain ⟨C,hC⟩ := test_bound D ht σ
  let L : D.X σ →L[ℂ] D.X σ := (T σ).mkContinuous C hC
  have hi : Integrable (fun y => g y • D.ρ σ (N y) v) μ :=
    (hg.smul ((D.cont σ v).comp hN)).integrable_of_hasCompactSupport
      (hc.smul_right (f':=fun y => D.ρ σ (N y) v))
  change L (U σ v) = ∫ y, g y • L (D.ρ σ (N y) v) ∂μ
  rw [hu,← L.integral_comp_comm hi]
  simp_rw [map_smul]

end QuadraticTwists.Hilbert.Hecke
