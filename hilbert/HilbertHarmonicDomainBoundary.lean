import HilbertHarmonicHyperbolicArea
import Mathlib.NumberTheory.Modular
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! §22, 5091. Almost disjoint translates of the closed level-one domain. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Matrix Set UpperHalfPlane ModularGroup
open scoped MatrixGroups Classical Pointwise
local notation "Γ" => harmonicGamma 1
local notation "μ" => harmonicHyperbolicArea
local notation "D" => (setOf (fun z : ℂ => 0 < Complex.im z ∧ |Complex.re z| ≤ 1/2 ∧ 1 ≤ Complex.normSq z))
local notation "U" => (setOf (fun z : ℂ => 0 < Complex.im z ∧ |Complex.re z| < 1/2 ∧ 1 < Complex.normSq z))
attribute [local instance] harmonicGammaMeas harmonic_gamma_countable harmonic_gamma_singleton
  harmonic_gamma_action harmonic_area_invariant
set_option maxHeartbeats 3000000

theorem harmonic_open_disjoint (g : Γ) (z : ℂ) (hz : z ∈ U) (hg : g • z ∈ U) :
    g = 1 := by
  obtain ⟨A,det,_,act⟩ := g.property
  let B : SL(2,ℤ) := ⟨A,det⟩
  have eq (w : ℍ) : (↑(B • w) : ℂ) = g • (w:ℂ) := by
    change _ = g.val (w:ℂ)
    rw [act,harmonicGammaMap,if_pos (show 0 < (w:ℂ).im from w.im_pos),sl_moeb,UpperHalfPlane.coe_smul]
    simp [UpperHalfPlane.num,UpperHalfPlane.denom,harmonicMobius,B]
  let w : ℍ := ⟨z,hz.1⟩
  have hw : w ∈ ModularGroup.fdo := ⟨hz.2.2,hz.2.1⟩
  have hb : B • w ∈ ModularGroup.fdo := by
    change 1 < Complex.normSq (↑(B • w) : ℂ) ∧ |(↑(B • w) : ℂ).re| < 1/2
    rw [eq]
    exact ⟨hg.2.2,hg.2.1⟩
  obtain ⟨n,hn⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero (ModularGroup.c_eq_zero hw hb)
  rw [hn] at hb
  have zero := ModularGroup.eq_zero_of_mem_fdo_of_T_zpow_mem_fdo hw hb
  apply Subtype.ext
  apply Equiv.ext
  intro y
  change g.val y = y
  by_cases hy : 0 < y.im
  · have h := eq ⟨y,hy⟩
    rw [hn,zero,zpow_zero,one_smul] at h
    exact h.symm
  rw [act,harmonicGammaMap,if_neg hy]

theorem harmonic_vertical_null (r : ℝ) : volume {z : ℂ | z.re = r} = 0 := by
  let K := LinearMap.ker Complex.reCLM.toLinearMap
  have proper : K ≠ ⊤ := by
    intro e
    have h : (1:ℂ) ∈ K := by rw [e]; trivial
    change (1:ℂ).re = 0 at h
    simp at h
  have eq : {z : ℂ | z.re = r} = (fun z : ℂ => z + (-(r:ℂ))) ⁻¹' (K : Set ℂ) := by
    ext z
    change z.re = r ↔ (z + (-(r:ℂ))).re = 0
    simp [← sub_eq_add_neg,sub_eq_zero]
  rw [eq,measure_preimage_add_right]
  exact Measure.addHaar_submodule volume K proper

theorem harmonic_area_interior : ∀ᵐ z ∂μ, z ∈ D → z ∈ U := by
  have ac : μ ≪ (volume : Measure ℂ) :=
    Measure.restrict_le_self.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  apply ac
  have line (r : ℝ) : ∀ᵐ z : ℂ ∂volume, z.re ≠ r := by
    rw [ae_iff]
    simpa using harmonic_vertical_null r
  have circ : ∀ᵐ z : ℂ ∂volume, z ∉ Metric.sphere (0:ℂ) 1 := by
    rw [ae_iff]
    simpa only [not_not,Set.setOf_mem_eq] using Measure.addHaar_sphere (volume : Measure ℂ) (0:ℂ) 1
  filter_upwards [line (1/2),line (-(1/2)),circ] with z a b c
  rintro ⟨hz,hx,hn⟩
  refine ⟨hz,abs_lt.mpr ⟨lt_of_le_of_ne (abs_le.mp hx).1 (Ne.symm b),
    lt_of_le_of_ne (abs_le.mp hx).2 a⟩,lt_of_le_of_ne hn ?_⟩
  intro he
  apply c
  rw [Metric.mem_sphere,dist_zero_right]
  rw [Complex.normSq_eq_norm_sq] at he
  nlinarith [norm_nonneg z]

theorem harmonic_closed_aedisjoint :
    Pairwise (fun g h : Γ => AEDisjoint μ (g • D) (h • D)) := by
  intro g h ne
  have good (a : Γ) := (measurePreserving_smul a⁻¹ μ).quasiMeasurePreserving.ae harmonic_area_interior
  change μ ((g • D) ∩ (h • D)) = 0
  suffices ∀ᵐ z ∂μ, z ∉ (g • D) ∩ (h • D) by simpa only [ae_iff,not_not,Set.setOf_mem_eq] using this
  filter_upwards [good g,good h] with z gz hz
  rintro ⟨a,b⟩
  rw [mem_smul_set_iff_inv_smul_mem] at a b
  have he := harmonic_open_disjoint (h⁻¹*g) (g⁻¹ • z) (gz a)
    (by rw [MulAction.mul_smul,smul_inv_smul]; exact hz b)
  exact ne (inv_mul_eq_one.mp he).symm

theorem harmonic_closed_domain (cover : ∀ z : ℂ, 0 < z.im → ∃ g : Γ, g • z ∈ D) :
    IsFundamentalDomain Γ D μ := by
  have meas : MeasurableSet D :=
    (measurableSet_lt measurable_const Complex.measurable_im).inter
      ((measurableSet_le Complex.measurable_re.abs measurable_const).inter
        (measurableSet_le measurable_const Complex.continuous_normSq.measurable))
  exact ⟨meas.nullMeasurableSet,harmonic_area_positive.mono cover,harmonic_closed_aedisjoint⟩

end QuadraticTwists.Hilbert.Hecke
