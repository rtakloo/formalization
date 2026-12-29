import HilbertHarmonicStripSquare
import HilbertHarmonicSquarefreeDomain
import HilbertHarmonicHyperbolicArea
import Mathlib.NumberTheory.Modular
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! §22, 5090. The level-one modular domain and the squarefree strip cover. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Set Matrix UpperHalfPlane ModularGroup
open scoped Classical MatrixGroups Pointwise
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ
attribute [local instance] harmonicGammaMeas harmonic_gamma_countable harmonic_gamma_singleton
  harmonic_gamma_action harmonic_area_invariant
set_option maxHeartbeats 2500000

def harmonicModularDomain : Set ℂ :=
  {z : ℂ | 0 < z.im ∧ |z.re| ≤ 1/2 ∧ 1 ≤ Complex.normSq z}

theorem harmonic_modular_measurable : MeasurableSet harmonicModularDomain :=
  (measurableSet_lt measurable_const Complex.measurable_im).inter
    ((measurableSet_le Complex.measurable_re.abs measurable_const).inter
      (measurableSet_le measurable_const Complex.continuous_normSq.measurable))

theorem harmonic_modular_mem (τ : ℍ) :
    (τ : ℂ) ∈ harmonicModularDomain ↔ τ ∈ ModularGroup.fd :=
  ⟨fun h => ⟨h.2.2,h.2.1⟩,fun h => ⟨τ.im_pos,h.2,h.1⟩⟩

theorem harmonic_modular_action (g : SL(2, ℤ)) (τ : ℍ) :
    harmonicGammaMap (g : Mat) τ = ((g • τ : ℍ) : ℂ) := by
  rw [harmonicGammaMap,if_pos (show 0 < (τ : ℂ).im from τ.im_pos),sl_moeb,UpperHalfPlane.coe_smul]
  simp [harmonicMobius,UpperHalfPlane.num,UpperHalfPlane.denom]

theorem harmonic_modular_cover (z : ℂ) (hz : 0 < z.im) :
    ∃ g : harmonicGamma 1, g • z ∈ harmonicModularDomain := by
  let τ : ℍ := ⟨z,hz⟩
  obtain ⟨g,hg⟩ := ModularGroup.exists_smul_mem_fd τ
  obtain ⟨γ,act⟩ := (harmonic_effective_gamma 1).2.2 (g : Mat) g.det_coe (by simp)
  refine ⟨γ,?_⟩
  rw [act]
  change harmonicGammaMap (g : Mat) τ ∈ harmonicModularDomain
  rw [harmonic_modular_action,harmonic_modular_mem]
  exact hg

theorem harmonic_modular_ae_cover :
    ∀ᵐ z ∂harmonicHyperbolicArea, ∃ g : harmonicGamma 1, g • z ∈ harmonicModularDomain :=
  harmonic_area_positive.mono harmonic_modular_cover

theorem harmonic_modular_strip :
    harmonicModularDomain ⊆ harmonicHeightStrip (1/2) 1 := by
  intro z hz
  have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd
    ((harmonic_modular_mem ⟨z,hz.1⟩).mp hz)
  change 3 ≤ 4*z.im^2 at h
  change (-1 ≤ z.re ∧ z.re ≤ 1) ∧ 1/2 < z.im
  have re := abs_le.mp hz.2.1
  exact ⟨⟨by linarith,by linarith⟩,by nlinarith [hz.1]⟩

theorem harmonic_modular_finite : harmonicHyperbolicArea harmonicModularDomain < ⊤ :=
  lt_of_le_of_lt (measure_mono harmonic_modular_strip)
    (harmonic_strip_area (1/2) 1 (by norm_num))

theorem harmonic_modular_squarefree
    (disj : Pairwise (fun g h : harmonicGamma 1 =>
      AEDisjoint harmonicHyperbolicArea (g • harmonicModularDomain) (h • harmonicModularDomain)))
    (N : ℕ) (hN : Squarefree N) :
    (∀ m, m ∣ N → ∃ s, IsFundamentalDomain (harmonicGamma m) s harmonicHyperbolicArea ∧
      ∃ T : Finset Mat, (∀ A ∈ T, A.det = 1) ∧
        s ⊆ ⋃ A ∈ T, harmonicGammaMap A ''
          harmonicHeightStrip (1/2) 1) ∧
    ∀ p : ℕ, p.Prime → p ∣ N →
      harmonicPrimeTiling (harmonicGamma N) harmonicHyperbolicArea p (N/p) := by
  have domain : IsFundamentalDomain (harmonicGamma 1) harmonicModularDomain harmonicHyperbolicArea :=
    ⟨harmonic_modular_measurable.nullMeasurableSet,harmonic_modular_ae_cover,disj⟩
  obtain ⟨domains,tiles⟩ := harmonic_squarefree_domains_tiles harmonicHyperbolicArea
    harmonic_area_positive harmonic_area_preserving _ domain N hN
  refine ⟨?_,tiles⟩
  intro m hm
  obtain ⟨s,hs,T,det,eq⟩ := domains m hm
  refine ⟨s,hs,T,det,?_⟩
  rw [eq]
  exact iUnion_mono fun A => iUnion_mono fun _ => image_mono harmonic_modular_strip

end QuadraticTwists.Hilbert.Hecke
