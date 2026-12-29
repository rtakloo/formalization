import HilbertHarmonicCanonicalNewspace
import Mathlib.MeasureTheory.Measure.OpenPos

/-! §22, 5090–5092. Petersson orthogonality to lower forms kills the
prime trace once its lower-level cusp membership has been established. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Set Filter
open scoped Classical ComplexConjugate Pointwise
attribute [local instance] harmonicGammaMeas harmonic_gamma_countable harmonic_gamma_singleton
  harmonic_gamma_action harmonic_area_invariant
local notation "Forms" => ({z : ℂ // 0 < Complex.im z} → ℂ)
local notation "extU" => harmonicUpperExtension
local notation "μ" => harmonicHyperbolicArea
local notation "U" => (setOf (fun z : ℂ => 0 < Complex.im z))
set_option maxHeartbeats 3000000

theorem harmonic_canonical_trace_pairing {N n : ℕ} {f : Forms} (hN : Squarefree N)
    (hf : f ∈ harmonicCanonicalNew N hN n) (p : ℕ) (hp : p.Prime) (dv : p ∣ N)
    (b d : ℤ) (bez : (p:ℤ)*d-((N/p:ℕ):ℤ)*b = 1)
    (S : Set ℂ) (hs : IsFundamentalDomain (harmonicGamma (N/p)) S μ)
    (g : Forms) (hg : g ∈ harmonicCuspSubspace (N/p) n) :
    (∫ z in S, harmonicPetersson (n+1)
      (harmonicPrimeTrace p (N/p) (n+1) b d (extU f)) (extU g) z ∂μ) = 0 := by
  let T := ⋃ i, harmonicGammaMap (harmonicTraceRep p (N/p) b d i) '' S
  obtain ⟨dom,low,_,tiles⟩ :=
    harmonic_gamma_domain p (N/p) hp b d bez μ harmonic_area_positive S hs
  rw [Nat.mul_div_cancel' dv] at dom
  rw [harmonic_canonical_new_domain N hN n T dom] at hf
  simp only [harmonicPeterssonNew,Submodule.mem_inf,Submodule.mem_iInf] at hf
  have orth := (hf.2 p hp dv ⟨g,hg⟩).1
  exact (harmonic_petersson_trace p (N/p) (n+1) b d bez (extU f) (extU g)
    hg.2.1 (harmonicHyperbolicArea.restrict S) (harmonicHyperbolicArea.restrict T)
    low tiles orth.1).symm.trans orth.2

theorem harmonic_petersson_definite {m n : ℕ} {g : Forms}
    (hg : g ∈ harmonicCuspSubspace m n)
    (S : Set ℂ) (hs : IsFundamentalDomain (harmonicGamma m) S μ)
    (int : IntegrableOn (harmonicPetersson (n+1) (extU g) (extU g)) S μ)
    (zero : (∫ z in S, harmonicPetersson (n+1) (extU g) (extU g) z ∂μ) = 0) :
    g = 0 := by
  let F := harmonicPetersson (n+1) (extU g) (extU g)
  let h := fun z => (F z).re
  have formula (z : ℂ) : h z = z.im^(2*(n+1+1)) * Complex.normSq (extU g z) := by
    unfold h F harmonicPetersson
    rw [mul_assoc,Complex.mul_conj,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
  have pos : 0 ≤ᵐ[harmonicHyperbolicArea.restrict S] h := by
    filter_upwards [ae_restrict_of_ae harmonic_area_positive] with z hz
    change 0 ≤ h z
    rw [formula]
    exact mul_nonneg (pow_nonneg hz.le _) (Complex.normSq_nonneg _)
  have integ : Integrable F (harmonicHyperbolicArea.restrict S) := int
  have hz : h =ᵐ[harmonicHyperbolicArea.restrict S] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae pos integ.re).mp
    exact (integral_re integ).trans (by rw [show (∫ z in S, F z ∂μ) = 0 from zero]; rfl)
  have inv (γ : harmonicGamma m) (z : ℂ) : h (γ • z) = h z := by
    obtain ⟨A,det,level,act⟩ := (harmonic_effective_gamma m).2.1 γ
    rw [act]
    split
    · exact congrArg Complex.re (harmonic_square_invariant m n g hg A det level z (by assumption))
    · rfl
  have onPlane : ∀ᵐ z ∂μ, h z = 0 := by
    rw [ae_iff]
    apply hs.measure_zero_of_invariant
    · intro γ
      ext z
      rw [mem_smul_set_iff_inv_smul_mem]
      simp only [mem_setOf_eq,inv]
    · rw [← Measure.restrict_apply₀' hs.nullMeasurableSet]
      exact ae_iff.mp hz
  have op : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have dens : Measurable harmonicAreaDensity := by unfold harmonicAreaDensity; fun_prop
  have ae : extU g =ᵐ[(volume : Measure ℂ).restrict U] (fun _ => 0) := by
    unfold harmonicHyperbolicArea at onPlane
    rw [ae_restrict_iff' op.measurableSet,ae_withDensity_iff dens] at onPlane
    rw [EventuallyEq,ae_restrict_iff' op.measurableSet]
    filter_upwards [onPlane] with z hz'
    intro upper
    change 0 < z.im at upper
    have hd : harmonicAreaDensity z ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos upper 2))).ne'
    have hzero := hz' hd upper
    rw [formula] at hzero
    by_contra ne
    exact (mul_pos (pow_pos upper _) (Complex.normSq_pos.mpr ne)).ne' hzero
  have eq := Measure.eqOn_open_of_ae_eq ae op hg.1.continuousOn continuousOn_const
  funext z
  simpa only [harmonicUpperExtension,dif_pos z.property,Subtype.coe_eta,Pi.zero_apply]
    using eq (show z.val ∈ U from z.property)

theorem harmonic_canonical_trace_zero {N n : ℕ} {f : Forms} (hN : Squarefree N)
    (hf : f ∈ harmonicCanonicalNew N hN n) (p : ℕ) (hp : p.Prime) (dv : p ∣ N)
    (b d : ℤ) (bez : (p:ℤ)*d-((N/p:ℕ):ℤ)*b = 1)
    (member : (fun z : {z : ℂ // 0 < z.im} =>
      harmonicPrimeTrace p (N/p) (n+1) b d (extU f) z.val) ∈ harmonicCuspSubspace (N/p) n) :
    ∀ z : ℂ, 0 < z.im → harmonicPrimeTrace p (N/p) (n+1) b d (extU f) z = 0 := by
  let tr := harmonicPrimeTrace p (N/p) (n+1) b d (extU f)
  let g : Forms := fun z => tr z.val
  obtain ⟨S,hs,int⟩ := (harmonic_squarefree_geometry N hN).2.2 (N/p)
    (Nat.div_dvd_of_dvd dv) n g member
  have zero := harmonic_canonical_trace_pairing hN hf p hp dv b d bez S hs g member
  have vanish : g = 0 := by
    refine harmonic_petersson_definite member S hs int (Eq.trans ?_ zero)
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae harmonic_area_positive] with z hz
    have agree : extU g z = tr z := by rw [harmonicUpperExtension,dif_pos hz]
    change harmonicPetersson (n+1) (extU g) (extU g) z =
      harmonicPetersson (n+1) tr (extU g) z
    rw [harmonicPetersson,harmonicPetersson,agree]
  intro z hz
  exact congrFun vanish ⟨z,hz⟩

end QuadraticTwists.Hilbert.Hecke
