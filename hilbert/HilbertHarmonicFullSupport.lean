import HilbertHarmonicProjectivePlace
import HilbertFiniteLevel
import HilbertCompactAverages

/-! §24, lines 5504–5513. A uniform conductor bound from the left
stabilizer of an arbitrary smooth compactly supported spectral test. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar projMeas projBorel
  localPGLMeas localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 220000
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (A : MixedFamily w L) (B : SpectralTest L.D L.h)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "e" => fun m => L.H.e (projAt w m)

theorem harmonic_test_stabilizer :
    ∀ᶠ g in 𝓝 (1:L.D.G), ∀ σ, B.A σ ≠ 0 → L.D.ρ σ g (L.h σ) = L.h σ := by
  filter_upwards [translation_neighborhood L.D B.smooth] with g hg
  intro σ hn
  let f := fun z => B.f z • L.D.ρ σ z (L.h σ)
  have hv : (∫ z, f z ∂L.D.μ) = (B.A σ:ℂ) • L.h σ := by
    unfold f
    rw [B.action,inner_self_eq_norm_sq_to_K,L.H.unit]
    simp
  apply smul_right_injective _ (Complex.ofReal_ne_zero.mpr hn)
  dsimp only
  rw [← map_smul,← hv,← (L.D.ρ σ g).integral_comp_comm,
    ← integral_mul_left_eq_self (μ:=L.D.μ) f g]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    dsimp only [f]
    rw [map_smul,L.D.rep,(hg z).1]

def harmonicSupportLower (x : K) : InvertibleAt w :=
  ⟨!![1,0;x,1],by simp [Matrix.det_fin_two]⟩

theorem harmonic_lower_stabilizer :
    ∃ R : ℕ, 2 ≤ R ∧ ∀ x : K, ‖x‖ ≤ (q^R)⁻¹ →
      ∀ σ, B.A σ ≠ 0 → L.D.ρ σ (e (harmonicSupportLower w x)) (L.h σ) = L.h σ := by
  have ct : Continuous (fun x => e (harmonicSupportLower w x)) := by
    apply L.homeo.continuous.comp (f:=fun x => projAt w (harmonicSupportLower w x))
    apply (show Continuous (projAt w) from continuous_coinduced_rng).comp
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [harmonicSupportLower] <;> fun_prop
  have he : e (harmonicSupportLower w 0) = 1 := by
    rw [show harmonicSupportLower w 0 = (⟨1,by simp⟩ : InvertibleAt w) from by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [harmonicSupportLower,Matrix.one_apply]]
    exact harmonic_level_id w L
  have ht := ct.tendsto 0
  simp only [he] at ht
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually (harmonic_test_stabilizer w L B))
  have hq : 1 < q := by exact_mod_cast one_lt_absNorm w.maximalIdeal
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr (zero_le_one.trans hq.le)) (inv_lt_one_of_one_lt₀ hq)
  obtain ⟨R,r,hr⟩ := ((eventually_ge_atTop 2).and (lim.eventually (gt_mem_nhds hε))).exists
  refine ⟨R,r,fun x hx => h ?_⟩
  rw [dist_zero_right]
  exact hx.trans_lt (by rwa [← inv_pow])

theorem harmonic_support_factor {r : ℕ} (hr : 0 < r) (m : InvertibleAt w)
    (hm : levelRep w r m) :
    ∃ (a : InvertibleAt w) (x : K), (∀ n, levelRep w n a) ∧ ‖x‖ ≤ (q^r)⁻¹ ∧
      e m = e a * e (harmonicSupportLower w x) := by
  have hu := level_lower_unit w hr hm
  have hd : m.val 1 1 ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  let x := m.val 1 0 / m.val 1 1
  let z := m.val.det / m.val 1 1
  let a : InvertibleAt w := ⟨!![z,m.val 0 1;0,m.val 1 1],by
    simp [Matrix.det_fin_two,z,show m.val 0 0 * m.val 1 1 - m.val 0 1 * m.val 1 0 ≠ 0
      from by simpa only [Matrix.det_fin_two] using m.prop,hd]⟩
  have hz : ‖z‖ = 1 := by rw [show z = m.val.det / m.val 1 1 from rfl,norm_div,hu,hm.1,div_one]
  refine ⟨a,x,?_,by simpa [x,norm_div,hu] using hm.2.2.2.1,?_⟩
  · intro n
    simp [levelRep,a,Matrix.det_fin_two,norm_mul,hz,hu,hm.2.2.1]
  rw [← L.H.mul]
  apply congrArg L.H.e
  apply congrArg (projAt w)
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [a,z,x,harmonicSupportLower,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two,hd]
  all_goals field_simp

include A in
theorem harmonic_spectral_support :
    ∃ R : ℕ, 2 ≤ R ∧ (∀ σ, B.A σ ≠ 0 → (A.label σ).1 ≤ R) ∧
      PGLBiInvariant (originalLevel w L A.family R)
        (originalAt w (replaceTest w L B) ∘ (pglAtHomeo w).symm) := by
  obtain ⟨R,hr,hs⟩ := harmonic_lower_stabilizer w L B
  have bound (σ) (hn : B.A σ ≠ 0) : (A.label σ).1 ≤ R := by
    have inv : L.h σ ∈ invariantSpace L.D (A.family.levels R) σ := by
      intro g hg
      obtain ⟨m,hm,rfl⟩ := (A.family.member R g).mp hg
      obtain ⟨a,x,ha,hx,he⟩ := harmonic_support_factor w L (by omega : 0 < R) m hm
      change L.D.ρ σ (e m) _ = _
      rw [he,L.D.rep,hs x hx σ hn]
      have fixed := family_shell_fixed w L.D L.ψ L.P L.h L.H A.label A.x A.family
        (max 2 (A.label σ).1) (le_max_left _ _) σ (le_max_right _ _)
      exact fixed _ ((A.family.member _ _).mpr ⟨a,ha _,rfl⟩)
    letI := A.family.finite R σ
    have hp : 0 < Module.finrank ℂ (invariantSpace L.D (A.family.levels R) σ) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨L.h σ,inv⟩,fun h => (norm_ne_zero_iff.mp ((L.H.unit σ).trans_ne one_ne_zero))
          (congrArg Subtype.val h)⟩
    rw [A.family.dim] at hp
    omega
  exact ⟨R,hr,bound,original_invariant w (replaceTest w L B) A.family R hr bound⟩

theorem harmonic_full_support (E : Finset (FinitePlace F))
    (M : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (J : ∀ w h, MixedFamily w (M w h))
    (T : ∀ w h, SpectralTest (M w h).D (M w h).h) :
    ∃ D : WWLevelData E mixedTraceChar (fun w h => replaceTest w (M w h) (T w h)),
      D.FullSupport ∧ ∀ v : ↥E, D.label v = (J v.val v.property).label ∧
        D.x v = (J v.val v.property).x := by
  choose R large sup _ using fun v : ↥E =>
    harmonic_spectral_support v.val (M v.val v.property) (J v.val v.property) (T v.val v.property)
  let D : WWLevelData E mixedTraceChar (fun w h => replaceTest w (M w h) (T w h)) := {
    label := fun v => (J v.val v.property).label
    x := fun v => (J v.val v.property).x
    family := fun v => (J v.val v.property).family
    R := R
    large := large }
  exact ⟨D,sup,fun _ => ⟨rfl,rfl⟩⟩

end QuadraticTwists.Hilbert.Hecke
