import Manin.HomHaarExist
import Manin.HomHaarFormula
import Manin.HomHaarModulus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-! Equation (13.4) with the kernel measure, its two invariances, the
orbit coordinates and the restriction to a fundamental domain supplied.
The density identity (13.5), the section of the orbit map and the
fundamental domain D on the kernel remain hypotheses. The group and the
stabilizer are Polish, and the stabilizer is locally compact. Both hold
for the adelic points of an affine algebraic group. The number τ is the
mass of D for the kernel measure fixed by da and by the given right Haar
measure of the stabilizer. The last part is a model in which every
hypothesis holds. -/

namespace Manin
open MeasureTheory Function
open scoped ENNReal

section Kernel
variable {H A : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H] [AddCommGroup A]
    [MeasurableSpace A] (L : H →* Multiplicative A) (da : Measure A) (muH : Measure H) (t : A → H)

/-- The kernel measure is right invariant, finite on compact sets, and
satisfies muH = da × dk in the coordinates k t(r). -/
def HomHaarNormalized (muK : Measure L.ker) : Prop :=
  IsFiniteMeasureOnCompacts muK ∧ muK.IsMulRightInvariant ∧ muH = homHaarMeasure L da muK t

open Classical in
/-- The kernel measure determined by da and muH. -/
noncomputable def homHaarKernel : Measure L.ker :=
  if h : ∃ muK, HomHaarNormalized L da muH t muK then h.choose else 0

variable [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H] [BorelSpace H]
    [TopologicalSpace A] [T1Space A] [BorelSpace A] [MeasurableAdd A] {L da muH t}
    (hL : Continuous fun h => (L h).toAdd) (ht : Measurable t)
    (hLt : ∀ r, (L (t r)).toAdd = r) [SigmaFinite da] [da.IsAddRightInvariant] (ha : da ≠ 0)
    [IsFiniteMeasureOnCompacts muH] [muH.IsMulRightInvariant] (hH : muH ≠ 0)

include hL ht hLt ha hH

theorem hom_haar_kernel_spec : HomHaarNormalized L da muH t (homHaarKernel L da muH t) := by
  have h := (hom_haar_kernel_exists_unique L hL ht hLt da ha muH hH).exists
  have h' : ∃ muK, HomHaarNormalized L da muH t muK := h
  unfold homHaarKernel
  rw [dif_pos h']
  exact h'.choose_spec

/-- Any normalized kernel measure is the chosen one. -/
theorem hom_haar_kernel_eq {muK : Measure L.ker} (h : HomHaarNormalized L da muH t muK) :
    homHaarKernel L da muH t = muK :=
  (hom_haar_kernel_exists_unique L hL ht hLt da ha muH hH).unique
    (hom_haar_kernel_spec hL ht hLt ha hH) h

omit [IsTopologicalGroup H] [BorelSpace H] [MeasurableSpace A] [BorelSpace A] [MeasurableAdd A]
  [SigmaFinite da] [da.IsAddRightInvariant] [IsFiniteMeasureOnCompacts muH] [muH.IsMulRightInvariant] ht hLt ha hH in
/-- Measures finite on compact sets of the kernel are sigma-finite. -/
theorem hom_haar_kernel_sigma (muK : Measure L.ker) [IsFiniteMeasureOnCompacts muK] :
    SigmaFinite muK := by
  have hcl : IsClosed (L.ker : Set H) := by
    have h : (L.ker : Set H) = (fun h => (L h).toAdd) ⁻¹' {0} := by
      ext h
      exact MonoidHom.mem_ker.trans toAdd_eq_zero.symm
    rw [h]
    exact isClosed_singleton.preimage hL
  haveI : LocallyCompactSpace L.ker := hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI : SecondCountableTopology L.ker :=
    TopologicalSpace.Subtype.secondCountableTopology (L.ker : Set H)
  infer_instance

end Kernel

/-- A complex period is given by two real periods. -/
theorem hom_haar_period_complex {G H A : Type*} [Group G] [Group H] [AddCommGroup A] (ι : H →* G)
    (L : H →* Multiplicative A) [MeasurableSpace L.ker] (π : Measure L.ker) {Ψ : G → ℂ} {g : G}
    (hi : Integrable (fun k : L.ker => Ψ (ι k.val * g)) π) :
    ∫ k, Ψ (ι k.val * g) ∂π =
      (homPeriod ι L π id (fun x => (Ψ x).re) g : ℂ) +
        (homPeriod ι L π id (fun x => (Ψ x).im) g : ℂ) * Complex.I :=
  (integral_re_add_im hi).symm

section Formula
variable {G H Y A : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [PolishSpace H]
    [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Y] [StandardBorelSpace Y]
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A]
    [SecondCountableTopology A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
    (ι : H →* G) (hι : Injective ι) (hιm : Measurable ι)
    (L : H →* Multiplicative A) (hL : Continuous fun h => (L h).toAdd)
    (Γ : Subgroup L.ker)
    {y : G → Y} (hy : ∀ g g', y g' = y g ↔ ∃ h, ι h * g = g')
    {σ : Y → G} (hσm : Measurable σ) (hσ : ∀ u, y (σ u) = u)
    {t : A → H} (ht : Measurable t) (hLt : ∀ r, (L (t r)).toAdd = r)
    (ν : Measure Y) [SigmaFinite ν] (da : Measure A) [da.IsAddHaarMeasure]
    (muH : Measure H) [IsFiniteMeasureOnCompacts muH] [muH.IsMulRightInvariant] (hH : muH ≠ 0)
    {D : Set L.ker} (hDm : MeasurableSet D)
    (hD : IsFundamentalDomain Γ D (homHaarKernel L da muH t))
    (hτ : homHaarKernel L da muH t D ≠ ∞)
    {a : G → A} (ham : Measurable a) (has : ∀ h g, a (ι h * g) = a g - (L h).toAdd)
    {h : G → ℝ} (hh : Measurable h) (hhΓ : ∀ γ ∈ Γ, ∀ g, h (ι γ.val * g) = h g)
    {dg : Measure G} (hdg : HomHaarDensity ι σ ν muH h dg)
    (hdgΓ : ∀ γ ∈ Γ, dg.map (fun g => ι γ.val * g) = dg)

include hι hιm hL hy hσm hσ ht hLt hH hh hhΓ hdg hdgΓ in
/-- The kernel measure has the properties used in the formula. -/
theorem hom_haar_combined_kernel (hν : ν ≠ 0) :
    SigmaFinite (homHaarKernel L da muH t) ∧
    (homHaarKernel L da muH t).IsMulRightInvariant ∧
    homHaarKernel L da muH t ≠ 0 ∧
    HomHaarDensity ι σ ν (homHaarMeasure L da (homHaarKernel L da muH t) t) h dg ∧
    ∀ γ ∈ Γ, (homHaarKernel L da muH t).map (fun k => γ * k) = homHaarKernel L da muH t := by
  have ha : da ≠ 0 := NeZero.ne da
  obtain ⟨hfin, hr, he⟩ := hom_haar_kernel_spec hL ht hLt ha hH
  haveI hs := hom_haar_kernel_sigma hL (homHaarKernel L da muH t)
  have hdg' : HomHaarDensity ι σ ν (homHaarMeasure L da (homHaarKernel L da muH t) t) h dg := by
    rwa [← he]
  refine ⟨hs, hr, fun h0 => hH ?_, hdg', fun γ hγ => ?_⟩
  · rw [he, h0, homHaarMeasure, Measure.prod_zero, Measure.map_zero]
  · exact hom_haar_kernel_unimodular ι (homHaarOrbit ι hι hιm hy hσ hσm)
      (hom_haar_orbit_apply ι hι hιm hy hσ hσm) ν hν hh L hL.measurable ht hLt da ha _ hdg' γ
      (hdgΓ γ hγ) (hhΓ γ hγ)

omit [SigmaFinite ν] in
include hι hιm hL hy hσm hσ ht hLt hH hD hdg in
/-- The rational stabilizer has a fundamental domain on the group. -/
theorem hom_haar_combined_domain :
    ∃ F : Set G, IsFundamentalDomain (homHaarRational ι L Γ) F dg := by
  obtain ⟨_, _, he⟩ := hom_haar_kernel_spec hL ht hLt (NeZero.ne da) hH
  refine ⟨_, hom_haar_domain_group ι L hL.measurable ht hLt (homHaarOrbit ι hι hιm hy hσ hσm)
    (hom_haar_orbit_apply ι hι hιm hy hσ hσm) hι ν da _ Γ hD ?_⟩
  rw [← he, hdg]
  exact withDensity_absolutelyContinuous _ _

variable [Countable Γ] {F : Set G} (hF : IsFundamentalDomain (homHaarRational ι L Γ) F dg)
    {lift : Y → A → G} (hlift : ∀ u r, y (lift u r) = u ∧ a (lift u r) = r)

include hι hιm hL hy hσm hσ ht hLt hH hDm hD hτ ham has hh hhΓ hdg hdgΓ hF hlift

/-- (13.4) for nonnegative tests. -/
theorem hom_haar_combined_nonneg {Φ : Y × A → ℝ≥0∞} {Ψ : G → ℝ≥0∞} (hΦ : Measurable Φ)
    (hΨm : Measurable Ψ) (hΨ : ∀ γ ∈ Γ, ∀ g, Ψ (ι γ.val * g) = Ψ g) :
    ∫⁻ g in F, Φ (y g, a g) * ENNReal.ofReal (Real.exp (-h g)) * Ψ g ∂dg =
      homHaarKernel L da muH t D * ∫⁻ u, ∫⁻ r, Φ (u, r) *
        homLPeriod ι L (homHaarLaw (homHaarKernel L da muH t) D) id Ψ (lift u r) ∂da ∂ν := by
  rcases eq_or_ne ν 0 with h0 | hν
  · have h1 : dg = 0 := by
      rw [hdg, h0, Measure.zero_prod, Measure.map_zero, withDensity_zero_left]
    rw [h1, h0, Measure.restrict_zero, lintegral_zero_measure, lintegral_zero_measure, mul_zero]
  · obtain ⟨hs, hr, hK, hdg', hl⟩ := hom_haar_combined_kernel ι hι hιm L hL Γ hy hσm hσ ht hLt ν
      da muH hH hh hhΓ hdg hdgΓ hν
    haveI := hom_haar_measurable_mul L.ker
    haveI := hom_haar_smul_invariant (homHaarKernel L da muH t) Γ hl
    exact hom_haar_formula_nonneg ι L hL.measurable ht hLt (homHaarOrbit ι hι hιm hy hσ hσm)
      (hom_haar_orbit_apply ι hι hιm hy hσ hσm) ν da _ hι hy hσ hσm ham has hl hDm hD
      (hD.measure_ne_zero hK) hτ hh hhΓ hdg' hF hlift hΦ hΨm hΨ

/-- (13.4) for absolutely integrable complex tests. -/
theorem hom_haar_combined_integral {Φ : Y × A → ℂ} {Ψ : G → ℂ} (hΦ : Measurable Φ)
    (hΨm : Measurable Ψ) (hΨ : ∀ γ ∈ Γ, ∀ g, Ψ (ι γ.val * g) = Ψ g)
    (hi : IntegrableOn (fun g => Real.exp (-h g) • (Φ (y g, a g) * Ψ g)) F dg) :
    ∫ g in F, Real.exp (-h g) • (Φ (y g, a g) * Ψ g) ∂dg =
      (homHaarKernel L da muH t D).toReal • ∫ u, ∫ r, Φ (u, r) *
        (∫ k, Ψ (ι k.val * lift u r) ∂homHaarLaw (homHaarKernel L da muH t) D) ∂da ∂ν := by
  rcases eq_or_ne ν 0 with h0 | hν
  · have h1 : dg = 0 := by
      rw [hdg, h0, Measure.zero_prod, Measure.map_zero, withDensity_zero_left]
    rw [h1, h0, Measure.restrict_zero, integral_zero_measure, integral_zero_measure, smul_zero]
  · obtain ⟨hs, hr, hK, hdg', hl⟩ := hom_haar_combined_kernel ι hι hιm L hL Γ hy hσm hσ ht hLt ν
      da muH hH hh hhΓ hdg hdgΓ hν
    haveI := hom_haar_measurable_mul L.ker
    haveI := hom_haar_smul_invariant (homHaarKernel L da muH t) Γ hl
    exact hom_haar_formula_integral ι L hL.measurable ht hLt (homHaarOrbit ι hι hιm hy hσ hσm)
      (hom_haar_orbit_apply ι hι hιm hy hσ hσm) ν da _ hι hy hσ hσm ham has hl hDm hD
      (hD.measure_ne_zero hK) hτ hh hhΓ hdg' hF hlift hΦ hΨm hΨ hi

/-- (13.4) for a real test on the group, with the period homPeriod. -/
theorem hom_haar_combined_real {Φ : Y × A → ℂ} {Ψ : G → ℝ} (hΦ : Measurable Φ)
    (hΨm : Measurable Ψ) (hΨ : ∀ γ ∈ Γ, ∀ g, Ψ (ι γ.val * g) = Ψ g)
    (hi : IntegrableOn (fun g => Real.exp (-h g) • (Φ (y g, a g) * (Ψ g : ℂ))) F dg) :
    ∫ g in F, Real.exp (-h g) • (Φ (y g, a g) * (Ψ g : ℂ)) ∂dg =
      (homHaarKernel L da muH t D).toReal • ∫ u, ∫ r, Φ (u, r) *
        (homPeriod ι L (homHaarLaw (homHaarKernel L da muH t) D) id Ψ (lift u r) : ℂ)
          ∂da ∂ν := by
  have h1 := hom_haar_combined_integral ι hι hιm L hL Γ hy hσm hσ ht hLt ν da muH hH hDm hD hτ
    ham has hh hhΓ hdg hdgΓ hF hlift hΦ (Ψ := fun g => (Ψ g : ℂ))
    (Complex.measurable_ofReal.comp hΨm) (fun γ hγ g => congrArg Complex.ofReal (hΨ γ hγ g)) hi
  simp only [integral_complex_ofReal] at h1
  exact h1

/-- (13.4) for complex tests, with the two real periods homPeriod of the
real and imaginary parts. -/
theorem hom_haar_combined_complex {Φ : Y × A → ℂ} {Ψ : G → ℂ} (hΦ : Measurable Φ)
    (hΨm : Measurable Ψ) (hΨ : ∀ γ ∈ Γ, ∀ g, Ψ (ι γ.val * g) = Ψ g)
    (hi : IntegrableOn (fun g => Real.exp (-h g) • (Φ (y g, a g) * Ψ g)) F dg) :
    ∫ g in F, Real.exp (-h g) • (Φ (y g, a g) * Ψ g) ∂dg =
      (homHaarKernel L da muH t D).toReal • ((∫ u, ∫ r, Φ (u, r) *
        (homPeriod ι L (homHaarLaw (homHaarKernel L da muH t) D) id
          (fun g => (Ψ g).re) (lift u r) : ℂ) ∂da ∂ν) +
        (∫ u, ∫ r, Φ (u, r) * (homPeriod ι L (homHaarLaw (homHaarKernel L da muH t) D) id
          (fun g => (Ψ g).im) (lift u r) : ℂ) ∂da ∂ν) * Complex.I) := by
  have hΨr : Measurable fun g => (Ψ g).re := Complex.measurable_re.comp hΨm
  have hΨi : Measurable fun g => (Ψ g).im := Complex.measurable_im.comp hΨm
  have hb : Measurable fun g => (y g, a g) :=
    (hom_haar_orbit_measurable ι (homHaarOrbit ι hι hιm hy hσ hσm)
      (hom_haar_orbit_apply ι hι hιm hy hσ hσm) hy hσ).prodMk ham
  have hpart : ∀ ψ : G → ℝ, Measurable ψ → (∀ g, |ψ g| ≤ ‖Ψ g‖) →
      IntegrableOn (fun g => Real.exp (-h g) • (Φ (y g, a g) * (ψ g : ℂ))) F dg := by
    intro ψ hψ hle
    refine Integrable.mono hi ?_ (Filter.Eventually.of_forall fun g => ?_)
    · exact (hh.neg.exp.smul ((hΦ.comp hb).mul
        (Complex.measurable_ofReal.comp hψ))).aestronglyMeasurable
    · rw [norm_smul, norm_smul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs (ψ g)]
      gcongr
      exact hle g
  have hr := hpart _ hΨr fun g => Complex.abs_re_le_norm (Ψ g)
  have hj := hpart _ hΨi fun g => Complex.abs_im_le_norm (Ψ g)
  have h1 := hom_haar_combined_real ι hι hιm L hL Γ hy hσm hσ ht hLt ν da muH hH hDm hD hτ
    ham has hh hhΓ hdg hdgΓ hF hlift hΦ hΨr (fun γ hγ g => by rw [hΨ γ hγ g]) hr
  have h2 := hom_haar_combined_real ι hι hιm L hL Γ hy hσm hσ ht hLt ν da muH hH hDm hD hτ
    ham has hh hhΓ hdg hdgΓ hF hlift hΦ hΨi (fun γ hγ g => by rw [hΨ γ hγ g]) hj
  rw [smul_add, ← smul_mul_assoc, ← h1, ← h2, ← integral_mul_const,
    ← integral_add hr (hj.mul_const Complex.I)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  change Real.exp (-h g) • (Φ (y g, a g) * Ψ g) =
    Real.exp (-h g) • (Φ (y g, a g) * ((Ψ g).re : ℂ)) +
      Real.exp (-h g) • (Φ (y g, a g) * ((Ψ g).im : ℂ)) * Complex.I
  rw [smul_mul_assoc, ← smul_add, mul_assoc, ← mul_add, Complex.re_add_im]

end Formula

/-! A model. The stabilizer is the plane, its logarithm is the first
coordinate, Γ is the group of integers in the second coordinate, and the
group is the product of two planes. The orbit is the second plane. -/

/-- The plane, written multiplicatively. -/
def HomHaarPlane : Type := Multiplicative (ℝ × ℝ)


instance : CommGroup HomHaarPlane := inferInstanceAs (CommGroup (Multiplicative (ℝ × ℝ)))
instance : TopologicalSpace HomHaarPlane := inferInstanceAs (TopologicalSpace (ℝ × ℝ))
instance : IsTopologicalGroup HomHaarPlane :=
  inferInstanceAs (IsTopologicalGroup (Multiplicative (ℝ × ℝ)))
instance : PolishSpace HomHaarPlane := inferInstanceAs (PolishSpace (ℝ × ℝ))
instance : LocallyCompactSpace HomHaarPlane := inferInstanceAs (LocallyCompactSpace (ℝ × ℝ))
instance : MeasurableSpace HomHaarPlane := inferInstanceAs (MeasurableSpace (ℝ × ℝ))
instance : BorelSpace HomHaarPlane := inferInstanceAs (BorelSpace (ℝ × ℝ))

/-- The point (r,x) of the plane. -/
def homHaarMk (r x : ℝ) : HomHaarPlane := (r, x)

/-- Lebesgue measure on the plane. -/
noncomputable def homHaarArea : Measure HomHaarPlane := (volume : Measure (ℝ × ℝ))

instance : IsFiniteMeasureOnCompacts homHaarArea :=
  inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure (ℝ × ℝ)))
instance : SigmaFinite homHaarArea := inferInstanceAs (SigmaFinite (volume : Measure (ℝ × ℝ)))
instance : homHaarArea.IsMulRightInvariant :=
  ⟨fun g => map_add_right_eq_self ((volume : Measure ℝ).prod (volume : Measure ℝ)) g⟩

/-- The logarithm is the first coordinate. -/
def homHaarLog : HomHaarPlane →* Multiplicative ℝ :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.fst ℝ ℝ)

theorem hom_haar_plane_log (p : HomHaarPlane) :
    (homHaarLog p).toAdd = Prod.fst (α := ℝ) (β := ℝ) p := rfl

/-- The point x of the kernel. -/
def homHaarAxis (x : ℝ) : homHaarLog.ker := ⟨homHaarMk 0 x, rfl⟩

instance : BorelSpace homHaarLog.ker := Subtype.borelSpace (homHaarLog.ker : Set HomHaarPlane)

/-- The second coordinate on the kernel. -/
def homHaarSnd (k : homHaarLog.ker) : ℝ := Prod.snd (α := ℝ) (β := ℝ) k.val

theorem hom_haar_plane_ker_snd (k : homHaarLog.ker) : homHaarAxis (homHaarSnd k) = k :=
  Subtype.ext (Prod.ext (show (0 : ℝ) = Prod.fst (α := ℝ) (β := ℝ) k.val from k.property.symm) rfl)

theorem hom_haar_plane_snd_mul (k k' : homHaarLog.ker) :
    homHaarSnd (k * k') = homHaarSnd k + homHaarSnd k' := rfl

theorem hom_haar_plane_snd_zpow (x : ℝ) (n : ℤ) : homHaarSnd (homHaarAxis x ^ n) = n * x := by
  have h : homHaarSnd (homHaarAxis x ^ n) = n • x := rfl
  rw [h, zsmul_eq_mul]

theorem hom_haar_plane_snd_continuous : Continuous homHaarSnd :=
  (continuous_snd (X := ℝ) (Y := ℝ)).comp continuous_subtype_val

theorem hom_haar_plane_ker_continuous : Continuous homHaarAxis :=
  Continuous.subtype_mk (by exact Continuous.prodMk_right (X := ℝ) (Y := ℝ) 0) _

/-- The integers in the kernel. -/
def homHaarLattice : Subgroup homHaarLog.ker := Subgroup.zpowers (homHaarAxis 1)

/-- The points of the kernel with second coordinate in [0,1). -/
def homHaarInterval : Set homHaarLog.ker := homHaarSnd ⁻¹' Set.Ico 0 1

theorem hom_haar_plane_interval : MeasurableSet homHaarInterval :=
  hom_haar_plane_snd_continuous.measurable measurableSet_Ico

/-- Length on the kernel. -/
noncomputable def homHaarLength : Measure homHaarLog.ker := (volume : Measure ℝ).map homHaarAxis

theorem hom_haar_plane_length : homHaarLength homHaarInterval = 1 := by
  rw [homHaarLength, Measure.map_apply hom_haar_plane_ker_continuous.measurable
    hom_haar_plane_interval]
  change volume (Set.Ico (0 : ℝ) 1) = 1
  rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

theorem hom_haar_plane_normalized :
    HomHaarNormalized homHaarLog volume homHaarArea (fun r => homHaarMk r 0) homHaarLength := by
  have hk := hom_haar_plane_ker_continuous.measurable
  refine ⟨⟨fun C hC => ?_⟩, ⟨fun k => ?_⟩, ?_⟩
  · rw [homHaarLength, Measure.map_apply hk hC.measurableSet]
    refine lt_of_le_of_lt (measure_mono ?_)
      (hC.image hom_haar_plane_snd_continuous).measure_lt_top
    intro x hx
    exact ⟨homHaarAxis x, hx, rfl⟩
  · have hm : Measurable fun k' : homHaarLog.ker => k' * k := (continuous_mul_right k).measurable
    rw [homHaarLength, Measure.map_map hm hk]
    conv_rhs => rw [← map_add_right_eq_self (volume : Measure ℝ) (homHaarSnd k),
      Measure.map_map hk (measurable_add_const _)]
    congr 1
    funext x
    change homHaarAxis x * k = homHaarAxis (x + homHaarSnd k)
    rw [← hom_haar_plane_ker_snd (homHaarAxis x * k)]
    rfl
  · have hm : Measurable fun x : ℝ × homHaarLog.ker => x.2.val * homHaarMk x.1 0 :=
      (measurable_subtype_coe.comp measurable_snd).mul
        ((Continuous.prodMk_left (X := ℝ) (Y := ℝ) 0).measurable.comp measurable_fst)
    have hp := Measure.map_prod_map (volume : Measure ℝ) (volume : Measure ℝ) measurable_id hk
    rw [Measure.map_id] at hp
    rw [homHaarMeasure, homHaarLength, hp, Measure.map_map hm (measurable_id.prodMap hk)]
    have hid : ((fun x : ℝ × homHaarLog.ker => x.2.val * homHaarMk x.1 0) ∘
        Prod.map id homHaarAxis) =
        (id : ℝ × ℝ → ℝ × ℝ) := by
      funext x
      exact Prod.ext (zero_add x.1) (add_zero x.2)
    rw [hid]
    exact Measure.map_id.symm

theorem hom_haar_plane_domain (μ : Measure homHaarLog.ker) :
    IsFundamentalDomain homHaarLattice homHaarInterval μ := by
  refine IsFundamentalDomain.mk'
    hom_haar_plane_interval.nullMeasurableSet fun k => ?_
  have hs : ∀ n : ℤ, homHaarSnd (homHaarAxis 1 ^ n * k) = n + homHaarSnd k := fun n => by
    rw [hom_haar_plane_snd_mul, hom_haar_plane_snd_zpow, mul_one]
  refine ⟨⟨homHaarAxis 1 ^ (-⌊homHaarSnd k⌋), ⟨_, rfl⟩⟩, ?_, ?_⟩
  · change homHaarSnd (homHaarAxis 1 ^ (-⌊homHaarSnd k⌋) * k) ∈ Set.Ico 0 1
    rw [hs, Int.cast_neg]
    exact ⟨by linarith [Int.floor_le (homHaarSnd k)],
      by linarith [Int.lt_floor_add_one (homHaarSnd k)]⟩
  · rintro ⟨_, n, rfl⟩ hn
    change homHaarSnd (homHaarAxis 1 ^ n * k) ∈ Set.Ico 0 1 at hn
    rw [hs] at hn
    have h1 : ⌊homHaarSnd k⌋ = -n := by
      rw [Int.floor_eq_iff, Int.cast_neg]
      exact ⟨by linarith [hn.1], by linarith [hn.2]⟩
    apply Subtype.ext
    change homHaarAxis 1 ^ n = homHaarAxis 1 ^ (-⌊homHaarSnd k⌋)
    rw [h1, neg_neg]

theorem hom_haar_plane_infinite : Infinite homHaarLattice := by
  refine Infinite.of_injective (fun n : ℤ => (⟨homHaarAxis 1 ^ n, ⟨n, rfl⟩⟩ : homHaarLattice))
    fun m n h => ?_
  have h1 := congrArg (fun k : homHaarLattice => homHaarSnd k.val) h
  simp only [hom_haar_plane_snd_zpow, mul_one, Int.cast_inj] at h1
  exact h1



/-- The density of the model for an exponent pulled back from the orbit. -/
noncomputable def homHaarModel (c : HomHaarPlane → ℝ) : Measure (HomHaarPlane × HomHaarPlane) :=
  ((homHaarArea.prod homHaarArea).map fun p => MonoidHom.inl HomHaarPlane HomHaarPlane p.2 *
    MonoidHom.inr HomHaarPlane HomHaarPlane p.1).withDensity
      fun g => ENNReal.ofReal (Real.exp (c g.2))

/-- All hypotheses of hom_haar_combined_nonneg hold in the model, for any
measurable exponent on the orbit, with Γ infinite, L onto, an infinite
orbit and τ = 1. -/
theorem hom_haar_model {c : HomHaarPlane → ℝ} (hc : Measurable c) :
    Infinite homHaarLattice ∧ Surjective homHaarLog ∧ Infinite HomHaarPlane ∧
    homHaarKernel homHaarLog volume homHaarArea (fun r => homHaarMk r 0) homHaarInterval = 1 ∧
    ∃ F, IsFundamentalDomain (homHaarRational (MonoidHom.inl HomHaarPlane HomHaarPlane) homHaarLog
        homHaarLattice) F (homHaarModel c) ∧
      ∀ {Φ : HomHaarPlane × ℝ → ℝ≥0∞} {Ψ : HomHaarPlane × HomHaarPlane → ℝ≥0∞},
        Measurable Φ → Measurable Ψ →
        (∀ γ ∈ homHaarLattice, ∀ g, Ψ (MonoidHom.inl HomHaarPlane HomHaarPlane γ.val * g) = Ψ g) →
        ∫⁻ g in F, Φ (g.2, -(homHaarLog g.1).toAdd) * ENNReal.ofReal (Real.exp (-c g.2)) * Ψ g
            ∂homHaarModel c =
          ∫⁻ u, ∫⁻ r, Φ (u, r) * homLPeriod (MonoidHom.inl HomHaarPlane HomHaarPlane) homHaarLog
            (homHaarLaw homHaarLength homHaarInterval) id Ψ (homHaarMk (-r) 0, u)
              ∂volume ∂homHaarArea := by
  let ι := MonoidHom.inl HomHaarPlane HomHaarPlane
  let σ := MonoidHom.inr HomHaarPlane HomHaarPlane
  have hι : Injective ι := fun x x' h => congrArg Prod.fst h
  have hιm : Measurable ι := measurable_id.prodMk measurable_const
  have hσm : Measurable σ := measurable_const.prodMk measurable_id
  have hL : Continuous fun p => (homHaarLog p).toAdd := continuous_fst (X := ℝ) (Y := ℝ)
  have ht : Measurable fun r => homHaarMk r 0 :=
    (Continuous.prodMk_left (X := ℝ) (Y := ℝ) 0).measurable
  have hLt : ∀ r, (homHaarLog (homHaarMk r 0)).toAdd = r := fun _ => rfl
  have hy : ∀ g g' : HomHaarPlane × HomHaarPlane, g'.2 = g.2 ↔ ∃ h, ι h * g = g' := by
    intro g g'
    constructor
    · intro h
      exact ⟨g'.1 * g.1⁻¹, Prod.ext (inv_mul_cancel_right _ _) ((one_mul _).trans h.symm)⟩
    · rintro ⟨h, rfl⟩
      exact one_mul _
  have hσ : ∀ u, (σ u).2 = u := fun _ => rfl
  have hA : homHaarArea ≠ 0 := by
    have h : (volume : Measure (ℝ × ℝ)) ≠ 0 := NeZero.ne _
    exact h
  have ha : (volume : Measure ℝ) ≠ 0 := NeZero.ne _
  have hN := hom_haar_plane_normalized
  have hK : homHaarKernel homHaarLog volume homHaarArea (fun r => homHaarMk r 0) = homHaarLength :=
    hom_haar_kernel_eq hL ht hLt ha hA hN
  have hh : Measurable fun g : HomHaarPlane × HomHaarPlane => c g.2 := hc.comp measurable_snd
  have hdg : HomHaarDensity ι σ homHaarArea homHaarArea (fun g => c g.2) (homHaarModel c) := rfl
  haveI : Countable homHaarLattice := by
    refine Surjective.countable
      (f := fun n : ℤ => (⟨homHaarAxis 1 ^ n, ⟨n, rfl⟩⟩ : homHaarLattice)) ?_
    rintro ⟨_, n, rfl⟩
    exact ⟨n, rfl⟩
  have has : ∀ h (g : HomHaarPlane × HomHaarPlane),
      -(homHaarLog (ι h * g).1).toAdd = -(homHaarLog g.1).toAdd - (homHaarLog h).toAdd := by
    intro h g
    change -(homHaarLog (h * g.1)).toAdd = _
    rw [map_mul, toAdd_mul]
    ring
  have hcΓ : ∀ k : homHaarLog.ker, ∀ g : HomHaarPlane × HomHaarPlane, c (ι k.val * g).2 = c g.2 :=
    fun k g => congrArg c (one_mul g.2)
  haveI := hN.1
  haveI := hN.2.1
  haveI := hom_haar_kernel_sigma hL homHaarLength
  have hdgΓ : ∀ γ ∈ homHaarLattice, (homHaarModel c).map (fun g => ι γ.val * g) = homHaarModel c := by
    intro γ _
    have hleft : homHaarLength.map (fun x => γ * x) = homHaarLength := by
      simp only [mul_comm γ]
      exact map_mul_right_eq_self homHaarLength γ
    refine hom_haar_group_left ι homHaarLog hL.measurable ht hLt (homHaarOrbit ι hι hιm hy hσ hσm)
      (hom_haar_orbit_apply ι hι hιm hy hσ hσm) homHaarArea volume homHaarLength hh ?_ γ hleft (hcΓ γ)
    rw [← hN.2.2]
    exact hdg
  have hD := hom_haar_plane_domain
    (homHaarKernel homHaarLog volume homHaarArea fun r => homHaarMk r 0)
  have hτ : homHaarKernel homHaarLog volume homHaarArea (fun r => homHaarMk r 0)
      homHaarInterval = 1 := by
    rw [hK, hom_haar_plane_length]
  refine ⟨hom_haar_plane_infinite, fun r => ⟨homHaarMk r.toAdd 0, rfl⟩,
    inferInstanceAs (Infinite (ℝ × ℝ)), hτ, ?_⟩
  obtain ⟨F, hF⟩ := hom_haar_combined_domain ι hι hιm homHaarLog hL homHaarLattice hy hσm hσ ht hLt
    homHaarArea volume
    homHaarArea hA hD hdg
  refine ⟨F, hF, fun {Φ Ψ} hΦ hΨm hΨ => ?_⟩
  have h := hom_haar_combined_nonneg ι hι hιm homHaarLog hL homHaarLattice hy hσm hσ ht
    hLt homHaarArea volume homHaarArea hA
    hom_haar_plane_interval hD (hτ.trans_ne ENNReal.one_ne_top)
    (a := fun g => -(homHaarLog g.1).toAdd) (hL.measurable.comp measurable_fst).neg has hh
    (fun γ _ => hcΓ γ) hdg hdgΓ hF (lift := fun u r => (homHaarMk (-r) 0, u))
    (fun u r => ⟨rfl, neg_neg r⟩) hΦ hΨm hΨ
  rw [hτ, one_mul, hK] at h
  exact h

end Manin
