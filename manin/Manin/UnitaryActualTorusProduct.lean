import Manin.UnitaryActualTorusRows
import Manin.PeyreTests
import Manin.VolumeDensity

/-! §8, Lemma 8.3 (v1 lines 2611–2664). The open-orbit product has
no global residue prefactor. At a selected character the local integrals
can use its geometric extension on the compactification. The local
Artin factors and the residue identity in (solmeas) then give precisely
the scalar in front of the Peyre integral. The first-contact estimates,
the open-orbit measure presentation and the extension are separate inputs. -/

namespace Manin

open MeasureTheory NumberField IsDedekindDomain Additive Multiplicative Filter Topology Asymptotics
open scoped Classical NNReal

variable {F : Type} [Field F] [NumberField F]
    {U : Finset (HeightOneSpectrum (𝓞 F))} {V : ℕ → HeightOneSpectrum (𝓞 F)}
    {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]
    (K : I → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Algebra F (K i)]
    {A G J : Type*} [CommGroup G] [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    (d : G →* A) (q : (∀ i, NarrowIdele (K i)) →ₜ* A)
    (hq : UnitaryBoundaryDiagonal K ≤ d.range.comap q.toMonoidHom)
    (M : (A ⧸ d.range) →ₜ* Multiplicative (J → ℝ))
    (σ : Multiplicative (J → ℝ) →ₜ* (A ⧸ d.range)) (hσ : ∀ u, M (σ u) = u)
    (θ : Additive (M.toMonoidHom.ker →ₜ* Circle))
    {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] [TopologicalSpace Z]
    [OpensMeasurableSpace Z] [CompactSpace Z]
    {ν : Measure Y} {ω : Measure Z} {u : Y → I → ℝ} {ι : Y → Z} {a : Y → A}
    {ρ : ℝ} {eχ : Z → ℂ} {φ : C(Z, ℂ)}

/-- The character on the open orbit is pulled back from the norm-one
quotient through the given logarithmic section. -/
noncomputable def unitaryTorusPhase (a : Y → A) (y : Y) : ℂ :=
  ↑((unitaryTorusExtend M σ hσ θ).toMul (QuotientGroup.mk (a y)))

/-- The local and global Artin identities in (solmeas), the underlying
Peyre measure and the finite coordinate representation of the extended
test. The open-orbit integrals use the same raw local measures. -/
def UnitaryTorusPeyre (V : ℕ → HeightOneSpectrum (𝓞 F)) (ρ : ℝ)
    (ω : Measure Z) (φ : C(Z, ℂ)) (eχ : Z → ℂ)
    (g : (↥U ⊕ T) → ℂ) (b : ℕ → ℂ) : Prop :=
  ∃ (Ω : Type) (X : Ω → Type) (_ : ∀ v, MeasurableSpace (X v))
    (μ : ∀ v, Measure (X v)) (_ : ∀ v, IsFiniteMeasure (μ v))
    (hμ : ∀ v, μ v ≠ 0) (ω₀ : ∀ v, Measure (X v))
    (pX mass : ℝ≥0) (r : (∀ v, X v) → Z)
    (e : ((↥U ⊕ T) ⊕ ℕ) ≃ Ω) (lM lX : Ω → ℝ≥0)
    (s : Finset Ω) (f : ∀ v, X v → ℂ),
    Measurable r ∧ ω = peyreMeasure pX mass r hμ ∧
    HasProd (fun v ↦ (μ v).real Set.univ) (mass : ℝ) ∧
    0 < ρ ∧ (pX : ℝ) = (∏ i, fullZetaResidue (K i)) / ρ ∧
    (∀ i, (lX (e i) : ℂ) = boundaryZeta (V := V) K i / (lM (e i) : ℂ)) ∧
    (∀ v, μ v = (lX v)⁻¹ • ω₀ v) ∧
    (∀ v ∈ s, Measurable (f v)) ∧ (∀ v ∉ s, ∀ x, f v x = 1) ∧
    Measurable eχ ∧ (∀ x, φ (r x) * eχ (r x) = ∏ v ∈ s, f v (x v)) ∧
    ∀ i, Sum.elim g b i = (lM (e i) : ℂ) * ∫ x, f (e i) x ∂ω₀ (e i)

omit [DecidableEq I] [Fintype T] [CompactSpace Z] in
/-- The open-orbit product carries no global scalar. The ratio of
residues moves the torus residue to the boundary integral. -/
theorem unitary_torus_peyre_factors {g : (↥U ⊕ T) → ℂ} {b : ℕ → ℂ}
    (h : UnitaryTorusPeyre K V ρ ω φ eχ g b) :
    ProductFactors T K V 1 (fun i ↦ fullZetaResidue (K i)) g b
      ((ρ : ℂ) * ∫ z, φ z * eχ z ∂ω) := by
  obtain ⟨Ω, X, mX, μ, mμ, hμ, ω₀, pX, mass, r, e, lM, lX, s, f, hr, hω, hmass,
    hρ, hρX, hX, hlocal, hf, h1, he, ht, hraw⟩ := h
  refine ⟨Ω, e, fun v ↦ (lM v : ℂ)⁻¹, fun v ↦ (lX v : ℂ),
    fun v ↦ ∫ x, f v x ∂ω₀ v, fun v ↦ ∫ x, f v x ∂μ v,
    ∏ i, fullZetaResidue (K i), ?_, ?_, ?_, by simp, ?_⟩
  · intro i
    dsimp only
    rw [hX, div_eq_mul_inv, mul_comm]
  · intro i
    rw [inv_inv, hraw]
  · intro v
    dsimp only
    rw [hlocal, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul,
      NNReal.coe_inv, Complex.ofReal_inv]
  · rw [hω, peyre_test_integral hμ pX hr (φ.continuous.measurable.mul he) hmass hf h1 ht,
      ← mul_assoc, ← Complex.ofReal_mul, hρX, mul_div_cancel₀ _ hρ.ne']

variable {X : ℕ → Type} [∀ n, MeasurableSpace (X n)]
    {μ : ∀ n, Measure (X n)} [∀ n, IsFiniteMeasure (μ n)] {R : ∀ n, Set (X n)}
    {w : ∀ n, X n → I → ℝ} {χ : ∀ n, X n → ℂ}
    {B : (↥U ⊕ T) → Type*} [∀ j, MeasurableSpace (B j)]
    {η : ∀ j, Measure (B j)} [∀ j, IsFiniteMeasure (η j)]
    {v : ∀ j, B j → I → ℝ} {f ξ : ∀ j, B j → ℂ} {C : (↥U ⊕ T) → ℝ}
    (hV : Function.Injective V) (hcov : ∀ s, s ∉ U ↔ ∃ n, V n = s)
    (hp : ∀ n, μ n (R n) ≠ 0) (hR : ∀ n, MeasurableSet (R n))
    (hw : ∀ n, Measurable (w n)) (hn : ∀ n x, 0 ≤ w n x)
    (h0 : ∀ n, ∀ x ∈ R n, w n x = 0) (hv : ∀ j, Measurable (v j))
    (hm : ∀ n, Measurable (χ n)) (hχ : ∀ n x, ‖χ n x‖ = 1)
    (h1 : ∀ n, ∀ x ∈ R n, χ n x = 1)
    (hf : ∀ j, Measurable (fun x ↦ f j x * ξ j x))
    (hξ : ∀ j x, ‖ξ j x‖ = 1) (hC : ∀ j x, ‖f j x‖ ≤ C j)

omit [∀ n, IsFiniteMeasure (μ n)] in
private theorem reference_error_aux (ha : ∀ n, (μ n).real (R n) = 1) :
    (fun n ↦ (μ n).real (R n) - 1) =O[atTop]
      (fun n ↦ placeNorm V n ^ (-(1 + (1 / 2 : ℝ)))) := by
  simp only [ha, sub_self]
  exact Asymptotics.isBigO_zero _ _

include hV hcov hw hm hχ in
private theorem torus_main_term_aux
    (hr : ∀ i, ValidRow (placeNorm V) (fieldRow (K i) hcov)
      (rayResidue (primeModulus (K i) U) (fullZetaResidue (K i)) : ℂ))
    (he : LocalEstimate (placeNorm V) (1 / 2) (fun i ↦ fieldRow (K i) hcov) μ w χ)
    {b : ℂ} (hb : Tendsto (fun n ↦ ∏ i ∈ Finset.range n,
      ((∫ x, χ i x ∂μ i) * rowCorrection (placeNorm V)
        (fun j ↦ fieldRow (K j) hcov) i)) atTop (𝓝 b))
    {g : (↥U ⊕ T) → ℂ} {z : ℂ}
    (hfac : ProductFactors T K V 1 (fun i ↦ fullZetaResidue (K i)) g
      (fun i ↦ ∫ x, χ i x ∂μ i) z) (L : ℂ) :
    (∏ j, g j) * (b * (∏ i, (rayResidue (primeModulus (K i) U)
      (fullZetaResidue (K i)) : ℂ)) * L) = z * L := by
  have hcontact := contactSeries_of_localEstimate (fun i ↦ (one_lt_placeNorm V i).le)
    hr hw (integrable_unit_phase hm hχ) he
  have hb' : HasProd (fun i ↦ (∫ x, χ i x ∂μ i) *
      rowCorrection (placeNorm V) (fun j ↦ fieldRow (K j) hcov) i) b := by
    have ht := hasProd_mass_of_contacts
      (fun i ↦ (rationalPrimeBelow_prime (V i)).two_le)
      (fun i ↦ rationalPrimeBelow_le_absNorm (V i)) (primeFiber_encard_le_finrank hV)
      (by norm_num : 0 < (1 / 2 : ℝ)) hcontact (b := b) (by simpa only [boxOperator_mass] using hb)
    simpa only [boxOperator_mass] using ht
  obtain ⟨Ω, e, lU, lX, raw, t, pX, hX, hraw, hlocal, hpX, hz⟩ := hfac
  have heq := normalizedFactor_eq_artin K e hX hraw hlocal
  simp_rw [rayResidue_primeModulus_complex]
  rw [normalized_main_term K hcov g _ _ hb', hz, ← artin_main_term K e hpX heq,
    NNReal.coe_one, Complex.ofReal_one, one_mul]

/-- One presentation of the global measure, height and product test at a
finite set of exceptional places. The reference set has mass one and lies
in the zero fiber. The geometric local law controls the full fiber. -/
def UnitaryTorusPresentation (ν : Measure Y) (u : Y → I → ℝ) (ι : Y → Z)
    (a : Y → A) (ρ : ℝ) (ω : Measure Z) (eχ : Z → ℂ) (φ : C(Z, ℂ)) : Prop :=
  ∃ (U : Finset (HeightOneSpectrum (𝓞 F))) (V : ℕ → HeightOneSpectrum (𝓞 F))
    (hV : Function.Injective V) (hcov : ∀ s, s ∉ U ↔ ∃ n, V n = s)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ∀ i, HeightOneSpectrum (𝓞 (K i)) → ℕ)
    (X : ℕ → Type) (_ : ∀ n, MeasurableSpace (X n)) (μ : ∀ n, Measure (X n))
    (_ : ∀ n, IsFiniteMeasure (μ n)) (R : ∀ n, Set (X n))
    (hp : ∀ n, μ n (R n) ≠ 0) (hR : ∀ n, MeasurableSet (R n))
    (ha : ∀ n, (μ n).real (R n) = 1)
    (w : ∀ n, X n → I → ℝ) (χ : ∀ n, X n → ℂ)
    (T : Type) (_ : Fintype T) (B : (↥U ⊕ T) → Type) (_ : ∀ j, MeasurableSpace (B j))
    (η : ∀ j, Measure (B j)) (_ : ∀ j, IsFiniteMeasure (η j))
    (v : ∀ j, B j → I → ℝ) (f ξ : ∀ j, B j → ℂ) (C : (↥U ⊕ T) → ℝ)
    (p : ↥(restrictedSpace R) × (∀ j, B j) → Y)
    (a₀ : ∀ i, PrimeAway (primeModulus (K i) U) → A)
    (H : ∀ i, PrimeAway (primeModulus (K i) U) → Subgroup A),
    (∀ i, UnitaryTorusWindow U (primeModulus (K i) S) (n i)
      (unitaryTorusIdele K d q M σ hσ θ i)) ∧
    (∀ i P, ∀ z ∈ H i P, (unitaryTorusExtend M σ hσ θ).toMul (QuotientGroup.mk z) = 1) ∧
    (∀ i (P : PrimeAway (primeModulus (K i) U)),
      Ideal.absNorm P.val = Ideal.absNorm (P.val.under (𝓞 F)) →
      ∀ x, NarrowUniformizer P x → a₀ i P / q (Pi.mulSingle i x) ∈ H i P) ∧
    UnitaryTorusLocalLaw K hcov μ w (fun _ _ ↦ 1) (fun _ _ ↦ 1) ∧
    UnitaryTorusLocalLaw K hcov μ w χ (fun i P ↦
      (↑((unitaryTorusExtend M σ hσ θ).toMul (QuotientGroup.mk (a₀ i P))) : ℂ)) ∧
    (∀ n, Measurable (w n)) ∧ (∀ n x, 0 ≤ w n x) ∧ (∀ n, ∀ x ∈ R n, w n x = 0) ∧
    (∀ n, Measurable (χ n)) ∧ (∀ n x, ‖χ n x‖ = 1) ∧ (∀ n, ∀ x ∈ R n, χ n x = 1) ∧
    (∀ j, Measurable (v j)) ∧ (∀ j, Measurable (fun x ↦ f j x * ξ j x)) ∧
    (∀ j x, ‖ξ j x‖ = 1) ∧ (∀ j x, ‖f j x‖ ≤ C j) ∧ Measurable p ∧
    ν = ((restrictedMeasure hp hR (by simp [ha]; exact summable_zero)).prod
      (Measure.pi η)).map p ∧
    (u ∘ p = fun y ↦ (∑' i, w i (y.1.val i)) + ∑ j, v j (y.2 j)) ∧
    (∀ y, φ (ι (p y)) * unitaryTorusPhase d M σ hσ θ a (p y) =
      (∏' i, χ i (y.1.val i)) * ∏ j, f j (y.2 j) * ξ j (y.2 j)) ∧
    (θ ∈ unitaryTorusSelected M σ hσ (R := UnitaryBoundaryClass K)
        (unitaryBoundaryClassMap K d q hq) →
      (∀ y, eχ (ι y) = unitaryTorusPhase d M σ hσ θ a y) ∧
      UnitaryTorusPeyre K V ρ ω φ eχ
        (fun j ↦ ∫ x, f j x * ξ j x ∂η j) (fun i ↦ ∫ x, χ i x ∂μ i))

omit [CompactSpace Z] in
/-- The untwisted local law bounds all translated boxes for the same
measure used in the twisted limit. At a selected character the extension
is required on the whole boundary. Outside the subgroup, no boundary
extension or Peyre comparison is needed. -/
theorem unitary_torus_product
    (hz : ∀ i, UnitaryVoight (K i)) (hk : UnitaryKato)
    (harch : ∀ i t,
      let x : A ⧸ d.range := QuotientGroup.mk (q (Pi.mulSingle i (unitaryArch (K i) t)))
      σ (M x) = x)
    (hu : Measurable u) (hι : Measurable ι) (hphase : Measurable (unitaryTorusPhase d M σ hσ θ a))
    (h : UnitaryTorusPresentation (F := F) K d q hq M σ hσ θ ν u ι a ρ ω eχ φ) :
    let D := unitaryTorusSelected M σ hσ (R := UnitaryBoundaryClass K)
      (unitaryBoundaryClassMap K d q hq)
    VolumeBoxBound ν u ∧
    ∀ ψ : (I → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun t ↦ ∫ y, φ (ι y) * unitaryTorusPhase d M σ hσ θ a y *
        ψ (u y - t) ∂ν) atTop
        (𝓝 (if θ ∈ D then (ρ : ℂ) * (∫ z, φ z * eχ z ∂ω) * ∫ x, ψ x else 0)) := by
  intro D
  obtain ⟨U, V, hV, hcov, S, n, X, mX, μ, mμ, R, hp, hR, ha, w, χ, T, mT, B, mB, η, mη,
    v, f, ξ, C, p, a₀, H, hwindow, hH, hratio, hlaw₀, hlaw, hw, hn, h0, hm, hχ, h1, hv, hf,
    hξ, hC, hπ, hν, hheight, hweight, hfac⟩ := h
  have hε : 0 < (1 / 2 : ℝ) := by norm_num
  have ha' := reference_error_aux (V := V) ha
  have hν' : ν = (1 : ℝ≥0) •
      ((restrictedMeasure hp hR (summable_prime_reference_errors hV hε ha')).prod
        (Measure.pi η)).map p := by rw [one_smul, hν]
  obtain ⟨hr₀, he₀⟩ := unitary_torus_trivial_rows K hV hcov hz hk hw
    (fun _ ↦ integrable_const _) hlaw₀
  have hrows := unitary_torus_rows K hV hcov hz hk d q hq M σ hσ harch θ
    hwindow a₀ H hH hratio hw (integrable_unit_phase hm hχ) hlaw
  unfold UnitaryTorusRows at hrows
  obtain ⟨hr, he, hs, hne⟩ := hrows
  have hb := volumeBoxBound_of_rows (ν := η) hV hp hR hε ha' hw hn h0 hv hr₀ he₀
  obtain ⟨b, hb', ht⟩ := twisted_volume_of_rows (ν := η) hV hp hR hε ha' hw hn h0 hv
    hr₀ he₀ hm hχ h1 hf hξ hC hr he
  refine ⟨volumeBoxBound_transport hπ hν' hu hheight hb, fun ψ hψ hk' ↦ ?_⟩
  have hl := tendsto_volume_transport hπ hν' hu hheight
    ((φ.continuous.measurable.comp hι).mul hphase) (funext hweight) hψ (ht ψ hψ hk')
  rw [NNReal.coe_one, Complex.ofReal_one, one_mul] at hl
  by_cases hθ : θ ∈ D
  · obtain ⟨heq, hc⟩ := hs hθ
    rw [heq] at he hb'
    have hP := unitary_torus_peyre_factors K (hfac hθ).2
    rw [funext hc, torus_main_term_aux K hV hcov hw hm hχ hr₀ he hb' hP] at hl
    rwa [if_pos hθ]
  · rw [zero_residue_factors (hne hθ)] at hl
    rwa [if_neg hθ]

/-- The same global measure and height map work for every continuous
test. The local presentations used for the product limits may vary
with the test. The uniform bound is independent of the character. -/
theorem unitary_torus_box [IsFiniteMeasure ω]
    {Ω : Type*} {L : Ω → Type*} [∀ v, TopologicalSpace (L v)]
    [∀ v, CompactSpace (L v)] [∀ v, T2Space (L v)]
    (p : ∀ v, C(Z, L v)) (hp : ∀ x y, x ≠ y → ∃ v, p v x ≠ p v y)
    (hz : ∀ i, UnitaryVoight (K i)) (hk : UnitaryKato)
    (harch : ∀ i t,
      let x : A ⧸ d.range := QuotientGroup.mk (q (Pi.mulSingle i (unitaryArch (K i) t)))
      σ (M x) = x)
    (hu : Measurable u) (hι : Measurable ι)
    (hphase : Measurable (unitaryTorusPhase d M σ hσ θ a))
    (he : θ ∈ unitaryTorusSelected M σ hσ (R := UnitaryBoundaryClass K)
        (unitaryBoundaryClassMap K d q hq) → Measurable eχ ∧ ∀ z, ‖eχ z‖ ≤ 1)
    (h : ∀ φ ∈ coordinateProducts p, UnitaryTorusPresentation (F := F) K d q hq M σ hσ θ
      ν u ι a ρ ω eχ φ)
    (ψ : (I → ℝ) → ℂ) (hc : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    let D := unitaryTorusSelected M σ hσ (R := UnitaryBoundaryClass K)
      (unitaryBoundaryClassMap K d q hq)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : C(Z, ℂ),
      (∀ t, Integrable (fun y ↦ φ (ι y) * unitaryTorusPhase d M σ hσ θ a y *
        ψ (u y - t)) ν ∧
        ‖∫ y, φ (ι y) * unitaryTorusPhase d M σ hσ θ a y * ψ (u y - t) ∂ν‖ ≤ C * ‖φ‖) ∧
      Tendsto (fun t ↦ ∫ y, φ (ι y) * unitaryTorusPhase d M σ hσ θ a y *
        ψ (u y - t) ∂ν) atTop
        (𝓝 (if θ ∈ D then (ρ : ℂ) * (∫ z, φ z * eχ z ∂ω) * ∫ x, ψ x else 0)) := by
  intro D
  have ht (f) (hf : f ∈ coordinateProducts p) :=
    unitary_torus_product (F := F) K d q hq M σ hσ θ hz hk harch hu hι hphase (h f hf)
  have hb := (ht 1 (coordinateProducts_one p)).1
  have hn (y : Y) : ‖unitaryTorusPhase d M σ hσ θ a y‖ ≤ 1 := (Circle.norm_coe _).le
  obtain ⟨c, hc', hbound⟩ := volume_test_bound hb hu hphase hn hι hc hsupp
  obtain ⟨m, T', hT, hL⟩ := exists_volume_functional hb hu hphase hn hι hc hsupp
  refine ⟨c, hc', fun φ ↦ ⟨fun t ↦ hbound t φ, ?_⟩⟩
  let e := if θ ∈ D then eχ else fun _ ↦ 0
  have he' : Measurable e ∧ ∀ z, ‖e z‖ ≤ 1 := by
    by_cases hθ : θ ∈ D
    · simpa only [e, if_pos hθ] using he hθ
    · simp [e, hθ]
  let P := boundaryFunctional ω he'.1 he'.2 ((ρ : ℂ) * ∫ x, ψ x)
  have hP (f : C(Z, ℂ)) :
      P f = if θ ∈ D then (ρ : ℂ) * (∫ z, f z * eχ z ∂ω) * ∫ x, ψ x else 0 := by
    by_cases hθ : θ ∈ D
    · rw [if_pos hθ, show P f = _ from boundaryFunctional_apply _ _ _ _ _]
      simp only [e, if_pos hθ]
      ac_rfl
    · simp [P, boundaryFunctional_apply, e, hθ]
  have htest (f) (hf : f ∈ coordinateProducts p) :
      Tendsto (fun t ↦ T' t f) atTop (𝓝 (P f)) := by
    simp only [hL, hP]
    exact (ht f hf).2 ψ hc hsupp
  simpa only [hL, hP] using
    tendsto_of_dense_test_span hT (dense_span_coordinateProducts p hp) htest φ

end Manin
