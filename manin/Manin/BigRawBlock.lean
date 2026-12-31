import Manin.BigRawTilt
import Manin.BigAdelicInput
import Manin.BigIntegralInput
import Manin.BigSupport

/-! Proposition 11.1. A presentation for one finite set of tests.
All local groups, measures, heights and projections are fixed as the
exceptional set is enlarged. The listing and the data of the good
places may depend on that set. -/
namespace Manin
open MeasureTheory Filter Topology Set IsDedekindDomain
open scoped NumberField BoundedContinuousFunction

variable {K : Type} [Field K] [NumberField K] {A Ω : Type} [Fintype A]
    {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    (ℓ κ : J → ℝ) (F : ↥(bigCritical ℓ κ) → Type) [∀ j, Field (F j)]
    [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    {X : Ω → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
    [∀ i, IsTopologicalGroup (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {Y : Type*} [MeasurableSpace Y]

def BigRawBlock (K A : Type) [Field K] [NumberField K] [Fintype A] [∀ j, Algebra K (F j)]
    (ρ : ↥(bigCritical ℓ κ) → ℝ) (ζ : ↥(bigCritical ℓ κ) → Ω → ℝ)
    (dx μ : ∀ i, Measure (X i)) (u : ∀ i, X i → J → ℝ)
    (dy : Measure Y) (w : Y → J → ℝ) (π : ∀ i, Y → X i) (t : Finset Ω) : Prop :=
  ∃ (S : Finset (HeightOneSpectrum (𝓞 K))) (V : ℕ → HeightOneSpectrum (𝓞 K))
    (e : ((↥S ⊕ A) ⊕ ℕ) ≃ Ω) (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v),
    let g := fun n => e (.inr n)
    let b := fun j => e (.inl j)
    ∃ (R : ∀ n, Set (X (g n))) (m : Measure ↥(restrictedSpace R))
      (p : ↥(restrictedSpace R) × (∀ j, X (b j)) → Y) (ε : ℝ),
      Function.Injective V ∧ (∀ n, g n ∉ t) ∧
      (∀ j, FieldCountInput (primeModulus (F j) S) (ρ j)) ∧
      (∀ j s, ζ j (e s) = bigFieldZeta (F j) V s) ∧
      (∀ n, IsOpen (R n)) ∧ (∀ n, dx (g n) (R n) = 1) ∧
      (∀ n a, m.map (bigInitialMul R n a) = m) ∧ m (bigStage R 0) = 1 ∧
      (∀ n x, 0 ≤ u (g n) x) ∧ (∀ n, ∀ x ∈ R n, u (g n) x = 0) ∧
      0 < ε ∧ LocalEstimate (placeNorm V) ε (fun j => fieldRow (F j) hcov)
        (fun n => μ (g n)) (fun n x => bigHeightProjection ℓ κ (u (g n) x)) (fun _ _ => 1) ∧
      Measurable p ∧ dy = (m.prod (Measure.pi (fun j => dx (b j)))).map p ∧
      (∀ x, w (p x) = (∑' n, u (g n) (x.1.val n)) + ∑ j, u (b j) (x.2 j)) ∧
      ∀ x j, π (b j) (p x) = x.2 j

variable {ℓ κ F} {ρ : ↥(bigCritical ℓ κ) → ℝ} {ζ : ↥(bigCritical ℓ κ) → Ω → ℝ}
    {dx μ : ∀ i, Measure (X i)} [∀ i, (dx i).IsMulLeftInvariant]
    [∀ i, SigmaFinite (dx i)] [∀ i, IsFiniteMeasure (μ i)]
    {u : ∀ i, X i → J → ℝ} {dy : Measure Y} {w : Y → J → ℝ}
    {H : Y → ℝ} {π : ∀ i, Y → X i}

theorem big_raw_block (hℓ : ∀ j, 0 < ℓ j) (hH : ∀ y, 0 < H y) (hm : Measurable H)
    (hw : Measurable w) (hr : ∀ j, ∃ r : ℝ, ∀ g, r ≤ w g j)
    (hh : ∀ g, Real.log (H g) = ∑ j, ℓ j * w g j)
    (hu : ∀ i, Measurable (u i)) (hπ : ∀ i, Measurable (π i))
    (hi : ∀ i, Integrable (fun x => bigLocalPower ℓ κ (u i x)) (dx i))
    (hμ : ∀ i, μ i = bigBaseWeight ℓ κ (dx i) (u i))
    (hpos : ∀ i, 0 < (μ i).real univ)
    (t : Finset Ω) (f : ∀ i, X i →ᵇ ℝ)
    (d : BigRawBlock ℓ κ F K A ρ ζ dx μ u dy w π t) :
    BigAngularInput ℓ κ ρ ζ (fun i => (μ i).real univ) dy H ∧
    ∃ T : Ω → ℝ, (∀ i ∉ t, T i = (μ i).real univ) ∧ (∀ i ∈ t, T i = ∫ x, f i x ∂μ i) ∧
      BigTestAngular dy H (fun y => ∏ i ∈ t, f i (π i y)) (bigA ℓ κ) (bigB ℓ κ)
        (bigLeading ρ T ζ * bigSliceMass ℓ κ) := by
  obtain ⟨S,V,e,hcov,d⟩ := d
  let g := fun n => e (.inr n)
  let b := fun j => e (.inl j)
  obtain ⟨R,m,p,ε,hV,ht,hc,hζ,ho,hbox,hinv,hall,hn,h0,hε,he,hp,hy,hsum,hcoord⟩ := d
  have hu' (i) : Measurable (fun x => bigHeightProjection ℓ κ (u i x)) :=
    (bigHeightProjection ℓ κ).continuous.measurable.comp (hu i)
  have hgood : BigIntegralInput (fun n => μ (g n)) R
      (fun n x => bigHeightProjection ℓ κ (u (g n) x)) := by
    refine ⟨fun _ => inferInstance,?_,fun i => (ho i).measurableSet,fun i => hu' _,
      fun n x => big_projection_nonneg κ hℓ (hn n x),?_⟩
    · intro n
      rw [hμ,bigBaseWeight,bumpMeasure,withDensity_apply _ (ho n).measurableSet]
      have ha : ∀ᵐ x ∂(dx (g n)).restrict (R n),
          ENNReal.ofReal ((Real.exp (∑ j, ℓ j * u (g n) x j)) ^ (-bigA ℓ κ)) = 1 := by
        filter_upwards [ae_restrict_mem (ho n).measurableSet] with x hx
        simp [g,h0 n x hx]
      rw [lintegral_congr_ae ha,setLIntegral_const,hbox,one_mul]
    · intro n x hx
      rw [h0 n x hx,map_zero]
  have hne := big_integral_hp hgood
  have ha := big_integral_ha hgood (placeNorm V) ε
  have htilt := big_raw_tilt ℓ κ (fun n => dx (g n)) ho hbox hinv hall
    (fun n => hu (g n)) h0 (fun n => hi (g n)) (fun n => hμ (g n)) hne
    (summable_prime_reference_errors hV hε ha)
    (fun j => dx (b j)) (fun j => hu (b j)) (fun j => hi (b j)) (ν := fun j => μ (b j))
    (fun j => hμ (b j)) hp hy hm hh hsum
  have hproject : (fun y => bigHeightProjection ℓ κ (w y)) ∘ p =
      fun x => (∑' n, bigHeightProjection ℓ κ (u (g n) (x.1.val n))) +
        ∑ j, bigHeightProjection ℓ κ (u (b j) (x.2 j)) := by
    funext x
    rw [Function.comp_apply,hsum]
    exact big_projected_sum ℓ κ (fun j => u (b j)) h0 x
  refine ⟨big_adelic_input ℓ κ F hV hcov hc hne hgood.hR hε ha hgood.hu hgood.hn hgood.h0
    (fun j => hu' (b j)) he hℓ hH hm hw hr hh hp htilt hproject e hζ hpos
    (fun _ => rfl) (fun _ => rfl),?_⟩
  obtain ⟨φ,C,T,hφ,hC,hf,hbf,hweight,hT,hU,hoff,hon⟩ := big_support e t π p μ f hπ hcoord ht
  exact ⟨T,hoff,hon,big_adelic_test ℓ κ F hV hcov hc hne hgood.hR hε ha hgood.hu hgood.hn
    hgood.h0 (fun j => hu' (b j)) he hℓ hH hm hw hr hh hp htilt hproject e hζ
    hφ hC hf hbf hweight hT hU⟩

end Manin
