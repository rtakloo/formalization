import HilbertHarmonicJointAuxiliary
import HilbertHarmonicBoxSpectral

/-! §29, 7016–7021. Full sequence means and box fractions on original rows. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Arithmetic.Transfer QuadraticTwists.Typical
open scoped Classical InnerProductSpace nonZeroDivisors
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel adelicMeas adelicBorel
  projMeas projBorel localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 300000
variable {F ι : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
variable [IsTotallyReal F]
variable (E : Finset (FinitePlace F)) (Y₀ : ∀ w : FinitePlace F, HarmonicKirillovData w)
local notation "L" => (fun w => harmonicKirillovPlace w (Y₀ w))
local notation "Y" => AdeleRing (𝓞 F) F
variable (x : ∀ w, ι → (harmonicKirillovPlace w (Y₀ w)).D.Ω)
    (D : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y₀ w)))
local notation "lab" => (fun w i => MixedFamily.label (D w) (x w i))

local notation "I₂" => Set.Icc (-2:ℝ) 2
set_option maxRecDepth 5000

theorem harmonic_mean_box {T : Type} [Fintype T] (ρ : ℕ → Finset ι)
    (y : ℕ → ι → T → I₂) (q : T → ℕ) (hq : ∀ v, 2 ≤ q v)
    (mean : ∀ f : C((T → I₂),ℝ),
      Tendsto (fun n => ∑ i ∈ ρ n, (1 / (ρ n).card : ℝ) * f (y n i)) atTop
        (𝓝 (∫ z, f z ∂Measure.pi fun v => harmonicModel (q v))))
    (lo hi : T → ℝ) (hlh : ∀ v, lo v < hi v) (hlo : ∀ v, -2 ≤ lo v)
    (hhi : ∀ v, hi v ≤ 2) (J : T → Set I₂)
    (inner : ∀ v, ∀ u : I₂, lo v < u.val → u.val < hi v → u ∈ J v)
    (outer : ∀ v, ∀ u ∈ J v, lo v ≤ u.val ∧ u.val ≤ hi v) :
    let S := Set.pi Set.univ J
    let ν := Measure.pi fun v => harmonicModel (q v)
    0 < ν.real S ∧ Tendsto (fun n =>
      (((ρ n).filter (fun i => y n i ∈ S)).card : ℝ) / (ρ n).card) atTop (𝓝 (ν.real S)) := by
  intro S ν
  let d := fun (n : ℕ) (_ : ι) => (1 / (ρ n).card : ℝ)
  have hd (n) : ∀ i ∈ ρ n, 0 ≤ d n i := by intros; unfold d; positivity
  let μ : ℕ → Measure (T → I₂) :=
    fun n => ∑ i ∈ ρ n, ENNReal.ofReal (d n i) • Measure.dirac (y n i)
  haveI (n : ℕ) : IsFiniteMeasure (μ n) := harmonic_atomic_finite _ _ _
  have tests : ∀ p : T → Polynomial ℝ,
      Tendsto (fun n => ∫ z : (T → I₂), ∏ v, ((p v).eval (z v : ℝ))^2 ∂μ n)
        atTop (𝓝 (1 * ∫ z : (T → I₂), ∏ v, ((p v).eval (z v : ℝ))^2 ∂ν)) := by
    intro p
    let f : C((T → I₂),ℝ) := ⟨fun z => ∏ v, ((p v).eval (z v : ℝ))^2, by
      apply continuous_finset_prod
      intro v _
      exact ((p v).continuous.comp (continuous_subtype_val.comp (continuous_apply v))).pow 2⟩
    rw [one_mul]
    refine (mean f).congr' (Eventually.of_forall fun n => ?_)
    exact (harmonic_atomic_integral (ρ n) (d n) (hd n) (y n) f).symm
  haveI (v : T) : IsProbabilityMeasure (harmonicModel (q v)) := harmonic_model_probability (hq v)
  have eq : ν.real S = ∏ v, (harmonicModel (q v)).real (J v) := by
    simp only [ν,S,Measure.real,Measure.pi_pi,ENNReal.toReal_prod]
  rw [eq]
  constructor
  · exact prod_pos fun v _ => ENNReal.toReal_pos
      (harmonic_model_interval (hq v) (hlh v) (hlo v) (hhi v) (J v) (inner v) (outer v)).2.ne' (measure_ne_top _ _)
  have lim := (harmonic_box_limit μ q hq 1 zero_le_one tests lo hi hlh hlo hhi J inner outer).1
  rw [one_mul] at lim
  refine lim.congr' (Eventually.of_forall fun n => ?_)
  change (μ n).real S = _
  rw [show (μ n).real S = _ from harmonic_atomic_measure (ρ n) (d n) (hd n) (y n) S]
  simp [d,div_eq_mul_inv]

theorem harmonic_original_means
    (t : ∀ w, (L w).D.Ω → (L w).D.Ω)
    (r : P → ℕ) (hr : ∀ w ∉ E, r w = 0)
    (χ : mellinClass F →* ℂˣ) (hs : ∀ u, χ u ^ 2 = 1)
    (fc : ∀ y : Yˣ, adjointRayIdele r y → χ (y : mellinClass F) = 1)
    (V : ∀ v i, (L v).D.X i ≃ₗᵢ[ℂ] (L v).D.X (t v i))
    (inter : ∀ v a (m : InvertibleAt v) (y : Yˣ),
      (∀ j, 0 < (mellinRealUnit j y).val) → (mellinFiniteUnit v y).val = m.val.det →
      (∀ j : P, j ≠ v → mellinFiniteUnit j y = 1) →
      ∀ z, (L v).D.ρ (t v a) ((L v).H.e (projAt v m)) (V v a z) =
        (χ (y : mellinClass F)).val • V v a ((L v).D.ρ a ((L v).H.e (projAt v m)) z))
    (l : P → ℕ) (hl : ∀ v ∉ E, l v = 0)
    (γ : P → Bool) (e : P → Option Bool) (d : P → Option ℕ)
    (adm : ℕ → ι → Prop) (ρ : ℕ → Finset ι)
    (original : ∀ k i, i ∈ ρ k ↔ harmonicOriginal E l γ e d adm lab
      (fun w i => (D w).label (t w (x w i))) k i)
    (tw : ι → ι) (inv : Function.Involutive tw)
    (hp : ∀ k i, adm k i → ∀ v, x v (tw i) = t v (x v i))
    (means : let Ω := fun n => (ρ n).image tw
    ∀ T : Finset (FinitePlace F), Disjoint E T →
    ∀ θ : FinitePlace F → ℝ, (∀ w, |θ w| = 1) →
    let y : ℕ → ι → T → Set.Icc (-2:ℝ) 2 := fun _ i w =>
      Set.projIcc (-2:ℝ) 2 (by norm_num)
        (θ w.val * harmonicEigen w.val (L w.val) (D w.val) (x w.val i))
    let νT := Measure.pi fun w : T => harmonicModel (Ideal.absNorm w.val.maximalIdeal.asIdeal)
    IsProbabilityMeasure νT ∧
    ∀ f : C((T → Set.Icc (-2:ℝ) 2),ℝ),
      Tendsto (fun n => ∑ i ∈ Ω n, (1 / (Ω n).card:ℝ) * f (y n i)) atTop
        (𝓝 (∫ x, f x ∂νT)))
    (T : Finset P) (hdis : Disjoint E T) :
    let yρ := fun (_ : ℕ) i (v : T) => Set.projIcc (-2:ℝ) 2 (by norm_num)
      (harmonicEigen v.val (L v.val) (D v.val) (x v.val i))
    let ν : Measure (T → I₂) := Measure.pi fun v : T =>
      harmonicModel (Ideal.absNorm v.val.maximalIdeal.asIdeal)
    IsProbabilityMeasure ν ∧
    (∀ n, ∀ i ∈ ρ n, ∀ v : T, (yρ n i v).val =
      harmonicEigen v.val (L v.val) (D v.val) (x v.val i)) ∧
    (∀ f : C((T → I₂),ℝ),
      Tendsto (fun n => ∑ i ∈ ρ n, (1 / (ρ n).card : ℝ) * f (yρ n i)) atTop
        (𝓝 (∫ z, f z ∂ν))) ∧
    ∀ (lo hi : T → ℝ), (∀ v, lo v < hi v) → (∀ v, -2 ≤ lo v) →
      (∀ v, hi v ≤ 2) → ∀ J : T → Set I₂,
      (∀ v, ∀ u : I₂, lo v < u.val → u.val < hi v → u ∈ J v) →
      (∀ v, ∀ u ∈ J v, lo v ≤ u.val ∧ u.val ≤ hi v) →
      let S := Set.pi Set.univ J
      0 < ν.real S ∧ Tendsto (fun n =>
        (((ρ n).filter (fun i => yρ n i ∈ S)).card : ℝ) / (ρ n).card) atTop (𝓝 (ν.real S)) := by
  intro yρ measure
  obtain ⟨ν,sq,_,unit,_,val⟩ := harmonic_det_components χ hs E r hr fc
  let θ := fun v => (ν v (Units.mk0 (D v).family.a (D v).family.ne)).re
  have hθ (v) : |θ v| = 1 := by
    rcases sq_eq_one_iff.mp (sq v (Units.mk0 (D v).family.a (D v).family.ne)) with h|h <;>
      simp [θ,h]
  have aux (v) (hv : v ∉ E) (a) := harmonic_auxiliary_gram v (L v) (D v)
    (mixed_trace_exact v) a (t v a) (V v a) (ν v) (sq v) (unit v hv) (by
      intro m z
      obtain ⟨y,hy,hv',ho⟩ := adjoint_local_idele v (harmonicUnitDet (detUnit m))
      have pos : ∀ j, 0 < (mellinRealUnit j y).val := by simp [hy]
      have he := val v y pos ho
      rw [hv'] at he
      rw [inter v a m y pos (congrArg Units.val hv') ho]
      have eq : harmonicExtend (ν v) m.val.det = (χ (y : mellinClass F)).val :=
        (harmonic_extend_eval (ν v) (harmonicUnitDet (detUnit m))).trans he
      rw [eq])
  have zero (n i) (hi : i ∈ ρ n) (v : T) : ((D v.val).label (x v.val i)).1 = 0 :=
    ((original n i).mp hi).2.1 v.val |>.trans (hl _ (fun h => disjoint_left.mp hdis h v.property))
  obtain ⟨prob,tests⟩ := means T hdis θ hθ
  refine ⟨prob,?_,?_⟩
  · intro n i hi v
    have bd := (harmonic_satake_coordinate v.val (L v.val) (D v.val) _ (zero n i hi v)).1
    unfold yρ harmonicEigen
    rw [Set.projIcc_of_mem _ (abs_le.mp bd)]
  have hecke (n i) (hi : i ∈ ρ n) (v : T) : yρ n i v = Set.projIcc (-2:ℝ) 2 (by norm_num)
      (θ v.val * harmonicEigen v.val (L v.val) (D v.val) (x v.val (tw i))) := by
    rw [hp n i ((original n i).mp hi).1]
    exact congrArg (Set.projIcc (-2:ℝ) 2 (by norm_num))
      ((aux v.val (fun h => disjoint_left.mp hdis h v.property) _).2 (zero n i hi v))
  have mean (f : C((T → I₂),ℝ)) :
      Tendsto (fun n => ∑ i ∈ ρ n, (1 / (ρ n).card : ℝ) * f (yρ n i)) atTop
        (𝓝 (∫ z, f z ∂measure)) := by
    refine (tests f).congr' (Eventually.of_forall fun n => ?_)
    simp only [card_image_of_injective _ inv.injective,sum_image inv.injective.injOn]
    apply sum_congr rfl
    intro i hi
    exact congrArg (fun u => (1 / (ρ n).card : ℝ) * f u) (funext (hecke n i hi)).symm
  exact ⟨mean,harmonic_mean_box ρ yρ (fun w => Ideal.absNorm w.val.maximalIdeal.asIdeal)
    (fun w => NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.val.maximalIdeal) mean⟩

end QuadraticTwists.Hilbert.Hecke
