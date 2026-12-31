import Manin.NilPlaces
import Manin.NilGood
import Manin.NilFactors

/-! Corollary 6.4. A presentation of the group in the coordinates of
Lemma 3.3. The place measures and all local functions are fixed. The
exceptional set and enumeration may vary with the finite set of tests. -/

namespace Manin
open MeasureTheory Set IsDedekindDomain
open scoped NumberField NNReal

variable {K : Type} [Field K] [NumberField K] {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]

abbrev NilPlace (K : Type) [Field K] (T : Type) := HeightOneSpectrum (𝓞 K) ⊕ T

variable {X : NilPlace K T → Type} [∀ v, MeasurableSpace (X v)]
    {Y : NilPlace K T → Type*} [∀ v, MeasurableSpace (Y v)]
    {D : Type*} [MeasurableSpace D]

/-- Raw local measures on the open orbit correspond to inverse-height
weighted Haar measures. Only the measures on the compactification carry
the convergence factor. -/
noncomputable def nilCorrected (m : ∀ v, Measure (X v)) (η : ∀ v, X v → Y v)
    (v : NilPlace K T) : Measure (Y v) :=
  (nilArtin F v)⁻¹ • (m v).map (η v)

/-- The restricted product identification includes the actual measure
identity and the decomposition of the height. The coefficient of the
open orbit is one. -/
def NilPresentation (ρ : I → ℝ) (m : ∀ v, Measure (X v)) [∀ v, IsFiniteMeasure (m v)] (η : ∀ v, X v → Y v)
    (w : ∀ v, X v → I → ℝ) (ν : Measure D) (u : D → I → ℝ)
    (y : D → (∀ v, Y v)) (s : Finset (NilPlace K T)) : Prop :=
  ∃ (S : Finset (HeightOneSpectrum (𝓞 K))) (V : ℕ → HeightOneSpectrum (𝓞 K))
    (hV : Function.Injective V) (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v),
    let e := nilPlaceEquiv T hV hcov
    let g := fun n => e (.inr n)
    let b := fun j => e (.inl j)
    ∃ (R : ∀ n, Set (X (g n))) (hp : ∀ n, m (g n) (R n) ≠ 0) (hR : ∀ n, MeasurableSet (R n))
      (hg : PlaceData F hcov (fun _ => .trivial) (fun n => m (g n)) R (fun n => w (g n))
        (fun _ _ => 1))
      (p : ↥(restrictedSpace R) × (∀ j, X (b j)) → D),
      (∀ j, FieldCountInput (primeModulus (F j) S) (ρ j)) ∧
      (∀ n, g n ∉ s) ∧ (∀ n x, 0 ≤ w (g n) x) ∧ Measurable p ∧
      ν = ((restrictedMeasure hp hR (summable_of_placeData F hcov _ hV hg)).prod
        (Measure.pi (fun j => m (b j)))).map p ∧
      u ∘ p = (fun z => (∑' n, w (g n) (z.1.val n)) + ∑ j, w (b j) (z.2 j)) ∧
      (∀ z j, y (p z) (b j) = η (b j) (z.2 j)) ∧
      (∀ z n, y (p z) (g n) = η (g n) (z.1.val n))

variable [∀ v, TopologicalSpace (Y v)] [∀ v, BorelSpace (Y v)] [∀ v, CompactSpace (Y v)]
    {ρ : I → ℝ} {m : ∀ v, Measure (X v)} [∀ v, IsFiniteMeasure (m v)] {η : ∀ v, X v → Y v}
    {w : ∀ v, X v → I → ℝ} {ν : Measure D} {u : D → I → ℝ}
    {y : D → (∀ v, Y v)} {s : Finset (NilPlace K T)} {pX : ℝ≥0}

theorem nil_model_of_presentation (hpX : (pX : ℝ) = ∏ j, ρ j)
    (hη : ∀ v, Measurable (η v)) (hw : ∀ v, Measurable (w v))
    (h : NilPresentation F ρ m η w ν u y s)
    (φ : ∀ v, C(Y v,ℂ)) (hφ : ∀ v ∉ s, ∀ z, φ v z = 1) :
    ProductModel (K := K) T F (0 : ℤ →+ (I → ℤ)) 0 ν u
      (fun g => ∏ v ∈ s, φ v (y g v))
      ((pX : ℂ) * ∏' v, ∫ z, φ v z ∂nilCorrected F m η v) := by
  obtain ⟨S,V,hV,hcov,h⟩ := h
  let e := nilPlaceEquiv T hV hcov
  let g := fun n => e (.inr n)
  let b := fun j => e (.inl j)
  obtain ⟨R,hp,hR,hg,p,hc,hs,hn,hp',hν,hu,hb,_⟩ := h
  choose C hC using fun j => isCompact_univ.exists_bound_of_continuousOn
    (φ (b j)).continuous.continuousOn
  refine ⟨S,V,hV,hcov,fun _ => .trivial,ρ,fun n => X (g n),fun n => inferInstance,
    fun n => m (g n),fun n => inferInstance,R,hp,hR,fun n => w (g n),fun _ _ => 1,hg,
    fun j => X (b j),fun j => inferInstance,fun j => m (b j),fun j => inferInstance,
    fun j => w (b j),fun j x => φ (b j) (η (b j) x),fun _ _ => 1,C,p,1,hc,
    fun _ => True.intro,fun j => by simp,fun n => hw _,hn,fun _ => measurable_const,
    fun _ _ => norm_one, fun j => hw _,fun j => ?_, fun _ _ => norm_one,
    fun j x => hC j _ (mem_univ _), hp', ?_,hu,?_,fun _ => ?_⟩
  · exact ((φ (b j)).continuous.measurable.comp (hη _)).mul measurable_const
  · rw [one_smul]
    exact hν
  · funext z
    simp only [Function.comp_apply,tprod_one,one_mul,mul_one]
    rw [nil_exceptional_product e hs hφ]
    exact Finset.prod_congr rfl fun j _ => congrArg (φ (b j)) (hb z j)
  · refine nil_productFactors F e (μ := nilCorrected F m η) (φ := φ) (ρ := ρ)
      (by simpa using hpX) ?_ ?_
    · intro j
      simpa only [mul_one] using nil_factor_integral (ν := m (b j)) (hη (b j)) (φ (b j))
        (nilArtin_inverse hV hcov F (.inl j)) (m := nilCorrected F m η (b j)) rfl
    · intro n
      have hq := nil_factor_integral (ν := m (g n)) (hη (g n)) (φ (g n))
        (nilArtin_inverse hV hcov F (.inr n)) (m := nilCorrected F m η (g n)) rfl
      simpa only [g, hφ (e (.inr n)) (hs n)] using hq

end Manin
