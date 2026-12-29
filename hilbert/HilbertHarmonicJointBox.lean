import HilbertHarmonicJointAuxiliary
import HilbertAdjointImageBoxLaw

/-! §22, 5114–5123. Transfer signed estimates from the twist image to the
original joint packet with its unprojected auxiliary eigenvalues. -/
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

def harmonicJointBoxLimit (Λ Χ : Type) (T : Finset P) (ρ Ω : ℕ → Finset ι)
    (Z W : ℕ → ι → ℂ) (y yρ : ℕ → ι → T → I₂) (ν : Measure (T → I₂)) (b : ℝ) : Prop :=
    ∀ (C : ℝ) (M : ℕ) (_hc : 0 ≤ C)
    (B L₁ c HD HX HU : ℝ) (_hc₀ : 0 ≤ c)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ) (A : ℝ) (_ha : 0 ≤ A)
    (_analytic : ∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (_tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        A * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (K : ℕ → ℝ) (_hK : Tendsto K atTop atTop)
    (k : ℕ → InfinitePlace F → ℕ) (m : ℕ → ι → Finset P → ℝ)
    (_rows : ∀ᶠ cut in atTop, ∀ᶠ j in atTop, adjointSignedEndpointRow (Χ:=Χ) E C M B L₁ c HD HX HU
      family full (K j) (k j) (Ω j) (m j) cut)
    (h : ℕ → ℝ)
    (_weighted : ∀ (lo hi : T → ℝ), (∀ v, lo v < hi v) → (∀ v, -2 ≤ lo v) →
      (∀ v, hi v ≤ 2) → ∀ J : T → Set I₂,
      (∀ v, ∀ u : I₂, lo v < u.val → u.val < hi v → u ∈ J v) →
      (∀ v, ∀ u ∈ J v, lo v ≤ u.val ∧ u.val ≤ hi v) →
      let S := Set.pi Set.univ J
      let d := fun R n i => m n i (adjointCutoff E R)
      0 < ν.real S ∧ ∀ᶠ R in atTop,
        Tendsto (fun n => ∑ i ∈ (Ω n).filter (fun i => y n i ∈ S), d R n i)
          atTop (𝓝 (b * ν.real S)) ∧
        Lower (fun n => ∑ i ∈ (harmonicFullEvent K h Ω Z n).filter (fun i => y n i ∈ S),
          d R n i) (b * ν.real S / 4)),
    let U := harmonicFullEvent K h ρ W
    let r := fun n => c / (∏ u, ((k n u:ℝ)-1))
    let p := fun n => 1 / ((ρ n).card:ℝ)
    (∀ (lo hi : T → ℝ), (∀ v, lo v < hi v) → (∀ v, -2 ≤ lo v) →
      (∀ v, hi v ≤ 2) → ∀ J : T → Set I₂,
      (∀ v, ∀ u : I₂, lo v < u.val → u.val < hi v → u ∈ J v) →
      (∀ v, ∀ u ∈ J v, lo v ≤ u.val ∧ u.val ≤ hi v) →
      let S := Set.pi Set.univ J
      let B := fun n => (ρ n).filter fun i => yρ n i ∈ S
      let T := fun n => (U n).filter fun i => yρ n i ∈ S
      Tendsto (fun n => r n * (B n).card) atTop (𝓝 (b * ν.real S)) ∧
      Lower (fun n => r n * (T n).card) (b * ν.real S / 4) ∧
      1/4 ≤ liminf (fun n => ((T n).card:ℝ) / (B n).card) atTop) ∧
    (∀ f : C((T → I₂),ℝ), Tendsto (fun n => ∑ i ∈ ρ n, p n * f (yρ n i))
      atTop (𝓝 (∫ z, f z ∂ν))) ∧
    (∀ f : C((T → I₂),ℝ), (∀ z, 0 ≤ f z) →
      Lower (fun n => ∑ i ∈ U n, p n * f (yρ n i)) (1/4 * ∫ z, f z ∂ν))

theorem harmonic_joint_box {Λ Χ : Type}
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
    (sep : ∀ v i b, ∀ T : (L v).D.X i ≃ₗᵢ[ℂ] (L v).D.X b,
      (∀ g z, (L v).D.ρ b g (T z) = T ((L v).D.ρ i g z)) → i = b)
    (exh : ∀ w, harmonicExhaustiveTemperedDual w (L w))
    (fell : ∀ w i, harmonicFell (L w).D i)
    (irr : ∀ w i, harmonicHilbertIrred (L w).D i)
    (bls : ∀ w i, ((D w).label (t w i)).1 ≤ max ((D w).label i).1 (2*r w))
    (l : P → ℕ) (hl : ∀ v ∉ E, l v = 0)
    (γ : P → Bool) (e : P → Option Bool) (d : P → Option ℕ)
    (compat : ∀ w ∈ E, ∃ a, ((D w).label a).1 = l w ∧
      harmonicPrescribe γ e d w ((D w).label (t w a)) ((D w).label a))
    (adm : ℕ → ι → Prop) (s₀ : ℕ → Finset ι)
    (base : ∀ k i, i ∈ s₀ k ↔ adm k i ∧ ∀ v, (lab v i).1 = l v)
    (tw : ι → ι) (inv : Function.Involutive tw)
    (hw : ∀ k i, adm k i ↔ adm k (tw i))
    (hp : ∀ k i, adm k i → ∀ v, x v (tw i) = t v (x v i))
    (G₀ : ι → ℂ → ℂ)
    (T : Finset P) (hdis : Disjoint E T) :
    let Q := harmonicJointRule E l γ e d
    let Z := fun (_ : ℕ) i => G₀ i (1/2)
    let W := fun (_ : ℕ) i => G₀ (tw i) (1/2)
    let yρ := fun (_ : ℕ) i (v : T) => Set.projIcc (-2:ℝ) 2 (by norm_num)
      (harmonicEigen v.val (L v.val) (D v.val) (x v.val i))
    ∃ ρ Ω, harmonicIndexedPacket E l γ e d adm lab
      (fun v i => (D v).label (t v (x v i))) (fun i => G₀ (tw i)) G₀ tw s₀ ρ Ω ∧
    (∀ n, ∀ i ∈ ρ n, ∀ v : T, (yρ n i v).val =
      harmonicEigen v.val (L v.val) (D v.val) (x v.val i)) ∧
    (∀ n, Ω n = (ρ n).image tw) ∧
    ∃ θ : P → ℝ, (∀ v, |θ v| = 1) ∧
    (∀ n, ∀ i ∈ ρ n, ∀ v : T,
      harmonicEigen v.val (L v.val) (D v.val) (x v.val i) =
      θ v.val * harmonicEigen v.val (L v.val) (D v.val) (x v.val (tw i))) ∧
    let y := fun (_ : ℕ) i (v : T) => Set.projIcc (-2:ℝ) 2 (by norm_num)
      (θ v.val * harmonicEigen v.val (L v.val) (D v.val) (x v.val i))
    let ν : Measure (T → I₂) := Measure.pi fun v : T =>
      harmonicModel (Ideal.absNorm v.val.maximalIdeal.asIdeal)
    let b := ∏ v ∈ E, (L v).pl.real {a | Q v (twistPair (D v).label (t v) a)}
    IsProbabilityMeasure ν ∧ 0 < b ∧
    harmonicJointBoxLimit E Λ Χ T ρ Ω Z W y yρ ν b := by
  intro Q Z W yρ
  have data := harmonic_character_relative E Y₀ D t r hr χ hs fc V inter sep exh fell irr bls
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
  let lab' := fun v i => (D v).label (t v (x v i))
  obtain ⟨ρ,Ω,index⟩ := harmonic_index_sets E l γ e d adm lab lab' (fun i => G₀ (tw i)) G₀ tw
    s₀ hl base inv hw (fun k i hi v => congrArg (D v).label (hp k i hi v))
    (by
      intro k i hi v hv
      change ((D v).label (x v (tw i))).1 = _
      rw [hp k i hi v]
      exact (aux v hv _).1) (fun _ _ _ => rfl)
  have zero (n i) (hi : i ∈ ρ n) (v : T) : ((D v.val).label (x v.val i)).1 = 0 :=
    ((index.1 n i).mp hi).2.1 v.val |>.trans (hl _ (fun h => disjoint_left.mp hdis h v.property))
  refine ⟨ρ,Ω,index,?_,?_⟩
  · intro n i hi v
    have bd := (harmonic_satake_coordinate v.val (L v.val) (D v.val) _ (zero n i hi v)).1
    unfold yρ harmonicEigen
    rw [Set.projIcc_of_mem _ (abs_le.mp bd)]
  have image (n) : Ω n = (ρ n).image tw := by
    ext i
    constructor
    · exact fun hi => Finset.mem_image.mpr ⟨tw i,(index.2.2.1 n _).mpr (by rwa [inv]),inv i⟩
    intro hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    exact (index.2.2.1 n a).mp ha
  have signed (n i) (hi : i ∈ ρ n) (v : T) :
      harmonicEigen v.val (L v.val) (D v.val) (x v.val i) =
      θ v.val * harmonicEigen v.val (L v.val) (D v.val) (x v.val (tw i)) := by
    rw [hp n i ((index.1 n i).mp hi).1]
    exact (aux v.val (fun h => disjoint_left.mp hdis h v.property) _).2 (zero n i hi v)
  refine ⟨image,θ,hθ,signed,?_⟩
  intro y measure b
  have hecke (n i) (hi : i ∈ ρ n) : yρ n i = y n (tw i) := by
    funext v
    exact congrArg (Set.projIcc (-2:ℝ) 2 (by norm_num)) (signed n i hi v)
  have pos (v) (hv : v ∈ E) := by
    have h := harmonic_joint_compatible E Y₀ D t r l γ e d v hv (data v)
    exact h.2 (h.1.mp (compat v hv))
  haveI (v : T) : IsProbabilityMeasure (harmonicModel (Ideal.absNorm v.1.maximalIdeal.asIdeal)) :=
    harmonic_model_probability
      (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm v.1.maximalIdeal)
  haveI prob : IsProbabilityMeasure measure := by unfold measure; infer_instance
  have hb : 0 < b := prod_pos pos
  refine ⟨prob,hb,?_⟩
  intro C M hc B L₁ c HD HX HU hc₀ family full A ha analytic tz K hK k m rows h weighted
  exact adjoint_image_box_law (Χ:=Χ) E C M hc B L₁ c HD HX HU hc₀ family full A ha
    analytic tz K hK k Ω m rows h Z y ρ W (fun _ => tw) (fun _ => inv)
    index.2.2.1 index.2.2.2.1 yρ hecke measure b hb weighted

end QuadraticTwists.Hilbert.Hecke
