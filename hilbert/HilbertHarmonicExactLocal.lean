import HilbertHarmonicJointBox
import HilbertHarmonicShellEndpoints

/-! §22, 5114–5123. Restrict admission to the two rows of the chosen twist.
The coefficient array predates the positive subsequence and the auxiliary set. -/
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

theorem harmonic_exact_local {Λ Χ : Type}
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
    (adm : ℕ → ι → Prop) (ρ : ℕ → Finset ι)
    (original : ∀ k i, i ∈ ρ k ↔ harmonicOriginal E l γ e d adm lab
      (fun w i => (D w).label (t w (x w i))) k i)
    (tw : ι → ι) (inv : Function.Involutive tw)
    (hw : ∀ k i, adm k i ↔ adm k (tw i))
    (hp : ∀ k i, adm k i → ∀ v, x v (tw i) = t v (x v i))
    (G : ι → ℂ → ℂ) (H : ℕ → InfinitePlace F → ℕ)
    (h : ℕ → ℝ) (hK : Tendsto (fun n => ∏ j, 2*(H n j:ℝ)) atTop atTop)
    (occ : ℕ → ι → Finset P → ℂ → Prop)
    (weighted :
    ∃ a : ℕ → ι → Finset P → ℂ,
    (∀ k i U, (∃ z, occ k i U z) → occ k i U (a k i U)) ∧
    (∀ k i U, (¬ ∃ z, occ k i U z) → a k i U = 0) ∧
    (∀ k i U z, occ k i U z → ‖a k i U‖^2 = ‖z‖^2) ∧
    ∀ f : ℕ → ℕ, StrictMono f →
    (∀ᶠ n in atTop, (∏ j, (-1:ℝ)^(H (f n) j)) * (∏ v ∈ E, labelSign (γ v)) = 1) →
    let b₀ := fun k i U => ‖a (f k) i U‖^2
    let Z := fun (_ : ℕ) i => G i (1/2)
    let K := fun n => ∏ j, 2*(H (f n) j:ℝ)
    let Ω := fun n => (ρ (f n)).image tw
    let Q := harmonicJointRule E l γ e d
    let b := ∏ w ∈ E, (L w).pl.real {a | Q w (twistPair (D w).label (t w) a)}
    ∀ T : Finset (FinitePlace F), Disjoint E T →
    ∀ θ : FinitePlace F → ℝ, (∀ w, |θ w| = 1) →
    let y : ℕ → ι → T → Set.Icc (-2:ℝ) 2 := fun _ i w =>
      Set.projIcc (-2:ℝ) 2 (by norm_num)
        (θ w.val * harmonicEigen w.val (L w.val) (D w.val) (x w.val i))
    let νT := Measure.pi fun w : T => harmonicModel (Ideal.absNorm w.val.maximalIdeal.asIdeal)
    ∀ (lo hi : T → ℝ), (∀ w, lo w < hi w) → (∀ w, -2 ≤ lo w) →
      (∀ w, hi w ≤ 2) → ∀ J : T → Set (Set.Icc (-2:ℝ) 2),
      (∀ w, ∀ a : Set.Icc (-2:ℝ) 2, lo w < a.val → a.val < hi w → a ∈ J w) →
      (∀ w, ∀ a ∈ J w, lo w ≤ a.val ∧ a.val ≤ hi w) →
      let S := Set.pi Set.univ J
      let wt := fun R n i => adjointMass (b₀ n i) (harmonicScale (F:=F) (H (f n))) (adjointCutoff E R)
      0 < νT.real S ∧ ∀ᶠ R in atTop,
        Tendsto (fun n => ∑ i ∈ (Ω n).filter (fun i => y n i ∈ S), wt R n i)
          atTop (𝓝 (b * νT.real S)) ∧
        Lower (fun n => ∑ i ∈ (harmonicFullEvent K (h ∘ f) Ω Z n).filter (fun i => y n i ∈ S),
          wt R n i) (b * νT.real S / 4))
    (C : ℝ) (M : ℕ) (hc : 0 ≤ C)
    (c₁ HD HX HU : ℝ) (hc₀ : 0 ≤ c₁)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ) (A : ℝ) (ha : 0 ≤ A)
    (analytic : ∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        A * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (endpoints :
    let k := fun n j => 2 * H n j
    let K := fun n => ∏ j, 2*(H n j:ℝ)
    ∃ B₀ L₂ : ℝ, ∀ a : ℕ → ι → Finset P → ℂ,
      (∀ k i U z, occ k i U z → ‖a k i U‖^2 = ‖z‖^2) →
      ∀ f : ℕ → ℕ, Tendsto f atTop atTop →
      let b₀ := fun n i U => ‖a (f n) i U‖^2
      ∀ᶠ cut in atTop, ∀ᶠ n in atTop,
        adjointSignedEndpointRow (Χ:=Χ) E C M B₀ L₂ c₁ HD HX HU family full
          (K (f n)) (k (f n)) ((ρ (f n)).image tw)
          (fun i U => adjointMass (b₀ n i) (harmonicScale (H (f n))) U) cut)
    (f : ℕ → ℕ) (hf : StrictMono f)
    (positive : ∀ᶠ n in atTop, (∏ j, (-1:ℝ)^(H (f n) j)) * (∏ v ∈ E, labelSign (γ v)) = 1)
    (T : Finset P) (hdis : Disjoint E T) :
    let Q := harmonicJointRule E l γ e d
    let K := fun n => ∏ j, 2*(H (f n) j:ℝ)
    let k := fun n j => 2 * H (f n) j
    let W := fun (_ : ℕ) i => G (tw i) (1/2)
    let yρ := fun (_ : ℕ) i (v : T) => Set.projIcc (-2:ℝ) 2 (by norm_num)
      (harmonicEigen v.val (L v.val) (D v.val) (x v.val i))
    let ν : Measure (T → I₂) := Measure.pi fun v : T =>
      harmonicModel (Ideal.absNorm v.val.maximalIdeal.asIdeal)
    let b := ∏ v ∈ E, (L v).pl.real {a | Q v (twistPair (D v).label (t v) a)}
    let src := ρ ∘ f
    IsProbabilityMeasure ν ∧ 0 < b ∧
    (∀ n, ∀ i ∈ src n, ∀ v : T, (yρ n i v).val =
      harmonicEigen v.val (L v.val) (D v.val) (x v.val i)) ∧
    let U := harmonicFullEvent K (h ∘ f) src W
    let r := fun n => c₁ / (∏ u, ((k n u:ℝ)-1))
    let p := fun n => 1 / ((src n).card:ℝ)
    (∀ (lo hi : T → ℝ), (∀ v, lo v < hi v) → (∀ v, -2 ≤ lo v) →
      (∀ v, hi v ≤ 2) → ∀ J : T → Set I₂,
      (∀ v, ∀ u : I₂, lo v < u.val → u.val < hi v → u ∈ J v) →
      (∀ v, ∀ u ∈ J v, lo v ≤ u.val ∧ u.val ≤ hi v) →
      let S := Set.pi Set.univ J
      let B := fun n => (src n).filter fun i => yρ n i ∈ S
      let T := fun n => (U n).filter fun i => yρ n i ∈ S
      Tendsto (fun n => r n * (B n).card) atTop (𝓝 (b * ν.real S)) ∧
      Lower (fun n => r n * (T n).card) (b * ν.real S / 4) ∧
      1/4 ≤ liminf (fun n => ((T n).card:ℝ) / (B n).card) atTop) ∧
    (∀ f : C((T → I₂),ℝ), Tendsto (fun n => ∑ i ∈ src n, p n * f (yρ n i))
      atTop (𝓝 (∫ z, f z ∂ν))) ∧
    (∀ f : C((T → I₂),ℝ), (∀ z, 0 ≤ f z) →
      Lower (fun n => ∑ i ∈ U n, p n * f (yρ n i)) (1/4 * ∫ z, f z ∂ν)) := by
  intro Q K k W yρ ν b src
  let active := fun n i => adm (f n) i ∧ (i ∈ src n ∨ tw i ∈ src n)
  have stable (n i) : active n i ↔ active n (tw i) := by
    unfold active
    rw [inv,or_comm,hw (f n) i]
  let s₀ := fun n => (src n ∪ (src n).image tw).filter
    (fun i => adm (f n) i ∧ ∀ v, (lab v i).1 = l v)
  have base (n i) : i ∈ s₀ n ↔ active n i ∧ ∀ v, (lab v i).1 = l v := by
    have mem : i ∈ (src n).image tw ↔ tw i ∈ src n := by
      constructor
      · intro hi
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        rwa [inv]
      intro hi
      exact mem_image.mpr ⟨tw i,hi,inv i⟩
    simp only [s₀,active,mem_filter,mem_union,mem,and_assoc,and_left_comm]
  obtain ⟨row,Ω,index,coord,image,θ,hθ,_,prob,pos,limit⟩ :=
    harmonic_joint_box (Λ:=Λ) (Χ:=Χ) E Y₀ x D t r hr χ hs fc V inter sep exh fell irr bls
      l hl γ e d compat active s₀ base tw inv stable (fun n i hi => hp (f n) i hi.1) G T hdis
  have same : row = src := by
    funext n
    apply Finset.ext
    intro i
    rw [index.1]
    change _ ↔ i ∈ ρ (f n)
    rw [original]
    exact ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,Or.inl ((original _ _).mpr z)⟩,z.2⟩⟩
  subst row
  have eqImage : Ω = fun n => (ρ (f n)).image tw := funext image
  subst Ω
  refine ⟨prob,pos,coord,?_⟩
  obtain ⟨a,_,_,eq,boxes⟩ := weighted
  obtain ⟨B₀,L₂,rows⟩ := endpoints
  let b₀ := fun n i U => ‖a (f n) i U‖^2
  let m := fun n i U => adjointMass (b₀ n i) (harmonicScale (H (f n))) U
  have ready := rows a eq f hf.tendsto_atTop
  exact limit C M hc B₀ L₂ c₁ HD HX HU hc₀ family full A ha analytic tz K
    (hK.comp hf.tendsto_atTop) k m ready (h ∘ f) (boxes f hf positive T hdis θ hθ)

end QuadraticTwists.Hilbert.Hecke
