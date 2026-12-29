import HilbertTTCuspClosure
import HilbertTTWhittakerSummable
import HilbertWhittakerSmooth
import HilbertWhittakerCoefficient
import HilbertWhittakerPacketSlice
import HilbertKLLevel

/-! §24, v1 lines 5441–5444. From one-place smooth representation
maps and local Whittaker uniqueness to the Eulerian property for the
selected vector. The local uniqueness input follows Cogdell, Lectures
on Integral Representations of L-functions §1.1.1. At real places the
uniqueness test is only against continuous forms on the smooth space.
The finite reference is shifted by the different, as in v1. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset
open scoped Classical ComplexConjugate
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
  localMeas localBorel localProper hHaar
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [Countable F] [IsTotallyReal F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "m" => finitePGLHaar F
local notation "τ" => mixedTraceChar (F:=F)
local notation "ψ" => mixedDomainChar (F:=F) mixedTraceChar
variable (η : InfinitePlace F → Measure RealPGL) [∀ v, (η v).IsHaarMeasure]
local notation "Ω" => traceVolume m η
local notation "C" => continuousClasses Ω
local notation "act" => continuousRight m η
local notation "ev" => evaluation C (continuousClasses_reps Ω)

/-- The map j inserts a single smooth vector with every other component
held fixed. No period occurs in the insertion law. The first alternative
is for algebraic uniqueness, the second for continuous uniqueness. -/
def TTPlaceRealization {G B : Type} [Group G] (insertAt : G → TraceGroup F)
    (N : B → G) (χ : B → ℂ) (u : Lp ℂ 2 Ω) (W : G → ℂ) : Prop :=
  ∃ (Z : Type) (_ : AddCommGroup Z) (_ : Module ℂ Z) (ρ : G →* Module.End ℂ Z)
    (e : Z) (ℓ : Z →ₗ[ℂ] ℂ) (j : Z →ₗ[ℂ] C),
    (j e).val = u ∧ (∀ g z, j (ρ g z) = act (insertAt g) (j z)) ∧
    (∀ g, W g = ℓ (ρ g e)) ∧
    (∀ b z, ℓ (ρ (N b) z) = χ b * ℓ z) ∧
    ((∀ d : Z →ₗ[ℂ] ℂ, (∀ b z, d (ρ (N b) z) = χ b * d z) → ∃ a : ℂ, d = a • ℓ) ∨
    ∃ (_ : TopologicalSpace Z) (_ : IsTopologicalAddGroup Z) (_ : ContinuousSMul ℂ Z)
      (_ : FirstCountableTopology Z) (_ : BaireSpace Z), Continuous j ∧ Continuous ℓ ∧
        ∀ d : Z →ₗ[ℂ] ℂ, Continuous d → (∀ b z, d (ρ (N b) z) = χ b * d z) →
          ∃ a : ℂ, d = a • ℓ)

theorem tt_continuous_right (g : TraceGroup F) : Continuous (act g) := by
  have he : Isometry (act g) := by
    intro u v
    exact (traceRight m η g).isometry u.val v.val
  exact he.continuous

variable (E : Finset (FinitePlace F))
    (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    (v : InfinitePlace F) (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (vol : (ξ.restrict s).real Set.univ = 1)
local notation "J" => whittakerLinear v E τ L mixed_trace_exact (mixed_different_support E cover)
  ψ mixed_trace_diagonal (fun _ => rfl) ξ s axis vol Ω
local notation "H" => whittakerAxis ψ ξ s

include L cover v axis vol in
theorem tt_local_slice {G B : Type} [Group G] (insertAt : G → TraceGroup F)
    (N : B → G) (χ : B → ℂ) (t : B → A) (u : C) (W : G → ℂ)
    (model : TTPlaceRealization η insertAt N χ u.val W)
    (ht : ∀ b, insertAt (N b) = axisUnipotent (t b))
    (hc : ∀ b, ψ (t b) = χ b)
    (g : TraceGroup F) (comm : ∀ b, g * insertAt (N b) = insertAt (N b) * g) :
    ∃ a : ℂ, ∀ x, H (fun y => ev y u) (g * insertAt x) = a * W x := by
  obtain ⟨Z,_,_,ρ,e,ℓ,j,hj,inter,valW,_,unique⟩ := model
  let T := (act g).comp j
  let d := (J).comp T
  have he (b z) : d (ρ (N b) z) = χ b * d z := by
    unfold d T
    simp only [LinearMap.comp_apply,inter]
    rw [← continuousRight_mul,comm,ht,continuousRight_mul,whittakerLinear_unipotent,hc]
  have mult : ∃ a : ℂ, d = a • ℓ := by
    rcases unique with alg | ⟨_,_,_,_,_,hcont,_,top⟩
    · exact alg d he
    exact top d (whittakerLinear_smooth v E τ L mixed_trace_exact (mixed_different_support E cover)
      ψ mixed_trace_diagonal (fun _ => rfl) ξ s axis vol m η T
      ((tt_continuous_right η g).comp hcont)) he
  obtain ⟨a,ha⟩ := mult
  refine ⟨a,fun x => ?_⟩
  have h := LinearMap.congr_fun ha (ρ x e)
  change J (act g (j (ρ x e))) = a * ℓ (ρ x e) at h
  rw [inter,show j e = u from Subtype.ext hj,← continuousRight_mul,whittakerLinear_right] at h
  rw [h,valW]


section Coordinates
variable {ι X : Type} [Group X] {Y : ι → Type} [∀ i, Group (Y i)]
    (p : ∀ i, X →* Y i) (ι₀ : ∀ i, Y i → X)
    (same : ∀ i y, p i (ι₀ i y) = y)
    (other : ∀ i j, j ≠ i → ∀ y, p j (ι₀ i y) = 1)
    (ext : ∀ x y, (∀ i, p i x = p i y) → x = y)

include ext other in
theorem tt_insert_comm (i) (x : X) (hx : p i x = 1) (b : Y i) :
    x * ι₀ i b = ι₀ i b * x := by
  apply ext
  intro j
  rw [map_mul,map_mul]
  by_cases h : j = i
  · subst j
    rw [hx,one_mul,mul_one]
  rw [other i j h,mul_one,one_mul]

include ext other in
include same in
theorem tt_coordinate_product (f : X → ℂ) (W : ∀ i, Y i → ℂ)
    (slice : ∀ i x, p i x = 1 → ∃ c : ℂ, ∀ z, f (x * ι₀ i z) = c * W i z)
    (d : X) (norm : ∀ i, W i (p i d) = 1)
    (S : Finset ι) (x : X) (hx : ∀ i ∉ S, p i x = p i d) :
    f x = f d * ∏ i ∈ S, W i (p i x) := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    rw [ext x d (fun i => hx i (by simp)),prod_empty,mul_one]
  | @insert i S hi ih =>
    let y := x * ι₀ i (p i x)⁻¹
    have hy : p i y = 1 := by unfold y; rw [map_mul,same,mul_inv_cancel]
    have hs (z : Y i) : p i (y * ι₀ i z) = z := by rw [map_mul,hy,one_mul,same]
    have ht (j) (hj : j ≠ i) (z : Y i) : p j (y * ι₀ i z) = p j x := by
      unfold y
      rw [map_mul,map_mul,other i j hj,other i j hj,mul_one,mul_one]
    have hxy : x = y * ι₀ i (p i x) := by
      apply ext
      intro j
      by_cases hj : j = i
      · subst j; exact (hs _).symm
      exact (ht j hj _).symm
    obtain ⟨c,hc⟩ := slice i y hy
    have h₁ : f x = c * W i (p i x) := (congrArg f hxy).trans (hc _)
    have h₂ : f (y * ι₀ i (p i d)) = c := by rw [hc,norm,mul_one]
    have e : (∏ j ∈ S, W j (p j (y * ι₀ i (p i d)))) = ∏ j ∈ S, W j (p j x) :=
      prod_congr rfl fun j hj => congrArg (W j) (ht j (fun h => hi (h ▸ hj)) _)
    have hout (j) (hj : j ∉ S) : p j (y * ι₀ i (p i d)) = p j d := by
      by_cases he : j = i
      · subst j; exact hs _
      exact (ht j he _).trans (hx j (by simp [he,hj]))
    rw [h₁,← h₂,ih _ hout,e,prod_insert hi,mul_assoc,mul_comm _ (W i (p i x))]
end Coordinates

def ttFiniteInsert (w : P) (x : LocalPGL (fieldAt w)) : FinitePGL F :=
  ⟨Pi.mulSingle (f:=fun j : P => LocalPGL (fieldAt j)) w x,by
    filter_upwards [eventually_cofinite_ne w] with j hj
    rw [Pi.mulSingle_eq_of_ne hj]
    exact (integralPGL (fieldAt j)).one_mem⟩

omit [Countable F] [IsTotallyReal F] in
theorem tt_finsert_same (w : P) (x : LocalPGL (fieldAt w)) :
    ttFiniteInsert w x w = x :=
  Pi.mulSingle_eq_same (f:=fun j : P => LocalPGL (fieldAt j)) w x

omit [Countable F] [IsTotallyReal F] in
theorem tt_finsert_other (w j : P) (h : j ≠ w) (x : LocalPGL (fieldAt w)) :
    ttFiniteInsert w x j = 1 :=
  Pi.mulSingle_eq_of_ne (f:=fun i : P => LocalPGL (fieldAt i)) h x

omit [Countable F] in
theorem tt_finsert_axis (w : P) (t : fieldAt w) :
    (ttFiniteInsert w (localClass (axisUnit t)),1) = axisUnipotent (singlePlace w t) := by
  refine Prod.ext (Subtype.ext (funext fun j => ?_)) (finitePlace_axis_real w t).symm
  change ttFiniteInsert w _ j = _
  by_cases he : j = w
  · subst j; exact (tt_finsert_same _ _).trans (finitePlace_axis_same w t).symm
  exact (tt_finsert_other _ _ he _).trans (finitePlace_axis_other w t j he).symm

variable (u : continuousClasses (traceVolume (finitePGLHaar F) η))
    (W : ∀ w : FinitePlace F, LocalPGL (fieldAt w) → ℂ)
    (good : ∀ w ∉ E, ∀ k ∈ unitAt w, W w k = 1)
    (models : ∀ w : FinitePlace F, TTPlaceRealization η
      (fun g => (ttFiniteInsert w g,1)) (fun b => localClass (axisUnit b))
      (mixedTraceChar w) u.val (W w))

include L cover v axis vol models good in
theorem tt_finite_local_product
    (tail : ∀ k ∈ omittedUnits E, traceRight m η (k,1) u.val = u.val)
    (norm : ∀ w, W w (finiteShift E τ L w) = 1)
    (g : FinitePGL F) (a : V → RealPGL) :
    H (fun z => ev z u) (g,a) = H (fun z => ev z u) (finiteShift E τ L,a) *
      ∏ᶠ w, W w (g w) := by
  let p := fun w : P => (⟨⟨fun x : FinitePGL F => x w,rfl⟩,fun _ _ => rfl⟩ :
    FinitePGL F →* LocalPGL (fieldAt w))
  have ext (x y : FinitePGL F) (he : ∀ w, p w x = p w y) : x = y :=
    Subtype.ext (funext he)
  let f := fun x : FinitePGL F => H (fun z => ev z u) (x,a)
  have hs (w) (x) (hx : p w x = 1) :
      ∃ c : ℂ, ∀ z, f (x * ttFiniteInsert w z) = c * W w z := by
    obtain ⟨c,hc⟩ := tt_local_slice η E L cover v ξ s axis vol _ _ _ (singlePlace w) u _
      (models w) (tt_finsert_axis w) (finitePlace_character ψ τ mixed_trace_exact
        (fun _ => rfl) w) (x,a) (fun b => Prod.ext
        (tt_insert_comm p ttFiniteInsert tt_finsert_other ext w x hx _)
        ((mul_one a).trans (one_mul a).symm))
    refine ⟨c,fun z => ?_⟩
    simpa only [Prod.mk_mul_mk,mul_one] using hc z
  have hg : ∀ᶠ w in cofinite, g w ∈ unitAt w := g.property
  let T := E ∪ (eventually_cofinite.mp hg).toFinset
  have hE : E ⊆ T := subset_union_left
  have hT : g ∈ finiteCylinder T := by
    intro w hw
    exact Classical.byContradiction fun hn => hw (mem_union.mpr
      (.inr ((eventually_cofinite.mp hg).mem_toFinset.mpr hn)))
  have hid : f g = f (finiteTruncate T g) := by
    let k := (finiteTruncate T g)⁻¹ * g
    have hk : k ∈ omittedUnits E := by
      have ht := truncate_difference T hT
      have he (w : P) (hw : w ∈ T) : k w = 1 :=
        congrFun (show finiteProjection T k = 1 from ht.2) ⟨w,hw⟩
      constructor
      · intro w _
        by_cases h : w ∈ T
        · rw [he w h]; exact (integralPGL (fieldAt w)).one_mem
        exact ht.1 w h
      change finiteProjection E k = 1
      exact funext fun w => he w.val (hE w.property)
    have hv : act (k,1) u = u := Subtype.ext (tail _ hk)
    have e : (finiteTruncate T g,a) * (k,1) = (g,a) := Prod.ext (mul_inv_cancel_left _ _) (mul_one _)
    have e' := congrArg J (show act (g,a) u = act (finiteTruncate T g,a) u by
      rw [← e,continuousRight_mul,hv])
    simp only [whittakerLinear_right] at e'
    exact e'
  have hout (w : P) (hw : w ∉ T) : p w (finiteTruncate T g) = p w (finiteShift E τ L) :=
    (truncate_outside T g w hw).trans (show finiteShift E τ L w = 1 from
      dif_neg (fun h => hw (hE h))).symm
  have hsup : Function.mulSupport (fun w => W w (g w)) ⊆ (T:Set P) := by
    intro w hw
    by_contra h
    exact hw (good w (fun he => h (hE he)) _ (hT w h))
  change f g = f (finiteShift E τ L) * _
  rw [hid,tt_coordinate_product p ttFiniteInsert tt_finsert_same tt_finsert_other ext f W hs
    _ norm T _ hout,finprod_eq_prod_of_mulSupport_subset _ hsup]
  exact congrArg (f (finiteShift E τ L) * ·) (prod_congr rfl fun w hw => congrArg (W w) (truncate_inside T g w hw))


variable (R : InfinitePlace F → RealPGL → ℂ) (h : InfinitePlace F → ℕ)
    (lowest : ∀ j, R j 1 = lowestWhittaker (h j) 1)
    (archModels : ∀ j : InfinitePlace F, TTPlaceRealization η
      (fun g : RealPGL => (1,Pi.mulSingle j g)) (fun b : ℝ => localClass (axisUnit b))
      charOne u.val (R j))

include L cover v axis vol archModels lowest in
theorem tt_real_local_product (g : FinitePGL F) (a : V → RealPGL) :
    H (fun z => ev z u) (g,a) = (H (fun z => ev z u) (g,1) / ∏ j, R j 1) *
      ∏ j, R j (a j) := by
  let p := fun j : V => (⟨⟨fun x : V → RealPGL => x j,rfl⟩,fun _ _ => rfl⟩ :
    (V → RealPGL) →* RealPGL)
  let ins := fun j : V => fun y : RealPGL => (Pi.mulSingle j y : V → RealPGL)
  have same (j) (y) : p j (ins j y) = y := Pi.mulSingle_eq_same (f:=fun _ : V => RealPGL) j y
  have other (i j) (hij : j ≠ i) (y) : p j (ins i y) = 1 := Pi.mulSingle_eq_of_ne hij _
  have ext (x y : V → RealPGL) (he : ∀ j, p j x = p j y) : x = y := funext he
  let f := fun x : V → RealPGL => H (fun z => ev z u) (g,x)
  let r := fun j y => R j y / R j 1
  have hn (j) : R j 1 ≠ 0 := by
    rw [lowest,lowest_whittaker_one]
    exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hs (j) (x) (hx : p j x = 1) :
      ∃ c : ℂ, ∀ z, f (x * ins j z) = c * r j z := by
    have hz : ψ 0 = 1 := by simpa using mixed_trace_diagonal (0:F)
    obtain ⟨c,hc⟩ := tt_local_slice η E L cover v ξ s axis vol _ _ _ (realPlaceArgument j) u _
      (archModels j) (fun t => (realPlace_axis j t).symm) (realPlace_character ψ τ hz
        (fun _ => rfl) j) (g,x) (fun b => Prod.ext
        ((mul_one g).trans (one_mul g).symm)
        (tt_insert_comm p ins other ext j x hx _))
    refine ⟨c * R j 1,fun z => ?_⟩
    have e : f (x * ins j z) = c * R j z := by
      simpa only [Prod.mk_mul_mk,mul_one] using hc z
    unfold r
    rw [e,mul_assoc,mul_div_cancel₀ _ (hn j)]
  have eq := tt_coordinate_product p ins same other ext f r hs 1
    (fun j => div_self (hn j)) univ a (by simp)
  change f a = f 1 / _ * _
  rw [eq]
  change f 1 * (∏ j, R j (a j) / R j 1) = _
  rw [prod_div_distrib]
  ring

include L cover v axis vol archModels lowest models good in
theorem tt_local_product (σ : ∀ w (hw : w ∈ E), (L w hw).D.Ω)
    (shell : ∀ w (hw : w ∈ E) y (hy : y ≠ 0), W w (shiftAt w y hy) =
      whittakerAt w (L w hw) (σ w hw) ((L w hw).h (σ w hw)) y)
    (tail : ∀ k ∈ omittedUnits E, traceRight m η (k,1) u.val = u.val)
    (g : TraceGroup F) :
    H (fun z => ev z u) g = ttLineCoefficient E L ξ s (fun z => ev z u) *
      ((∏ᶠ w, W w (g.1 w)) * ∏ j, R j (g.2 j)) := by
  let f := fun z => ev z u
  let c := H f (finiteShift E τ L,1) / ∏ j, R j 1
  have norm := whittaker_shift_factor E τ L σ W good shell
  have fact (y : TraceGroup F) :
      H f y = c * ((∏ᶠ w, W w (y.1 w)) * ∏ j, R j (y.2 j)) := by
    obtain ⟨x,a⟩ := y
    have e := tt_finite_local_product η E L cover v ξ s axis vol u W good models tail norm x a
    rw [tt_real_local_product η E L cover v ξ s axis vol u R h lowest archModels (finiteShift E τ L) a] at e
    refine e.trans ?_
    change c * (∏ j, R j (a j)) * (∏ᶠ w, W w (x w)) = c * ((∏ᶠ w, W w (x w)) * ∏ j, R j (a j))
    rw [mul_assoc,mul_comm (∏ j, R j (a j))]
  have hc : c = ttLineCoefficient E L ξ s f :=
    whittaker_scalar E τ L σ W good shell ψ ξ s f R c fact h lowest
  exact (fact g).trans (by rw [hc])

variable {cusp : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (D : WWLevelData E mixedTraceChar L)
local notation "X₀" => KLFixed η cusp (wwLevelIdeal E D.R)

theorem tt_omitted_fixed (x : X₀) (k : FinitePGL F) (hk : k ∈ omittedUnits E) :
    traceRight m η (k,1) x.val = x.val := by
  apply ((D.kl_fixed_mem x.val).mp x.property).2
  intro w
  by_cases hw : w ∈ E
  · have h : k w = 1 := congrFun (show finiteProjection E k = 1 from hk.2) ⟨w,hw⟩
    rw [h]
    exact (D.coordLevel w).one_mem
  rw [WWLevelData.coordLevel,dif_neg hw]
  exact hk.1 w hw

include L cover v axis vol in
theorem tt_selected_local {ι : Type} {p : Finset ι}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω}
    (levels : TraceLevels E mixedTraceChar L component p) (i : ι) (hi : i ∈ p)
    (reps : ContinuousReps (KLFixed η cusp (wwLevelIdeal E levels.R)))
    (x : KLFixed η cusp (wwLevelIdeal E levels.R))
    (fin : ∀ w : P, TTPlaceRealization η (fun g => (ttFiniteInsert w g,1))
      (fun b => localClass (axisUnit b)) (mixedTraceChar w) x.val (W w))
    (inf : ∀ j : V, TTPlaceRealization η (fun g : RealPGL => (1,Pi.mulSingle j g))
      (fun b : ℝ => localClass (axisUnit b)) charOne x.val (R j))
    (hm : ∀ w (hw : w ∈ E) (y : (fieldAt w)ˣ) g,
      W w (localClass (mellinUnit y) * g) = whittakerAt w (L w hw) (component w hw i)
        ((L w hw).D.ρ (component w hw i) (originalEquiv w (L w hw) g)
          ((L w hw).h (component w hw i))) y.val)
    (α : P → ℂˣ) (ha : ∀ w ∉ E, ‖(α w:ℂ)‖ = 1)
    (tables : ∀ w ∉ E, MixedSphericalTable w (W w) (α w))
    (hh : ∀ j, 2 ≤ h j)
    (profile : ∀ j y hy, R j (mellinDiag y hy) = lowestWhittaker (h j) y)
    (rot : ∀ j g θ, R j (g * realClass (klRotation θ)) =
      Complex.exp (θ * Complex.I) ^ (2*h j) * R j g)
    (Lfin : ℂ → ℂ) (hf : Differentiable ℂ Lfin) (ray : MixedEulerRay E α Lfin) :
    let φ := fun z => evaluation (KLFixed η cusp (wwLevelIdeal E levels.R)) reps z x
    x.val ∈ harmonicCuspSpace m η ξ s →
    TTSelectedWhittaker E L (fun w hw => component w hw i) α ξ s φ h Lfin ∧
    (x.val ≠ 0 → ttLineCoefficient E L ξ s φ ≠ 0) := by
  intro φ inCusp
  have unit (w) (hw : w ∉ E) (k) (hk : k ∈ unitAt w) : W w k = 1 := by
    have e := (tt_satake_bound w _ _ (ha w hw) (tables w hw) 1).1 norm_one
    change W w (localClass (mellinUnit (1:(fieldAt w)ˣ))) = 1 at e
    rw [mixed_mellin_one,map_one] at e
    exact ((congrArg (W w) (one_mul k).symm).trans ((tables w hw).1 1 k hk)).trans e
  have hl (j) : R j 1 = lowestWhittaker (h j) 1 := by rw [← mellinDiag_one,profile]
  let X := KLFixed η cusp (wwLevelIdeal E levels.R)
  let z := continuousClasses_inclusion X reps x
  have fact := tt_local_product η E L cover v ξ s axis vol z W unit fin R h hl inf
    (fun w hw => component w hw i) (tt_model_shell E W L _ hm)
    (tt_omitted_fixed η E L levels.wwLevel x)
  unfold z at fact
  rw [evaluation_inclusion] at fact
  have cont : Continuous φ := evaluation_cont X reps x
  have ae : ⇑x.val =ᵐ[Ω] φ := evaluation_ae X reps x
  have hc := tt_cusp_closed_pointwise ξ axis vol m η x.val inCusp φ cont ae axis
  constructor
  · exact tt_selected_axis E W α L (fun w hw => component w hw i) hm
      (tt_levels_smooth E L levels i hi) ξ s φ h R hh ha tables profile rot
      (ttLineCoefficient E L ξ s φ) fact axis vol cont (fun _ _ => hc _) Lfin hf ray
  intro ne zero
  have hz (g : TraceGroup F) : H φ g = 0 := (fact g).trans (by rw [zero,zero_mul])
  have zeroφ (y : TraceQuotient F) : φ y = 0 := by
    obtain ⟨g,rfl⟩ := leftProjection_surj (diagonalPGL F).range y
    rw [tt_fourier_at ξ s axis φ vol cont g (hc g) (by simp only [hz]; exact summable_zero)]
    simp only [hz,tsum_zero]
  apply ne
  apply Lp.ext
  refine ae.trans (EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 Ω).symm)
  exact Eventually.of_forall zeroφ
end QuadraticTwists.Hilbert.Hecke
