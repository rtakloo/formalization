import HilbertTTFiniteTriangle
import HilbertTTRealTriangle
import HilbertTTRegularCylinder
import HilbertTTIdeleMellin

/-! §26, v1 lines 5866–5872. The triangular integral at each fixed
additive argument factors through a single multiplicative cylinder.
Use the compactly supported finite averages of norms separately from
the signed averages. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Filter Topology
open scoped Classical ENNReal
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel mixedUnitCountable
  mixedIdeleMeas mixedIdeleBorel mixedTorusAction mixedTorusVAdd
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "I" => Ideal (𝓞 F)
local notation "Af" => FiniteAdeleRing (𝓞 F) F
local notation "A" => AdeleRing (𝓞 F) F
local notation "U" => (AdeleRing (𝓞 F) F)ˣ
local notation "B" => (F ⊕ Fˣ)
variable (E : Finset (FinitePlace F))
  (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure]
  (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)

def ttTriSlice (a : I) (i j : Bool) (w : P) (z : fieldAt w) (y : (fieldAt w)ˣ) : ℂ :=
  if hw : w ∈ E then originalAt w (L w hw) (projAt w (ttSingularRep w j i z y))
  else ttTriangularAt w j i (localExponent a w) z y.val

def ttTriMassAt (a : I) (i j : Bool) (w : P) (z : fieldAt w) : ℂ :=
  ↑(∫ y, ‖ttTriSlice E L a i j w z y‖ ∂ν w)

include mass in
theorem tt_tri_slice_integral (a : I) (i j : Bool) (w : P) (z : fieldAt w) :
    Integrable (ttTriSlice E L a i j w z) (ν w) ∧
    (∫ y, ttTriSlice E L a i j w z y ∂ν w) = ttTriangleAt E L ν a i j w z := by
  by_cases hw : w ∈ E
  · let M := L w hw
    have hl : IsLocallyConstant (originalAt w M) :=
      M.B.smooth.1.comp_continuous (IsHomeomorph.homeomorph M.H.e M.homeo).continuous
    rw [show ttTriSlice E L a i j w z = fun y => originalAt w M (projAt w (ttSingularRep w j i z y)) by funext y; simp only [ttTriSlice,dif_pos hw]; rfl]
    simp only [ttTriSlice,ttTriangleAt,dif_pos hw]
    exact ⟨(tt_singular_average w (ν w) _ hl (original_regular w M).2 j i).1 z,rfl⟩
  have hm : ((ν w).map Units.val) (unitShell w) = 1 := by
    rw [Measure.map_apply (mixed_unit_embedding (fieldAt w)).measurable
      (show MeasurableSet (unitShell w) from
        (isClosed_eq continuous_norm continuous_const).measurableSet)]
    exact mass w
  have hb := mixed_unit_embedding (fieldAt w)
  have hi := (tt_triangular_average w _ (mixed_field_dilation ν w) hm j i (localExponent a w) z).1
  rw [show ttTriSlice E L a i j w z = fun y => ttTriangularAt w j i (localExponent a w) z y.val by funext y; simp only [ttTriSlice,dif_neg hw]]
  simp only [ttTriSlice,ttTriangleAt,dif_neg hw]
  exact ⟨hb.integrable_map_iff.mp hi,(hb.integral_map _).symm⟩

include mass in
theorem tt_tri_mass_good (a : I) (i j : Bool) (w : P) (hw : w ∉ E) :
    ttTriMassAt E L ν a i j w = ttTriangleAt E L ν a i j w := by
  funext z
  rw [← (tt_tri_slice_integral E L ν mass a i j w z).2,ttTriMassAt,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with y
  simp only [ttTriSlice,dif_neg hw,ttTriangularAt,if_neg y.ne_zero,sphericalMatrix]
  have h (M : Matrix (Fin 2) (Fin 2) (fieldAt w)) : (↑‖sphericalMatrix w (localExponent a w) M‖ : ℂ) = sphericalMatrix w (localExponent a w) M := by
    unfold sphericalMatrix
    split
    · rw [Complex.norm_real,Real.norm_of_nonneg (shell_positive _ _).le]
    simp
  exact h _

include mass in
theorem tt_tri_mass_compact {a : I} (ha : a ≠ 0) (i j : Bool) :
    Continuous (ttFiniteTensor (ttTriMassAt E L ν a i j)) ∧
    HasCompactSupport (ttFiniteTensor (ttTriMassAt E L ν a i j)) := by
  obtain ⟨S,hS,_⟩ := ideal_places ha
  have hout (w : P) (hw : w ∉ E ∪ S) :
      ttTriMassAt E L ν a i j w =
      (w.maximalIdeal.adicCompletionIntegers F : Set (fieldAt w)).indicator (fun _ => 1) := by
    have hn : w ∉ E := fun h => hw (mem_union.mpr (Or.inl h))
    funext z
    rw [tt_tri_mass_good E L ν mass a i j w hn,tt_triangle_good E L ν mass a i j w hn,
      hS w (fun h => hw (mem_union.mpr (Or.inr h)))]
    simp [integral_ball,shellWeight]
  have h (w : P) : IsLocallyConstant (ttTriMassAt E L ν a i j w) ∧
      HasCompactSupport (ttTriMassAt E L ν a i j w) := by
    by_cases hw : w ∈ E
    · let M := L w hw
      let g := fun p => (↑‖originalAt w M p‖ : ℂ)
      have hl : IsLocallyConstant (originalAt w M) :=
        M.B.smooth.1.comp_continuous (IsHomeomorph.homeomorph M.H.e M.homeo).continuous
      have hg : IsLocallyConstant g := hl.comp (fun z : ℂ => (↑‖z‖ : ℂ))
      have hc : HasCompactSupport g := by
        have he : tsupport g = tsupport (originalAt w M) := by
          unfold tsupport
          apply congrArg closure
          ext p
          simp [Function.mem_support,g]
        unfold HasCompactSupport
        rw [he]
        exact (original_regular w M).2
      rw [show ttTriMassAt E L ν a i j w = ttSingularAverage w (ν w) g j i by
        funext z
        simp only [ttTriMassAt,ttTriSlice,dif_pos hw,← integral_complex_ofReal]
        rfl]
      exact (tt_singular_average w _ _ hg hc j i).2
    rw [tt_tri_mass_good E L ν mass a i j w hw]
    exact tt_triangle_regular E L ν mass a i j w
  exact tt_finite_tensor_regular _ _ hout (fun w => (h w).1.continuous) (fun w => (h w).2)

theorem tt_tri_slice_tail (a : I) (i j : Bool) (w : P) (hw : w ∉ E) (hr : localExponent a w = 0)
    (z : fieldAt w) (hz : z ∈ w.maximalIdeal.adicCompletionIntegers F) (y : (fieldAt w)ˣ) :
    ttTriSlice E L a i j w z y = if ‖y.val‖ = 1 then 1 else 0 := by
  have he := (completion_le w.maximalIdeal _).mpr hz
  simp only [ttTriSlice,dif_neg hw,hr,tt_triangular_at]
  cases j <;> simp [tt_upper_shells,Metric.mem_closedBall,he,shellWeight,norm_inv,Set.indicator]

variable [IsTotallyReal F] (ρ : Measure ℝˣ) [ρ.IsHaarMeasure]
  (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
  (μ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ.IsHaarMeasure]
  (hm : μ (mixedIdeleStd F) = (∏ _v : InfinitePlace F, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))

include mass hm in
theorem tt_tri_factor (T : Finset P) (f : ∀ w : P, (fieldAt w)ˣ → ℂ)
    (ht : ∀ w ∉ T, ∀ y, f w y = if ‖y.val‖ = 1 then 1 else 0)
    (hi : ∀ w, Integrable (f w) (ν w))
    (g : (V → ℝˣ) → ℂ) (hg : Integrable g (Measure.pi (fun _ : V => ρ))) :
    let u := fun y : U => (∏ᶠ w, f w (mellinFiniteUnit w y)) * g (fun j => mellinRealUnit j y)
    Integrable u μ ∧
      (∫ y, u y ∂μ) = (∏ᶠ w, ∫ x, f w x ∂ν w) * (∫ y,g y ∂Measure.pi (fun _ : V => ρ)) ∧
      (∫ y, ‖u y‖ ∂μ) = ‖∏ᶠ w, (↑(∫ x, ‖f w x‖ ∂ν w):ℂ)‖ *
        (∫ y, ‖g y‖ ∂Measure.pi (fun _ : V => ρ)) := by
  intro u
  letI : ∀ w : T, SigmaFinite (ν w.val) := fun w => mixed_finite_unit_sigma w.val _
  letI : SigmaFinite ρ := mixed_real_unit_sigma _
  let a := Measure.pi fun w : T => ν w.val
  let r := fun x : ∀ w : T, (fieldAt w.val)ˣ => ∏ w : T, f w.val (x w)
  let bSet := fun w : P => Units.val ⁻¹' unitShell w
  have hout (w : P) (hw : w ∉ T) : f w = (bSet w).indicator (fun _ => 1) := by
    funext y
    simp only [ht w hw,bSet,unitShell,Set.indicator,Set.mem_preimage,Set.mem_setOf_eq]
  have ho (w : P) (hw : w ∉ T) :
      (∫ x, f w x ∂ν w) = 1 ∧ (∫ x, ‖f w x‖ ∂ν w) = 1 := by
    have hb : MeasurableSet (bSet w) := (mixed_unit_embedding (fieldAt w)).measurable
      (isClosed_eq continuous_norm continuous_const).measurableSet
    rw [hout w hw]
    simp only [norm_indicator_eq_indicator_norm,norm_one,integral_indicator hb,
      setIntegral_const,Measure.real,bSet,mass w,ENNReal.toReal_one,one_smul]
    exact ⟨trivial,trivial⟩
  obtain ⟨hl,hv⟩ := mixed_pi_integral (fun w : T => ν w.val) (fun w => f w.val) (fun w => hi w.val)
  have hn := mixed_pi_norm (fun w : T => ν w.val) (fun w => f w.val)
  have he := cylinder_integral (mixed_cylinder_open T).measurableSet _
    (mixed_idele_projection T ν ρ μ mass hm) _ (hl.mul_prod hg) u (by
      filter_upwards with y
      let q : RestrictedProduct (fun w : P => (fieldAt w)ˣ) bSet Filter.cofinite :=
        ⟨fun w => mellinFiniteUnit w y,mellinFinite_norm y⟩
      have hp : q ∈ restrictedWindow bSet T ↔ y ∈ (mixedCylinder T : Set U) := Iff.rfl
      change (∏ᶠ w, f w (q w)) * _ = _
      rw [restricted_finprod hout q]
      by_cases hq : q ∈ restrictedWindow bSet T
      · rw [Set.indicator_of_mem hq,Set.indicator_of_mem (hp.mp hq),← prod_coe_sort T]
        rfl
      rw [Set.indicator_of_not_mem hq,Set.indicator_of_not_mem (mt hp.mpr hq),zero_mul])
  refine ⟨he.1,he.2.1.trans ?_,he.2.2.trans ?_⟩
  · change (∫ x, r x ∂a) = _ at hv
    rw [integral_prod_mul r g,hv,finprod_eq_prod_of_mulSupport_subset _ (s:=T) ?_,← prod_coe_sort T]
    intro w hw
    exact by_contra fun h => hw (ho w h).1
  change (∫ x, ‖r x‖ ∂a) = _ at hn
  unfold massIntegral
  simp only [norm_mul]
  rw [integral_prod_mul (fun x => ‖r x‖) (fun x => ‖g x‖),hn,
    finprod_eq_prod_of_mulSupport_subset _ (s:=T) ?_,← prod_coe_sort T,norm_prod]
  · exact congrArg (· * _) (Finset.prod_congr rfl fun w _ => by
      rw [Complex.norm_real,Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _ )])
  intro w hw
  exact by_contra fun h => hw (by simp [(ho w h).2])

variable {X : ℝ} {a : Ideal (𝓞 F)}
local notation "r₀" => heckeExponents (S:=mixedPrimeSet E) («K»:=X) a
local notation "Ψ₀" => originalTests E mixedTraceChar L

omit [IsTotallyReal F] in
theorem tt_tri_finite_matrix (ha : a ≠ 0) (hx : (Ideal.absNorm a:ℝ) ≤ X)
    (x y : U) (i : Bool) (b : B) (w : P) :
    finiteTest r₀ E Ψ₀ w (matrixFinite w (ttTriMatrix x i b y)) =
      ttTriSlice E L a i b.isRight w ((ttTriPoint x b).2 w.maximalIdeal) (mellinFiniteUnit w y) := by
  let z := (ttTriPoint x b).2 w.maximalIdeal
  let u := mellinFiniteUnit w y
  let p := ttSingularRep w b.isRight i z u
  have he : matrixFinite w (ttTriMatrix x i b y) = p.val := by
    unfold p z
    cases b <;> cases i <;> ext r s <;> fin_cases r <;> fin_cases s <;> simp only [ttSingularRep,mixed,neg_zero] <;> rfl
  rw [he,finiteTest,ttTriSlice]
  by_cases hw : w ∈ E
  · rw [if_pos hw,dif_pos p.property,dif_pos hw]
    simp only [originalTests,dif_pos hw]
    rfl
  rw [if_neg hw,dif_neg hw,ttTriangularAt,if_neg u.ne_zero]
  split
  · rename_i H
    have hc : heckeExponents a H.choose = localExponent a w :=
      congrArg (localExponent a) H.choose_spec
    rw [hc]
    rfl
  · rename_i H
    have ho : ttOmitted (mixedPrimeSet E) X w := ⟨fun h' => hw ((mixed_prime_mem E w).mp h'), by
      intro hi
      obtain ⟨j,_,hj⟩ := mem_image.mp hi
      exact H ⟨j,hj⟩⟩
    rw [tt_omitted_degree _ X a ha hx w ho]
    rfl

variable (h : InfinitePlace F → ℕ) (hh : ∀ j, 2 ≤ h j)
local notation "Ψ" => eulerTest (fun j => 2*h j-1) r₀ E Ψ₀

include mass hρ hm hh in
theorem tt_tri_fibre (ha : a ≠ 0) (hx : (Ideal.absNorm a:ℝ) ≤ X)
    (x : U) (i : Bool) (b : B) :
    let z := ttTriPoint x b
    let k := fun y => Ψ (ttTriMatrix x i b y)
    Integrable k μ ∧
    (∫ y, k y ∂μ) = ttRadialTest false h (fun _ => if b.isRight then -1 else 1)
      (fun t => ttFiniteTensor (ttTriangleAt E L ν a i b.isRight) t *
        ∏ j, ttRadialFactor (h j) i) z ∧
    (∫ y, ‖k y‖ ∂μ) = ‖ttFiniteTensor (ttTriMassAt E L ν a i b.isRight) z.2‖ *
      (∫ y, ‖ttTriArch h b.isRight i z y‖ ∂Measure.pi (fun _ : V => ρ)) := by
  intro z k
  obtain ⟨S,hS,_⟩ := ideal_places ha
  let T := E ∪ S ∪ (tt_finite_numerator z.2).toFinset
  let f := fun w : P => ttTriSlice E L a i b.isRight w (z.2 w.maximalIdeal)
  have ht (w : P) (hw : w ∉ T) (y) : f w y = if ‖y.val‖ = 1 then 1 else 0 := by
    simp only [T,mem_union,Set.Finite.mem_toFinset,Set.mem_setOf_eq,not_or,not_not] at hw
    exact tt_tri_slice_tail E L a i b.isRight w hw.1.1 (hS w hw.1.2) _ hw.2 y
  have hf (w : P) := tt_tri_slice_integral E L ν mass a i b.isRight w (z.2 w.maximalIdeal)
  have hg := tt_tri_arch_integral ρ hρ h hh b.isRight i z
    (ttFiniteTensor (ttTriangleAt E L ν a i b.isRight))
  have hu : k = fun y : U => (∏ᶠ w, f w (mellinFiniteUnit w y)) *
      ttTriArch h b.isRight i z (fun j => mellinRealUnit j y) := by
    funext y
    simp only [k,eulerTest,tt_tri_finite_matrix E L ha hx,tt_tri_arch_matrix]
    rfl
  rw [hu]
  obtain ⟨hi,hv,hn⟩ := tt_tri_factor ν mass ρ μ hm T f ht (fun w => (hf w).1) _ hg.1
  refine ⟨hi,hv.trans (Eq.trans ?_ hg.2),hn⟩
  exact congrArg (· * _) (finprod_congr fun w => (hf w).2)

include mass hρ hm hh in
theorem tt_tri_local (ha : a ≠ 0) (hx : (Ideal.absNorm a:ℝ) ≤ X)
    (x : U) (i : Bool) :
    (∀ b, Integrable (fun y => Ψ (ttTriMatrix x i b y)) μ) ∧
    ttTriangleLocal x (fun b => ∫ y, ‖Ψ (ttTriMatrix x i b y)‖ ∂μ) := by
  have ht := tt_tri_fibre E L ν mass ρ hρ μ hm h hh ha hx x i
  refine ⟨fun b => (ht b).1,?_⟩
  let g := fun j => ttFiniteTensor (ttTriMassAt E L ν a i j)
  let c := fun b : B => ‖g b.isRight (ttTriPoint x b).2‖
  let K := tsupport (g false) ∪ tsupport (g true)
  have hc (j : Bool) : Continuous (g j) ∧ IsCompact (tsupport (g j)) :=
    tt_tri_mass_compact E L ν mass ha i j
  have hk : IsCompact K := (hc false).2.union (hc true).2
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn (hc false).1.continuousOn
  obtain ⟨S,hS⟩ := hk.exists_bound_of_continuousOn (hc true).1.continuousOn
  have hs (b) (hb : c b ≠ 0) : (ttTriPoint x b).2 ∈ K := by
    have h₀ : g b.isRight (ttTriPoint x b).2 ≠ 0 := norm_ne_zero_iff.mp hb
    cases b
    · exact Or.inl (subset_tsupport _ h₀)
    · exact Or.inr (subset_tsupport _ h₀)
  have hd : 0 ≤ max 0 (max R S) := le_max_left _ _
  have hb (b) : ‖c b‖ ≤ max 0 (max R S) := by
    by_cases he : c b = 0
    · rwa [he,norm_zero]
    have hm' := hs b he
    simp only [c,norm_norm]
    apply le_max_of_le_right
    cases b
    · exact le_max_of_le_left (hR _ hm')
    · exact le_max_of_le_right (hS _ hm')
  rw [show (fun b => ∫ y, ‖Ψ (ttTriMatrix x i b y)‖ ∂μ) = fun b =>
      c b * ∫ y, ‖ttTriArch h b.isRight i (ttTriPoint x b) y‖ ∂Measure.pi (fun _ : V => ρ)
      from funext fun b => (ht b).2.2]
  exact tt_tri_local_of_finite ρ hρ h hh x i c hk hd hs hb


include mass hρ hm hh in
theorem tt_tri_radial_sum (ha : a ≠ 0) (hx : (Ideal.absNorm a:ℝ) ≤ X)
    (x : U) (i : Bool) :
    let r := fun b : B => ttRadialTest false h (fun _ => if b.isRight then -1 else 1)
      (fun t => ttFiniteTensor (ttTriangleAt E L ν a i b.isRight) t *
        ∏ j, ttRadialFactor (h j) i) (ttTriPoint x b)
    Summable (fun b => ‖r b‖) ∧
    ttTriangularSum (fun j => 2*h j-1) r₀ E Ψ₀ μ x i =
      (∑' b : F, r (.inl b)) + ∑' b : Fˣ, r (.inr b) := by
  intro r
  have hv (b : B) : (∫ y, Ψ (ttTriMatrix x i b y) ∂μ) = r b :=
    (tt_tri_fibre E L ν mass ρ hρ μ hm h hh ha hx x i b).2.1
  have hs := tt_triangle_lattice (tt_triangle_estimate
    (tt_tri_local E L ν mass ρ hρ μ hm h hh ha hx x i).2)
  refine ⟨Summable.of_norm_bounded _ hs (fun b => ?_),?_⟩
  · rw [norm_norm,← hv]
    exact norm_integral_le_integral_norm _
  exact congrArg₂ (· + ·) (tsum_congr fun b => hv (.inl b)) (tsum_congr fun b => hv (.inr b))

variable [Countable F]
include mass hρ hm hh in
theorem tt_tri_absolute (ha : a ≠ 0) (hx : (Ideal.absNorm a:ℝ) ≤ X)
    (u : Set U) (hu : IsAddFundamentalDomain (Additive Fˣ) u μ)
    (x : U) (i : Bool) :
    let m := fun y => ∑' j : ((Fˣ × F) ⊕ (Fˣ × Fˣ)), ‖Ψ (ttShift (x,y) (ttTriangular i j))‖
    let r := fun b : B => ‖ttFiniteTensor (ttTriMassAt E L ν a i b.isRight) (ttTriPoint x b).2‖ *
      (∫ y, ‖ttTriArch h b.isRight i (ttTriPoint x b) y‖ ∂Measure.pi (fun _ : V => ρ))
    Summable r ∧ Integrable m (μ.restrict u) ∧
      (∫ y in u, m y ∂μ) = (∑' b : F, r (.inl b)) + ∑' b : Fˣ, r (.inr b) := by
  intro m r
  have even (j : V) : Even (2*h j-1+1) := ⟨h j, by have := hh j; omega⟩
  obtain ⟨hi,hs⟩ := tt_tri_local E L ν mass ρ hρ μ hm h hh ha hx x i
  obtain ⟨hi',he⟩ := tt_triangle_absolute (fun j => 2*h j-1) even r₀ E Ψ₀ μ u hu x i hi hs
  have hv (b : B) : (∫ y, ‖Ψ (ttTriMatrix x i b y)‖ ∂μ) = r b :=
    (tt_tri_fibre E L ν mass ρ hρ μ hm h hh ha hx x i b).2.2
  exact ⟨(tt_triangle_lattice (tt_triangle_estimate hs)).congr hv,hi',he.trans (congrArg₂ (· + ·) (tsum_congr fun b => hv (.inl b))
    (tsum_congr fun b => hv (.inr b)))⟩

end QuadraticTwists.Hilbert.Hecke
