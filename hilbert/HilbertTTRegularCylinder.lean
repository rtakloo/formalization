import HilbertTTAbsoluteRegular
import HilbertTTGammaLog
import HilbertTTRegularTruncation
import HilbertMixedPairIntegral
import HilbertMixedFourAxes
import HilbertOrbitProjection

/-! §26, lines 5795–5813 and 5839–5841. Integrate one regular orbit on the square
of the idèle group. Adapt the pairing of HilbertFiniteSeparated to
two multiplicative measures. The cylinder depends on the regular
parameter and is removed before any summation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation MeasureTheory MeasurableSpace
open scoped Classical nonZeroDivisors ENNReal
attribute [local instance] localMeas localBorel localProper mixedUnitBorel mixedUnitCountable
  mixedIdeleMeas mixedIdeleBorel
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

theorem tt_pair_tensor {ι : Type} [Fintype ι] {K : ι → Type}
    [∀ i, MeasurableSpace (K i)] (ν : ∀ i, Measure (K i)) [∀ i, SigmaFinite (ν i)]
    (f : ∀ i, K i × K i → ℂ) (hi : ∀ i, Integrable (f i) ((ν i).prod (ν i))) :
    let g := fun p : (∀ i, K i) × (∀ i, K i) => ∏ i, f i (p.1 i,p.2 i)
    let m := (Measure.pi ν).prod (Measure.pi ν)
    Integrable g m ∧ (∫ p, g p ∂m) = ∏ i, ∫ x, f i x ∂(ν i).prod (ν i) ∧
      (∫ p, ‖g p‖ ∂m) = ∏ i, ∫ x, ‖f i x‖ ∂(ν i).prod (ν i) := by
  intro g m
  let e : ((∀ i, K i) × (∀ i, K i)) ≃ᵐ (∀ i, K i × K i) :=
    { toFun := fun p i => (p.1 i,p.2 i)
      invFun := fun y => (fun i => (y i).1,fun i => (y i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := measurable_pi_lambda _ fun i =>
        ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
      measurable_invFun := (measurable_pi_lambda _ fun i => (measurable_pi_apply i).fst).prodMk
        (measurable_pi_lambda _ fun i => (measurable_pi_apply i).snd) }
  let ρ := fun i => (ν i).prod (ν i)
  have hp : MeasurePreserving e m (Measure.pi ρ) := by
    refine ⟨e.measurable, (Measure.pi_eq_generateFrom (fun _ => generateFrom_prod)
      (fun _ => isPiSystem_prod) (fun i => (ν i).toFiniteSpanningSetsIn.prod
        (ν i).toFiniteSpanningSetsIn) ?_).symm⟩
    intro s hs
    choose a ha b hb eq using hs
    have ha' : ∀ i, MeasurableSet (a i) := ha
    have hb' : ∀ i, MeasurableSet (b i) := hb
    rw [← funext eq, MeasurableEquiv.map_apply]
    have h : e ⁻¹' (Set.univ.pi fun i => a i ×ˢ b i) =
        (Set.univ.pi a) ×ˢ (Set.univ.pi b) := by
      ext x
      simp [Set.mem_pi,e,forall_and]
    unfold m
    rw [h,Measure.prod_prod,Measure.pi_pi,Measure.pi_pi,← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => (Measure.prod_prod _ _).symm
  letI : ∀ i, MeasureSpace (K i × K i) := fun i => ⟨ρ i⟩
  letI : ∀ i, SigmaFinite (volume : Measure (K i × K i)) := fun i => by
    change SigmaFinite ((ν i).prod (ν i))
    infer_instance
  let H := fun y : ∀ i, K i × K i => ∏ i, f i (y i)
  obtain ⟨ht,hv,hn⟩ := tensor_integral (Y:=fun i => K i × K i) f hi
  exact ⟨(hp.integrable_comp_emb e.measurableEmbedding (g:=H)).mpr ht,
    (hp.integral_comp' H).trans hv,(hp.integral_comp' (fun y => ‖H y‖)).trans hn⟩

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "P" => FinitePlace F
local notation "A" => AdeleRing (𝓞 F) F
local notation "U" => (AdeleRing (𝓞 F) F)ˣ
local notation "a₀" => arch IsTotallyReal.isReal
local notation "D" => (Ideal (𝓞 F))⁰
local notation "Reg" => {t : F // t ≠ 0 ∧ t ≠ 1}
local notation "ι" => algebraMap F A

variable (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) (ρ : Measure ℝˣ)
variable [∀ w, (ν w).IsHaarMeasure] [ρ.IsHaarMeasure]
variable (μ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ.IsHaarMeasure] [Countable F]
variable (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : μ (mixedIdeleStd F) = (∏ _v : InfinitePlace F, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))

include mass hm in
theorem tt_cylinder_integral (T : Finset P)
    (f : ∀ w : P, (fieldAt w)ˣ × (fieldAt w)ˣ → ℂ) (g : V → ℝˣ × ℝˣ → ℂ)
    (hf : ∀ w, Integrable (f w) ((ν w).prod (ν w)))
    (hg : ∀ v, Integrable (g v) (ρ.prod ρ))
    (u : U × U → ℂ)
    (hu : u = ((mixedCylinder T : Set U) ×ˢ (mixedCylinder T : Set U)).indicator
      (fun p => (∏ w ∈ T, f w (mellinFiniteUnit w p.1,mellinFiniteUnit w p.2)) *
        ∏ v, g v (mellinRealUnit v p.1,mellinRealUnit v p.2))) :
    Integrable u (μ.prod μ) ∧
      (∫ p, u p ∂μ.prod μ) =
        (∏ w ∈ T, ∫ x, f w x ∂(ν w).prod (ν w)) * ∏ v, ∫ y, g v y ∂ρ.prod ρ ∧
      (∫ p, ‖u p‖ ∂μ.prod μ) =
        (∏ w ∈ T, ∫ x, ‖f w x‖ ∂(ν w).prod (ν w)) * ∏ v, ∫ y, ‖g v y‖ ∂ρ.prod ρ := by
  letI := mixed_idele_sigma_finite μ
  letI : ∀ w : T, SigmaFinite (ν w.val) := fun w => mixed_finite_unit_sigma w.val _
  letI : SigmaFinite ρ := mixed_real_unit_sigma _
  let a := Measure.pi fun w : T => ν w.val
  let b := Measure.pi fun _ : V => ρ
  let c := mixedCylinder T
  let p := mixedIdeleProj T
  have ha := mixed_idele_projection T ν ρ μ mass hm
  have h : MeasurePreserving (Prod.map p p) ((μ.prod μ).restrict ((c:Set U) ×ˢ (c:Set U)))
      ((a.prod b).prod (a.prod b)) := by
    rw [← Measure.prod_restrict]
    exact ha.prod ha
  let L := fun x : (∀ w : T, (fieldAt w.val)ˣ) × (∀ w : T, (fieldAt w.val)ˣ) =>
    ∏ w : T, f w.val (x.1 w,x.2 w)
  let M := fun x : (V → ℝˣ) × (V → ℝˣ) => ∏ v, g v (x.1 v,x.2 v)
  obtain ⟨hl,hv,hn⟩ := tt_pair_tensor (fun w : T => ν w.val) (fun w => f w.val) (fun w => hf w.val)
  obtain ⟨hr,hw,ho⟩ := tt_pair_tensor (fun _ : V => ρ) g hg
  have hq := (mixed_axes_preserving a b a b).comp h
  have hs := (mixed_cylinder_open T).measurableSet
  have he := cylinder_integral (hs.prod hs) _ hq _ (hl.mul_prod hr) u (by
    rw [hu]
    simp only [← prod_coe_sort T]
    exact Filter.EventuallyEq.rfl)
  refine ⟨he.1,he.2.1.trans ?_,he.2.2.trans ?_⟩
  · rw [integral_prod_mul L M]
    change (∫ x, L x ∂a.prod a) = _ at hv
    change (∫ x, M x ∂b.prod b) = _ at hw
    rw [hv,hw,← prod_coe_sort T]
  change (∫ x, ‖L x‖ ∂a.prod a) = _ at hn
  change (∫ x, ‖M x‖ ∂b.prod b) = _ at ho
  unfold massIntegral
  simp only [norm_mul]
  rw [integral_prod_mul (fun x => ‖L x‖) (fun x => ‖M x‖),hn,ho,← prod_coe_sort T]

variable (E : Finset (FinitePlace F)) (f : LocalTests F)
local notation "K" => fieldAt
def ttOrbitAt (m : D) (t : Reg) (w : P) (p : (K w)ˣ × (K w)ˣ) : ℂ :=
  if w ∈ E then ttRegularValue w (f.test w) (ttEmb w t.val)
    (fun he => t.property.2 ((ttEmb w).injective (he.trans (map_one _).symm))) p
  else sphericalMatrix w (localExponent m.val w) (ttRegularMatrix (ttEmb w t.val) p)

omit [IsTotallyReal F] [Countable F] in
theorem tt_regular_units (w : P) (t : K w) (ht : t ≠ 1)
    (ha : Valued.v (t/(1-t)) = ttVal 0) (hb : Valued.v (1+t/(1-t)) = ttVal 0)
    (p : (K w)ˣ × (K w)ˣ) :
    sphericalMatrix w 0 (ttRegularMatrix t p) =
      if ‖p.1.val‖ = 1 ∧ ‖p.2.val‖ = 1 then 1 else 0 := by
  have hv (x : (K w)ˣ) : ‖x.val‖ = 1 ↔ Valued.v x.val = ttVal 0 := by
    simpa using tt_norm_val w x.val 0
  rw [sphericalMatrix,tt_matrix_support]
  have he : (∃ z : (K w)ˣ, ttLocalTest Valued.v (0:ℤ) ((z:K w) • ttRegularMatrix t p)) ↔
      Valued.v p.1.val = ttVal 0 ∧ Valued.v p.2.val = ttVal 0 := by
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨i,hi⟩ := tt_layer_cover Valued.v z
      obtain ⟨j,hj⟩ := tt_layer_cover Valued.v p.1
      obtain ⟨l,hl⟩ := tt_layer_cover Valued.v p.2
      have h := (tt_local_support Valued.v ht ha hb 0 i j l z p.1 p.2 hi hj hl).mp hz
      rw [hj,hl,show j = 0 by omega,show l = 0 by omega]
      exact ⟨rfl,rfl⟩
    rintro ⟨h₁,h₂⟩
    exact ⟨1,(tt_local_support Valued.v ht ha hb 0 0 0 0 1 p.1 p.2
      (by simp [ttVal]) h₁ h₂).mpr (by norm_num)⟩
  simp only [hv,he,shellWeight,Nat.cast_zero,neg_zero,zero_div,Real.rpow_zero,Complex.ofReal_one]

include mass in
omit [IsTotallyReal F] [Countable F] in
theorem tt_at_integrable (m : D) (t : Reg) (w : P) :
    Integrable (ttOrbitAt E f m t w) ((ν w).prod (ν w)) := by
  let z := ttEmb w t.val
  have hz : z ≠ 1 := fun h => t.property.2 ((ttEmb w).injective (h.trans (map_one _).symm))
  have hz0 : z ≠ 0 := (map_ne_zero _).mpr t.property.1
  have hd := sub_ne_zero.mpr hz.symm
  have hx := div_ne_zero hz0 hd
  have hy : 1+z/(1-z) ≠ 0 := by
    rw [show 1+z/(1-z) = (1-z)⁻¹ by field_simp]
    exact inv_ne_zero hd
  obtain ⟨i,hi⟩ := tt_layer_cover Valued.v (Units.mk0 _ hx)
  obtain ⟨j,hj⟩ := tt_layer_cover Valued.v (Units.mk0 _ hy)
  change Valued.v (z/(1-z)) = ttVal i at hi
  change Valued.v (1+z/(1-z)) = ttVal j at hj
  unfold ttOrbitAt
  by_cases hw : w ∈ E
  · obtain ⟨_,_,_,h⟩ := tt_exceptional_mass w _ (f.cont w) (f.compact w)
    simpa only [ttOrbitAt,if_pos hw,z] using (h (ν w) (mass w) z hz i j hi hj).1
  letI : LocallyCompactSpace (K w)ˣ :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := K w)).locallyCompactSpace
  letI : (Valued.v : Valuation (K w) (WithZero (Multiplicative ℤ))).IsDiscrete := by
    obtain ⟨p,hp⟩ := completion_generator w.maximalIdeal
    exact ⟨⟨p,hp⟩⟩
  have he : ttLayer (Valued.v : Valuation (K w) (WithZero (Multiplicative ℤ))) 0 =
      Units.val ⁻¹' unitShell w := by
    ext a
    change Valued.v (a:K w) = ttVal 0 ↔ ‖(a:K w)‖ = 1
    simpa using (tt_norm_val w a 0).symm
  have hs := tt_support_mass Valued.v hz hi hj (ν w) (by
    rw [he]
    exact (isClosed_eq continuous_norm continuous_const).measurableSet.preimage
      Units.continuous_val.measurable) (he.symm ▸ mass w) (localExponent m.val w)
  simp only [if_neg hw]
  rw [tt_spherical_indicator]
  apply (integrable_indicator_iff hs.1).mpr
  exact integrableOn_const.mpr (Or.inr (by rw [hs.2]; exact ENNReal.natCast_lt_top _))

omit [IsTotallyReal F] [Countable F] in
theorem tt_orbit_tail (m : D) (t : Reg) :
    ∃ T : Finset P, E ⊆ T ∧ ∀ w ∉ T, ∀ p,
      ttOrbitAt E f m t w p = if ‖p.1.val‖ = 1 ∧ ‖p.2.val‖ = 1 then 1 else 0 := by
  obtain ⟨S,hS,_⟩ := ideal_places (nonZeroDivisors.coe_ne_zero m)
  let x := t.val/(1-t.val)
  have hd := sub_ne_zero.mpr t.property.2.symm
  have hx : x ≠ 0 := div_ne_zero t.property.1 hd
  have hy : 1+x ≠ 0 := by
    rw [show 1+x = (1-t.val)⁻¹ by unfold x; field_simp]
    exact inv_ne_zero hd
  let B := ((FinitePlace.mulSupport_finite hx).union (FinitePlace.mulSupport_finite hy)).toFinset
  refine ⟨E ∪ (S ∪ B),subset_union_left,?_⟩
  intro w hw p
  simp only [mem_union,not_or] at hw
  have h : w x = 1 ∧ w (1+x : F) = 1 := by
    simpa [B,Function.mem_mulSupport] using hw.2.2
  have hv (a : F) (ha : w a = 1) : Valued.v (ttEmb w a) = ttVal 0 := by
    apply (tt_norm_val w _ 0).mp
    simp [ttEmb,FinitePlace.norm_embedding_eq,ha]
  rw [ttOrbitAt,if_neg hw.1,hS w hw.2.1]
  exact tt_regular_units w _ (fun h => t.property.2 ((ttEmb w).injective (h.trans (map_one _).symm)))
    (by simpa only [x,map_div₀,map_sub,map_one] using hv _ h.1)
    (by simpa only [x,map_div₀,map_add,map_sub,map_one] using hv _ h.2) p

variable (S : Set (Ideal (𝓞 F))) (hS : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∈ S ↔ w ∈ E)

include hS in
omit [IsTotallyReal F] [Countable F] in
theorem tt_finite_matrix (X : ℝ) (m : D) (hx : (Ideal.absNorm m.val:ℝ) ≤ X)
    (t : Reg) (p : U × U) (w : P) :
    finiteTest (heckeExponents (S:=S) («K»:=X) m.val) E f w
      (matrixFinite w (ttRegularMatrix (ι t.val) p)) =
        ttOrbitAt E f m t w (mellinFiniteUnit w p.1,mellinFiniteUnit w p.2) := by
  let q := (mellinFiniteUnit w p.1,mellinFiniteUnit w p.2)
  have he : matrixFinite w (ttRegularMatrix (ι t.val) p) =
      ttRegularMatrix (ttEmb w t.val) q := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he,finiteTest,ttOrbitAt]
  by_cases hw : w ∈ E
  · have hd : (ttRegularMatrix (ttEmb w t.val) q).det ≠ 0 := by
      rw [ttRegularMatrix_det]
      exact mul_ne_zero (mul_ne_zero q.1.ne_zero q.2.ne_zero)
        (sub_ne_zero.mpr (fun h => t.property.2 ((ttEmb w).injective (h.symm.trans (map_one _).symm))))
    rw [if_pos hw,if_pos hw,dif_pos hd]
    rfl
  rw [if_neg hw,if_neg hw]
  split
  · rename_i h
    have hc : heckeExponents m.val h.choose = localExponent m.val w := by
      exact congrArg (localExponent m.val) h.choose_spec
    rw [hc]
  · rename_i h
    have ho : ttOmitted S X w := ⟨fun h' => hw ((hS w).mp h'), by
      intro hi
      obtain ⟨j,_,hj⟩ := mem_image.mp hi
      exact h ⟨j,hj⟩⟩
    rw [tt_omitted_degree S X m.val (nonZeroDivisors.coe_ne_zero m) hx w ho]

omit [Countable F] in
theorem tt_arch_matrix (v : V) (t : F) (p : U × U) :
    matrixReal v (ttRegularMatrix (ι t) p) =
      ttRegularMatrix (a₀ t v) (mellinRealUnit v p.1,mellinRealUnit v p.2) := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact map_mul (realAxisCoord v) p.1.val p.2.val
  · change realAxisCoord v (p.1.val * ι t) = realAxisCoord v p.1.val * a₀ t v
    rw [map_mul]
    exact congrArg (realAxisCoord v p.1.val * ·)
      (InfinitePlace.Completion.extensionEmbedding_of_isReal_coe (IsTotallyReal.isReal v) t)
  · rfl
  exact map_one (realAxisCoord v)

def ttEulerPair (X : ℝ) (m : D) (t : Reg) (h : V → ℕ) (p : U × U) :=
  eulerTest (fun v => 2*h v-1) (heckeExponents (S:=S) («K»:=X) m.val) E f
    (ttRegularMatrix (ι t.val) p)

include hS in
omit [Countable F] in
theorem tt_cylinder_pullback (X : ℝ) (m : D) (hx : (Ideal.absNorm m.val:ℝ) ≤ X)
    (t : Reg) (h : V → ℕ) (T : Finset P)
    (ht : ∀ w ∉ T, ∀ p, ttOrbitAt E f m t w p =
      if ‖p.1.val‖ = 1 ∧ ‖p.2.val‖ = 1 then 1 else 0) :
    ttEulerPair E f S X m t h =
      ((mixedCylinder T : Set U) ×ˢ (mixedCylinder T : Set U)).indicator
      (fun p => (∏ w ∈ T, ttOrbitAt E f m t w (mellinFiniteUnit w p.1,mellinFiniteUnit w p.2)) *
        ∏ v, realProjector (2*h v-1) (ttRegularMatrix (a₀ t.val v) (mellinRealUnit v p.1,mellinRealUnit v p.2))) := by
  funext p
  simp only [ttEulerPair,eulerTest,tt_finite_matrix E f S hS X m hx t p,tt_arch_matrix]
  let B := fun w : P => {y : (K w)ˣ × (K w)ˣ | ‖y.1.val‖ = 1 ∧ ‖y.2.val‖ = 1}
  let q : RestrictedProduct (fun w : P => (K w)ˣ × (K w)ˣ) B Filter.cofinite :=
    ⟨fun w => (mellinFiniteUnit w p.1,mellinFiniteUnit w p.2),
      (mellinFinite_norm p.1).and (mellinFinite_norm p.2)⟩
  have hp : q ∈ restrictedWindow B T ↔ p ∈ ((mixedCylinder T : Set U) ×ˢ (mixedCylinder T : Set U)) :=
    ⟨fun hh => ⟨fun w hw => (hh w hw).1,fun w hw => (hh w hw).2⟩,
      fun hh w hw => ⟨hh.1 w hw,hh.2 w hw⟩⟩
  have he := restricted_finprod (s:=T) («A»:=B) (f:=ttOrbitAt E f m t)
    (fun w hw => funext fun y => by simp only [ht w hw,B,Set.indicator,Set.mem_setOf_eq]) q
  change (∏ᶠ w, ttOrbitAt E f m t w (q w)) * _ = _
  rw [he]
  by_cases hq : q ∈ restrictedWindow B T
  · rw [Set.indicator_of_mem hq,Set.indicator_of_mem (hp.mp hq)]
    rfl
  rw [Set.indicator_of_not_mem hq,Set.indicator_of_not_mem (mt hp.mpr hq),zero_mul]

include hS in
omit [IsTotallyReal F] [Countable F] in
theorem tt_split_stage {M : Type} [CommMonoid M] (T : Finset P) (hE : E ⊆ T)
    (a b : P → M) (c : E → M)
    (ha : ∀ w ∉ T, a w = 1) (hb : ∀ w ∉ E, a w = b w) (hc : ∀ w : E, a w.val = c w) :
    (∏ w ∈ T, a w) =
      (∏ᶠ w : P, if w.maximalIdeal.asIdeal ∉ S then b w else 1) * (∏ w, c w) := by
  have hu : Function.mulSupport (fun w : P => if w.maximalIdeal.asIdeal ∉ S then b w else 1)
      ⊆ ((T \ E : Finset P) : Set P) := by
    intro w hw
    have h : w ∉ E := by
      intro he
      exact hw (if_neg (not_not.mpr ((hS w).mpr he)))
    apply mem_sdiff.mpr
    refine ⟨?_,h⟩
    by_contra ht
    apply hw
    simp [← hb w h,ha w ht]
  rw [finprod_eq_prod_of_mulSupport_subset _ hu,← prod_sdiff hE,← prod_attach E]
  exact congrArg₂ (· * ·) (prod_congr rfl fun w hw => by
    have hn := (mem_sdiff.mp hw).2
    rw [hb w hn,if_pos (fun h => hn ((hS w).mp h))]) (prod_congr rfl fun w _ => hc w)

include mass in
omit [IsTotallyReal F] [Countable F] in
theorem tt_orbit_tail_integrals (m : D) (t : Reg) (w : P)
    (ht : ∀ p, ttOrbitAt E f m t w p = if ‖p.1.val‖ = 1 ∧ ‖p.2.val‖ = 1 then 1 else 0) :
    (∫ x, ttOrbitAt E f m t w x ∂(ν w).prod (ν w)) = 1 ∧
    (∫ x, ‖ttOrbitAt E f m t w x‖ ∂(ν w).prod (ν w)) = 1 := by
  letI := mixed_finite_unit_sigma w (ν w)
  let B := (Units.val ⁻¹' unitShell w : Set (K w)ˣ)
  have hb : MeasurableSet B :=
    (isClosed_eq continuous_norm continuous_const).measurableSet.preimage Units.continuous_val.measurable
  have hf : ttOrbitAt E f m t w = (B ×ˢ B).indicator (fun _ => (1:ℂ)) := by
    funext p
    by_cases h : p ∈ B ×ˢ B
    · rw [ht,if_pos (show ‖p.1.val‖ = 1 ∧ ‖p.2.val‖ = 1 from h),Set.indicator_of_mem h]
    rw [ht,if_neg (show ¬ (‖p.1.val‖ = 1 ∧ ‖p.2.val‖ = 1) from h),Set.indicator_of_not_mem h]
  have hg : (fun p => ‖ttOrbitAt E f m t w p‖) = (B ×ˢ B).indicator (fun _ => (1:ℝ)) := by
    funext p
    by_cases h : p ∈ B ×ˢ B <;> simp [hf,h]
  have hB : ν w B = 1 := mass w
  rw [hg,hf,integral_indicator_const _ (hb.prod hb),integral_indicator_const _ (hb.prod hb)]
  simp [Measure.real,Measure.prod_prod,hB]
include hS mass in
omit [IsTotallyReal F] [Countable F] in
theorem tt_stage_evaluation (m : D) (t : Reg) (T : Finset P) (hE : E ⊆ T)
    (ht : ∀ w ∉ T, ∀ p, ttOrbitAt E f m t w p =
      if ‖p.1.val‖ = 1 ∧ ‖p.2.val‖ = 1 then 1 else 0) :
    let G := ∏ᶠ w : P, if w.maximalIdeal.asIdeal ∉ S then
      ttGoodIntegral w (ν w) t.val (localExponent m.val w) else 1
    (∏ w ∈ T, ∫ x, ttOrbitAt E f m t w x ∂(ν w).prod (ν w)) = G * ttOrbitBad E f ν t ∧
    (∏ w ∈ T, ∫ x, ‖ttOrbitAt E f m t w x‖ ∂(ν w).prod (ν w)) = ‖G‖ * ttBadAbs E f ν t := by
  intro G
  constructor
  · unfold G ttOrbitBad
    apply tt_split_stage E S hS T hE
    · exact fun w hw => (tt_orbit_tail_integrals ν mass E f m t w (ht w hw)).1
    · intro w hw
      simp only [ttOrbitAt,if_neg hw,ttGoodIntegral,ttEmb]
    · intro w
      simp only [ttOrbitAt,if_pos w.property]
  unfold G ttBadAbs
  rw [tt_good_abs_product,← prod_attach E]
  apply tt_split_stage E S hS T hE
  · exact fun w hw => (tt_orbit_tail_integrals ν mass E f m t w (ht w hw)).2
  · intro w hw
    simp only [ttOrbitAt,if_neg hw,ttGoodAbsAt]
  · intro w
    simp only [ttOrbitAt,if_pos w.property,ttBadAbsAt]

include hS mass hm in
theorem tt_regdef_integral (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (X : ℝ) (m : D) (hx : (Ideal.absNorm m.val:ℝ) ≤ X)
    (t : Reg) (h : V → ℕ) (hh : ∀ v, 2 ≤ h v) :
    let G := ∏ᶠ w : P, if w.maximalIdeal.asIdeal ∉ S then
      ttGoodIntegral w (ν w) t.val (localExponent m.val w) else 1
    let R := fun (v : V) (p : ℝˣ × ℝˣ) => realProjector (2*h v-1) (ttRegularMatrix (a₀ t.val v) p)
    let u := ttRegdef (eulerTest (fun v => 2*h v-1) (heckeExponents (S:=S) («K»:=X) m.val) E f) t
    Integrable u (μ.prod μ) ∧
    (∫ p, u p ∂μ.prod μ) = G * ttOrbitBad E f ν t * ∏ v, ∫ y, R v y ∂ρ.prod ρ ∧
    (∫ p, ‖u p‖ ∂μ.prod μ) = ‖G‖ * ttBadAbs E f ν t * ∏ v, ∫ y, ‖R v y‖ ∂ρ.prod ρ := by
  intro G R u
  obtain ⟨T,hE,ht⟩ := tt_orbit_tail E f m t
  have hr (v : V) : Integrable (R v) (ρ.prod ρ) :=
    tt_real_absolute ρ hρ ((map_ne_zero
      (InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v))).mpr t.property.1) (hh v)
  obtain ⟨hi,hv,hn⟩ := tt_cylinder_integral ν ρ μ mass hm T (ttOrbitAt E f m t) R
    (tt_at_integrable ν mass E f m t) hr _ (tt_cylinder_pullback E f S hS X m hx t h T ht)
  obtain ⟨hv',hn'⟩ := tt_stage_evaluation ν mass E f S hS m t T hE ht
  letI := mixed_idele_sigma_finite μ
  letI := tt_idele_countable (F:=F)
  have hp := ttChange_preserving μ
  let g := ttEulerPair E f S X m t h
  have he : u = g ∘ ttChange U := by
    funext p
    unfold u ttRegdef g
    simp only [Function.comp_apply,ttEulerPair,ttRegularMatrix_change]
  rw [he]
  refine ⟨(hp.integrable_comp_emb (ttChange U).measurableEmbedding (g:=g)).mpr hi,
    (hp.integral_comp' g).trans (hv.trans ?_),
    (hp.integral_comp' (fun p => ‖g p‖)).trans (hn.trans ?_)⟩
  · rw [hv']
  rw [hn']

open Real
variable (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))

include hρ in
omit [Countable F] [IsTotallyReal F] in
theorem tt_regular_diagonal_product (h : V → ℕ) (hh : ∀ v, 2 ≤ h v) :
    (↑(spectralDen E (fun v => 2*h v-1) * spectralGamma h ^ 2) : ℂ) =
      Complex.ofReal (√(absDiscWW F)*zetaWW E) *
        ∏ v, ∫ y : ℝˣ, realProjector (2*h v-1) !![y.val,0;0,1] ∂ρ := by
  rw [spectralDen,spectralGamma,mul_assoc,← prod_pow,← prod_mul_distrib,
    Complex.ofReal_mul,Complex.ofReal_prod]
  apply congrArg (Complex.ofReal (√(absDiscWW F)*zetaWW E) * ·)
  refine prod_congr rfl fun v _ => ?_
  have hp := hh v
  rw [(tt_real_diagonal ρ hρ hp).2,← tt_gamma_mass (show 0 < h v by omega)
    (show 2*h v-1+1 = h v+h v by omega),ttGammaMass,ttRealMass,show 2*h v-1+1 = 2*h v by omega]
  push_cast
  rfl

include mass hm hρ in
theorem tt_regdef_normalized (X : ℝ) (m : D) (hx : (Ideal.absNorm m.val:ℝ) ≤ X)
    (t : Reg) (h : V → ℕ) (hh : ∀ v, 2 ≤ h v) :
    let n := fun v => 2*h v-1
    let d := (↑(spectralDen E n * spectralGamma h ^ 2) : ℂ)
    let u := ttRegdef (eulerTest n (heckeExponents (S:=mixedPrimeSet E) («K»:=X) m.val) E f) t
    Integrable u (μ.prod μ) ∧
      (∫ p, u p ∂μ.prod μ) / d = ttNormalizedOrbit E ρ f ν h m t ∧
      (∫ p, ‖u p‖ ∂μ.prod μ) / ‖d‖ = ttAbsoluteOrbit E ρ f ν h m t := by
  intro n d u
  obtain ⟨hi,hv,hn⟩ := tt_regdef_integral ν ρ μ mass hm E f (mixedPrimeSet E)
    (mixed_prime_mem E) hρ X m hx t h hh
  have hd := zero_lt_one.trans_le (disc_bound F)
  have hz := zero_lt_one.trans_le (zeta_bound E)
  refine ⟨hi,?_,?_⟩
  · unfold u d n
    rw [hv,tt_regular_diagonal_product ρ E hρ h hh,ttNormalizedOrbit,
      ttRegularReal,prod_div_distrib]
    ring
  unfold u d n
  rw [hn,tt_regular_diagonal_product ρ E hρ h hh,ttAbsoluteOrbit,
    ← tt_good_abs_product,norm_mul,norm_prod,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    ttAbsRealProduct,prod_div_distrib]
  ring

include mass hm hρ in
theorem tt_regdef_sum (X : ℝ) (m : D) (hx : (Ideal.absNorm m.val:ℝ) ≤ X)
    (cop : ∀ w ∈ E, ¬ w.maximalIdeal.asIdeal ∣ m.val)
    (h : V → ℕ) (hh : ∀ v, 2 ≤ h v) :
    let n := fun v => 2*h v-1
    let d := (↑(spectralDen E n * spectralGamma h ^ 2) : ℂ)
    let u := ttRegdef (eulerTest n (heckeExponents (S:=mixedPrimeSet E) («K»:=X) m.val) E f)
    let R := ttRegularRemainder E (mixedPrimeSet E) ρ f ν (absDiscWW F) (zetaWW E) h m.val
    (∀ t, Integrable (u t) (μ.prod μ)) ∧
      (Summable fun t => ∫ p, ‖u t p‖ ∂μ.prod μ) ∧
      (HasSum (fun t => ∫ p, u t p ∂μ.prod μ) (R * d)) ∧
      (∑' t, ∫ p, u t p ∂μ.prod μ) / d = R := by
  intro n d u R
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr
    (mul_pos (spectralDen_pos E n (fun v => by unfold n; have := hh v; omega))
      (pow_pos (spectralGamma_pos h (fun v => by have := hh v; omega)) 2)).ne'
  obtain ⟨_,_,ha⟩ := tt_absolute_regular E f zero_lt_one
  obtain ⟨hs,_,hr,_⟩ := ha ρ hρ ν mass h hh m cop
  have he := fun t => tt_regdef_normalized ν ρ μ mass hm E f hρ X m hx t h hh
  have hv : HasSum (fun t => ∫ p, u t p ∂μ.prod μ) (R * d) := by
    have eq : (fun t => ∫ p, u t p ∂μ.prod μ) = fun t => ttNormalizedOrbit E ρ f ν h m t * d :=
      funext fun t => (div_eq_iff hd).mp (he t).2.1
    rw [eq]
    exact hr.mul_right d
  refine ⟨fun t => (he t).1,?_,hv,by rw [hv.tsum_eq,mul_div_cancel_right₀ _ hd]⟩
  exact (hs.mul_right ‖d‖).congr fun t =>
    ((div_eq_iff (norm_ne_zero_iff.mpr hd)).mp (he t).2.2).symm

end QuadraticTwists.Hilbert.Hecke
