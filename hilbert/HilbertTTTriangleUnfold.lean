import HilbertTTRadialLift
import HilbertTTPacketRemainder
import HilbertEulerScalar

/-! §26, lines 5843–5865. Unfold the second torus at a fixed first
idèle. The rational diagonal translates are inverted in the Weyl
branch. The factor y in w a(y) = y a(1/y) w is removed using
invariance under idèle scalars, not merely rational scalars.
The hypotheses about norms on the unfolded domain are the local
summability problem discussed in lines 5866–5878. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Matrix
open scoped Classical ENNReal
attribute [local instance] localMeas localBorel localProper mixedUnitBorel mixedUnitCountable
  mixedIdeleMeas mixedIdeleBorel mixedTorusAction mixedTorusVAdd
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
variable {F : Type} [Field F] [NumberField F]
local notation "U" => (AdeleRing (𝓞 F) F)ˣ
local notation "A" => AdeleRing (𝓞 F) F
local notation "ι" => algebraMap F A
local notation "M₂" => Matrix (Fin 2) (Fin 2) A
local notation "B" => (F ⊕ Fˣ)
local notation "J" => ((Fˣ × F) ⊕ (Fˣ × Fˣ))
local notation "G" => Additive Fˣ

def ttTriMatrix (x : U) (w : Bool) (a : B) (z : U) : M₂ :=
  (match a with
  | .inl b => !![(z:A),ι b * (x⁻¹:Aˣ).val;0,1]
  | .inr b => !![(z:A),0;ι (b:F) * x.val * z.val,1]) *
  (if w then !![0,-1;1,0] else 1)

def ttSecondIndex (w : Bool) : (B × G) ≃ J :=
  let e : G ≃ Fˣ := if w then Additive.toMul.trans (Equiv.inv Fˣ) else Additive.toMul
  ((Equiv.prodCongr (Equiv.refl B) e).trans (Equiv.sumProdDistrib F Fˣ Fˣ)).trans
    (Equiv.sumCongr (Equiv.prodComm F Fˣ) (Equiv.prodComm Fˣ Fˣ))

def ttSecondArg (x : U) (w : Bool) (y : U) : U := x⁻¹ * (if w then y⁻¹ else y)

theorem tt_second_matrix (x y : U) (w : Bool) (a : B) (g : G) :
    ttShift (x,y) (ttTriangular w (ttSecondIndex w (a,g))) =
    (if w then y.val else (1:A)) • ttTriMatrix x w a (ttSecondArg x w (g +ᵥ y)) := by
  change _ = _ • ttTriMatrix x w a (ttSecondArg x w (Units.map (ι).toMonoidHom g.toMul * y))
  have h : y.val * (y⁻¹).val = 1 := y.val_inv
  have hh : x.val * (x⁻¹).val = 1 := x.val_inv
  cases w <;> rcases a with (b|b) <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [ttShift,ttTriangular,ttSecondIndex,ttTriMatrix,ttSecondArg,mixed,
      RingHom.mapMatrix_apply,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,
      _root_.mul_inv_rev,← map_inv] <;> ring_nf
  all_goals simp only [mul_assoc,hh,h,mul_one,show x.val * ((x⁻¹).val * (y⁻¹).val) = (y⁻¹).val by rw [← mul_assoc,hh,one_mul]]

variable [IsTotallyReal F] {S : Set (Ideal (𝓞 F))} {K : ℝ}
    (n : InfinitePlace F → ℕ) (even : ∀ j, Even (n j+1)) (d : Places S K → ℕ)
    (E : Finset (FinitePlace F)) (f : LocalTests F)
local notation "Ψ" => eulerTest n d E f

include even in
theorem tt_idele_scalar (y : U) (M : M₂) : Ψ (y.val • M) = Ψ M := by
  unfold eulerTest
  congr 1
  · apply finprod_congr
    intro w
    change finiteTest d E f w ((mellinFiniteUnit w y).val • matrixFinite w M) = _
    exact finite_scalar d E f w _ (mellinFiniteUnit w y).ne_zero
  apply Finset.prod_congr rfl
  intro j _
  have hm : matrixReal j (y.val • M) = (mellinRealUnit j y).val • matrixReal j M := by
    ext i k
    exact map_mul (realAxisCoord j) y.val (M i k)
  rw [hm]
  exact real_scalar _ (even j) _ (mellinRealUnit j y).ne_zero


include even in
theorem tt_triangle_period (x y : U) (w : Bool) :
    ttPeriodSingular Ψ w (x,y) =
    ∑' p : B × G, Ψ (ttTriMatrix x w p.1 (ttSecondArg x w (p.2 +ᵥ y))) := by
  rw [ttPeriodSingular,← (ttSecondIndex w).tsum_eq]
  apply tsum_congr
  rintro ⟨a,g⟩
  rw [tt_second_matrix]
  cases w
  · simp
  exact tt_idele_scalar n even d E f y _

variable [Countable F] (μ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ.IsHaarMeasure]
    (u : Set (AdeleRing (𝓞 F) F)ˣ) (hu : IsAddFundamentalDomain (Additive Fˣ) u μ)

def ttSecondEquiv (x : U) (w : Bool) : U ≃ᵐ U :=
  if w then (MeasurableEquiv.inv U).trans (MeasurableEquiv.mulLeft x⁻¹)
  else MeasurableEquiv.mulLeft x⁻¹

theorem tt_second_preserving (x : U) (w : Bool) :
    MeasurePreserving (ttSecondEquiv x w) μ μ := by
  letI := adelic_local F
  letI := tt_idele_countable (F:=F)
  letI : T2Space A := by
    unfold AdeleRing InfiniteAdeleRing IsDedekindDomain.FiniteAdeleRing
    infer_instance
  letI : LocallyCompactSpace U := (mixed_units_closed (M:=A)).locallyCompactSpace
  cases w
  · exact measurePreserving_mul_left μ x⁻¹
  exact (measurePreserving_mul_left μ x⁻¹).comp (Measure.measurePreserving_inv μ)


omit [IsTotallyReal F] [Countable F] in
theorem tt_second_equiv_apply (x y : U) (w : Bool) :
    ttSecondEquiv x w y = ttSecondArg x w y := by cases w <;> rfl

include hu in
theorem tt_second_unfold (x : U) (w : Bool) (H : B → U → ℂ)
    (hi : ∀ a, Integrable (H a) μ)
    (hs : Summable fun a => ∫ z, ‖H a z‖ ∂μ) :
    let T := fun y => ∑' p : B × G, H p.1 (ttSecondArg x w (p.2 +ᵥ y))
    Integrable T (μ.restrict u) ∧
      (∫ y in u, T y ∂μ) =
      (∑' b : F, ∫ z, H (.inl b) z ∂μ) + ∑' b : Fˣ, ∫ z, H (.inr b) z ∂μ := by
  intro T
  letI : Countable Fˣ := Function.Injective.countable
    ((fun _ _ e => Units.ext e) : Function.Injective (Units.val : Fˣ → F))
  letI : Countable G := (Additive.toMul : G ≃ Fˣ).injective.countable
  letI : MeasurableSpace G := ⊤
  have mp (g : G) : MeasurePreserving (fun y : U => g +ᵥ y) μ μ :=
    measurePreserving_mul_left μ (Units.map (ι).toMonoidHom g.toMul)
  letI : MeasurableConstVAdd G U := ⟨fun g => (mp g).measurable⟩
  letI : MeasurableVAdd G U := ⟨fun _ => measurable_of_countable _⟩
  letI : VAddInvariantMeasure G U μ :=
    ⟨fun g s h => (mp g).measure_preimage h.nullMeasurableSet⟩
  have hp := tt_second_preserving μ x w
  let V := fun a => H a ∘ ttSecondEquiv x w
  have hj (a) : Integrable (V a) μ :=
    (hp.integrable_comp_emb (ttSecondEquiv x w).measurableEmbedding).mpr (hi a)
  have hm : Summable (fun a => ∫ z, ‖V a z‖ ∂μ) :=
    hs.congr fun a => (hp.integral_comp' (fun z => ‖H a z‖)).symm
  let W := fun p : B × G => fun y : U => V p.1 (p.2 +ᵥ y)
  have hw (p : B × G) : Integrable (W p) (μ.restrict u) :=
    (((mp p.2).integrable_comp (hj p.1).aestronglyMeasurable).mpr (hj p.1)).integrableOn
  have he : T = fun y => ∑' p : B × G, W p y := by
    simp only [T,W,V,Function.comp_apply,tt_second_equiv_apply]
  rw [he]
  constructor
  · refine absolute_series W hw ?_
    refine (summable_prod_of_nonneg (fun p => integral_nonneg fun _ => norm_nonneg _)).mpr ⟨?_,?_⟩
    · intro a
      have ht : Summable (fun g : G => (∫⁻ y in u, ‖V a (g +ᵥ y)‖ₑ ∂μ).toReal) :=
        ENNReal.summable_toReal (by
          rw [← hu.lintegral_eq_tsum'' (fun y => ‖V a y‖ₑ)]
          exact (hj a).hasFiniteIntegral.ne)
      exact ht.congr (fun g => (integral_norm_eq_lintegral_enorm
        (hw (a,g)).aestronglyMeasurable).symm)
    · exact hm.congr fun a => hu.integral_eq_tsum'' _ (hj a).norm
  have ha : Summable (fun a => ∫ z, H a z ∂μ) :=
    Summable.of_norm_bounded _ hs (fun a => norm_integral_le_integral_norm _)
  exact (unfold_orbits hu V hj hm).trans ((tsum_congr fun a => hp.integral_comp' (H a)).trans
    (Summable.tsum_sum (ha.comp_injective Sum.inl_injective) (ha.comp_injective Sum.inr_injective)))

include hu even in
theorem tt_triangle_fiber (x : U) (w : Bool)
    (hi : ∀ a, Integrable (fun z => Ψ (ttTriMatrix x w a z)) μ)
    (hs : Summable fun a => ∫ z, ‖Ψ (ttTriMatrix x w a z)‖ ∂μ) :
    Integrable (fun y => ttPeriodSingular Ψ w (x,y)) (μ.restrict u) ∧
    (∫ y in u, ttPeriodSingular Ψ w (x,y) ∂μ) =
      (∑' b : F, ∫ z, Ψ (ttTriMatrix x w (.inl b) z) ∂μ) +
      ∑' b : Fˣ, ∫ z, Ψ (ttTriMatrix x w (.inr b) z) ∂μ := by
  simp_rw [tt_triangle_period n even d E f x _ w]
  exact tt_second_unfold μ u hu x w (fun a z => Ψ (ttTriMatrix x w a z)) hi hs


open scoped nonZeroDivisors
local notation "L" => FractionalIdeal (𝓞 F)⁰ F

/-- On each half away from zero use a fractional lattice and two
powers at every real place. The constants can depend on x. -/
def ttTriangleEstimate (m : B → ℝ) : Prop :=
  ∃ (I : Ideal (𝓞 F)) (C : ℝ), I ≠ 0 ∧ 0 ≤ C ∧ ∀ b : Fˣ,
    ∀ i ∈ [Sum.inl (b:F), Sum.inr b],
      (m i ≠ 0 → (b:F) ∈ (1:L)/(I:L)) ∧ ‖m i‖ * ttRadialHeight 1 b ^ 2 ≤ C

omit [Countable F] in
theorem tt_triangle_lattice {m : B → ℝ} (h : ttTriangleEstimate m) : Summable m := by
  obtain ⟨I,C,hi,hc,h⟩ := h
  have ha (g : Fˣ → B) (hg : ∀ b : Fˣ, g b ∈ [Sum.inl (b:F), Sum.inr b]) :
      Summable fun b => m (g b) := by
    let k : Fˣ → ℂ := fun b => m (g b)
    have hs := (tt_radial_lattice_sum I hi hc (R:=1) le_rfl (N:=2) le_rfl k
      (fun b hb => (h b _ (hg b)).1 (fun e => hb (by simp [k,e])))
      (fun b => by simpa only [k,Complex.norm_real] using (h b _ (hg b)).2)).1
    exact (show Summable fun b => ‖m (g b)‖ by simpa only [k,Complex.norm_real] using hs).of_norm
  refine Summable.sum m ?_ (ha Sum.inr (fun b => by simp))
  let p := fun x : F => m (.inl x)
  have hv : Summable (fun x : {x : F // x ≠ 0} => p x.val) :=
    unitsEquivNeZero.summable_iff.mp (ha (fun b => .inl (b:F)) (fun b => by simp))
  have h0 : Summable (fun x : F => if x = 0 then p 0 else 0) :=
    summable_of_ne_finset_zero (s:={0}) fun x hx => if_neg (by simpa using hx)
  change Summable p
  refine (h0.add (summable_subtype_iff_indicator (s:={x : F | x ≠ 0}) (f:=p) |>.mp hv)).congr
    (fun x => ?_)
  by_cases hx : x = 0 <;> simp [Set.indicator,hx]

def ttFirstBand (T : ℝ) : Set U :=
  (fun x : U => (x : mellinClass F)) ⁻¹' ttTorusWindow (F:=F) T

def ttTriangularSum (x : U) (w : Bool) : ℂ :=
  (∑' b : F, ∫ z, Ψ (ttTriMatrix x w (.inl b) z) ∂μ) +
    ∑' b : Fˣ, ∫ z, Ψ (ttTriMatrix x w (.inr b) z) ∂μ

include hu even in
theorem tt_triangle_window (T : ℝ) :
    let μ₁ := (μ.restrict u).restrict (ttFirstBand (F:=F) T)
    let ω := ((μ.prod μ).restrict (u ×ˢ u)).restrict (ttWindowLift (F:=F) T)
    let g := fun p => ttPeriodSingular Ψ false p + ttPeriodSingular Ψ true p
    let b := fun x => ttTriangularSum n d E f μ x false + ttTriangularSum n d E f μ x true
    Integrable g ω →
    (∀ᵐ x ∂μ₁, ∀ w : Bool, (∀ a, Integrable (fun z => Ψ (ttTriMatrix x w a z)) μ) ∧
      ttTriangleEstimate (fun a => ∫ z, ‖Ψ (ttTriMatrix x w a z)‖ ∂μ)) →
    Integrable b μ₁ ∧ (∫ p, g p ∂ω) = ∫ x, b x ∂μ₁ := by
  intro μ₁ ω g b hg hx
  letI := mixed_idele_sigma_finite μ
  have he : ω = μ₁.prod (μ.restrict u) := by
    unfold ω μ₁
    rw [← Measure.prod_restrict,Measure.restrict_prod_eq_prod_univ (μ:=μ.restrict u) (ν:=μ.restrict u) (ttFirstBand (F:=F) T)]
    have hw : ttWindowLift (F:=F) T = (ttFirstBand (F:=F) T ×ˢ (Set.univ : Set U)) := by
      ext p
      exact (and_iff_left (Set.mem_univ _)).symm
    rw [hw]
  rw [he] at hg ⊢
  have eq : (fun x => ∫ y in u, g (x,y) ∂μ) =ᵐ[μ₁] b := by
    filter_upwards [hx] with x h
    have hh (w : Bool) := tt_triangle_fiber n even d E f μ u hu x w (h w).1
      (tt_triangle_lattice (h w).2)
    exact (integral_add (hh false).1 (hh true).1).trans
      (congrArg₂ (· + ·) (hh false).2 (hh true).2)
  exact ⟨hg.integral_prod_left.congr eq,(integral_prod g hg).trans (integral_congr_ae eq)⟩


open IsDedekindDomain Oscillation
local notation "Af" => FiniteAdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F

/-- A common compact finite support and quadratic archimedean decay.
The idèle parameter is inverted only on the upper branch. -/
def ttTriangleLocal (x : U) (m : B → ℝ) : Prop :=
  ∃ (K : Set Af) (C : ℝ), IsCompact K ∧ 0 ≤ C ∧ ∀ b : Fˣ,
    ∀ p ∈ [(Sum.inl (b:F),x⁻¹),(Sum.inr b,x)],
      (m p.1 ≠ 0 → (ι (b:F) * p.2.val).2 ∈ K) ∧
      ‖m p.1‖ * (∏ j : V, (1 + |realAxisCoord j (ι (b:F) * p.2.val)|)) ^ 2 ≤ C

omit [Countable F] in
theorem tt_triangle_estimate {x : U} {m : B → ℝ} (ht : ttTriangleLocal x m) :
    ttTriangleEstimate m := by
  obtain ⟨K,C,hk,hc,h⟩ := ht
  let X := ({x⁻¹,x} : Set U)
  have hx : IsCompact X := isCompact_singleton.insert _
  obtain ⟨δ,hδ,hsc⟩ := tt_radial_scales hx
  let g := fun p : Af × U => p.1 * (p.2⁻¹).val.2
  have hg : Continuous g := continuous_fst.mul
    (continuous_snd.comp (Units.continuous_val.comp continuous_snd.inv))
  obtain ⟨I,hi,hI⟩ := tt_radial_support ((hk.prod hx).image hg)
  let D := max 1 δ⁻¹
  have hd : 1 ≤ D := le_max_left _ _
  have hd' : 0 < D := zero_lt_one.trans_le hd
  refine ⟨I,C * (∏ _j : V, D)^2,hi,by positivity,?_⟩
  intro b a ha
  obtain ⟨y,hy,hp⟩ : ∃ y ∈ X, (a,y) ∈ [(Sum.inl (b:F),x⁻¹),(Sum.inr b,x)] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · exact ⟨x⁻¹,by simp [X],by simp⟩
    exact ⟨x,by simp [X],by simp⟩
  obtain ⟨hs,hm⟩ := h b _ hp
  constructor
  · intro hn
    refine hI _ ⟨(_,y),⟨hs hn,hy⟩,?_⟩
    change algebraMap F Af (b:F) * y.val.2 * (y⁻¹).val.2 = _
    rw [mul_assoc,show y.val.2 * (y⁻¹).val.2 = (1:Af) from congrArg Prod.snd y.val_inv,mul_one]
  have hb : ttRadialHeight 1 b ≤
      (∏ j : V, (1 + |realAxisCoord j (ι (b:F) * y.val)|)) * ∏ _j : V, D := by
    rw [ttRadialHeight,← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => by positivity) (fun j _ => ?_)
    have e : realAxisCoord j (ι (b:F)) = arch IsTotallyReal.isReal (b:F) j :=
      InfinitePlace.Completion.extensionEmbedding_of_isReal_coe (IsTotallyReal.isReal j) (b:F)
    rw [map_mul,e,abs_mul,one_mul,add_mul,one_mul,mul_assoc]
    refine add_le_add hd (le_mul_of_one_le_right (abs_nonneg _) ?_)
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ (hδ.trans_le (hsc y hy j))).mp
      ((inv_anti₀ hδ (hsc y hy j)).trans (le_max_right _ _))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold ttRadialHeight; positivity)
    hb 2) (norm_nonneg _)).trans ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)


/- The joint integrability established by tt_space_remainder suffices
on the first window. Only pointwise bounds on the unfolded second
integrals are used, with no domination uniform in the first variable
or choice of compact system of representatives. -/
include hu even in
theorem tt_triangle_limit (D Z : ℂ) :
    let μ₁ := fun T => (μ.restrict u).restrict (ttFirstBand (F:=F) T)
    let ω := fun T => ((μ.prod μ).restrict (u ×ˢ u)).restrict (ttWindowLift (F:=F) T)
    let g := fun p => ttPeriodSingular Ψ false p + ttPeriodSingular Ψ true p
    let b := fun x => ttTriangularSum n d E f μ x false + ttTriangularSum n d E f μ x true
    (∀ T, Integrable g (ω T)) →
    Tendsto (fun T => (∫ p, g p ∂ω T) / D) atTop (nhds Z) →
    (∀ T : ℝ, 1 ≤ T → ∀ᵐ x ∂μ₁ T, ∀ w : Bool,
      (∀ a, Integrable (fun z => Ψ (ttTriMatrix x w a z)) μ) ∧
      ttTriangleLocal x (fun a => ∫ z, ‖Ψ (ttTriMatrix x w a z)‖ ∂μ)) →
    (∀ T : ℝ, 1 ≤ T → Integrable b (μ₁ T)) ∧
    Tendsto (fun T => (∫ x, b x ∂μ₁ T) / D) atTop (nhds Z) := by
  intro μ₁ ω g b hg hl hs
  have hw (T : ℝ) (hT : 1 ≤ T) :
      Integrable b (μ₁ T) ∧ (∫ p, g p ∂ω T) = ∫ x, b x ∂μ₁ T := by
    refine tt_triangle_window n even d E f μ u hu T (hg T) ?_
    filter_upwards [hs T hT] with x hx
    exact fun w => ⟨(hx w).1,tt_triangle_estimate (hx w).2⟩
  refine ⟨fun T hT => (hw T hT).1,hl.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
  exact congrArg (· / D) (hw T ht).2


/- Absolute version on each individual fibre. The absolute value is
inside both rational sums, before the integral over the domain. -/
include hu even in
theorem tt_triangle_absolute (x : U) (w : Bool)
    (hi : ∀ a, Integrable (fun z => Ψ (ttTriMatrix x w a z)) μ)
    (hs : ttTriangleLocal x (fun a => ∫ z, ‖Ψ (ttTriMatrix x w a z)‖ ∂μ)) :
    let m := fun y => ∑' j : J, ‖Ψ (ttShift (x,y) (ttTriangular w j))‖
    Integrable m (μ.restrict u) ∧
    (∫ y in u, m y ∂μ) =
      (∑' b : F, ∫ z, ‖Ψ (ttTriMatrix x w (.inl b) z)‖ ∂μ) +
      ∑' b : Fˣ, ∫ z, ‖Ψ (ttTriMatrix x w (.inr b) z)‖ ∂μ := by
  intro m
  let H := fun (a : B) (z : U) => (‖Ψ (ttTriMatrix x w a z)‖ : ℂ)
  have hj : ∀ a, Integrable (H a) μ := fun a => (hi a).norm.ofReal
  have ht : Summable (fun a => ∫ z, ‖H a z‖ ∂μ) := by
    simp only [H,Complex.norm_real,Real.norm_eq_abs,abs_norm]
    exact tt_triangle_lattice (tt_triangle_estimate hs)
  have h := tt_second_unfold μ u hu x w H hj ht
  have he : (fun y => ∑' p : B × G, H p.1 (ttSecondArg x w (p.2 +ᵥ y))) =
      fun y => (m y : ℂ) := by
    funext y
    unfold m
    rw [Complex.ofReal_tsum,← (ttSecondIndex w).tsum_eq]
    apply tsum_congr
    rintro ⟨a,g⟩
    dsimp only [H]
    rw [tt_second_matrix]
    cases w
    · simp
    rw [if_pos rfl,tt_idele_scalar n even d E f y]
  dsimp only at h
  rw [he] at h
  refine ⟨?_,Complex.ofReal_injective ?_⟩
  · simpa only [Complex.ofReal_re] using h.1.re
  rw [← integral_complex_ofReal,h.2,Complex.ofReal_add,Complex.ofReal_tsum,Complex.ofReal_tsum]
  simp only [H,integral_complex_ofReal]

end QuadraticTwists.Hilbert.Hecke
