import HilbertTTWhittakerExtension
import HilbertTTWhittakerFourier

/-! §24, v1 lines 5405–5444. The nonconstant coefficients on both
translates have a common summable majorant on each compact set of
idèles. The lattice estimate needs only bounded support on the finite
side. The normalization is the one in HilbertTTWhittakerExtension. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Filter Topology Finset Multiplicative
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical ComplexConjugate
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel mixedUnitCountable
  mixedIdeleMeas mixedIdeleBorel mixedTorusAction mixedTorusVAdd finiteGroupTop
  adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "A" => AdeleRing (𝓞 F) F
local notation "U" => (AdeleRing (𝓞 F) F)ˣ
local notation "Af" => FiniteAdeleRing (𝓞 F) F
open scoped nonZeroDivisors
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
variable [IsTotallyReal F]

theorem tt_whittaker_majorant (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    (f : Af → ℂ) (hs : HasCompactSupport f)
    {B : ℝ} (hb : 0 ≤ B) (hf : ∀ z, ‖f z‖ ≤ B)
    (K : Set U) (hk : IsCompact K) :
    ∃ M : Fˣ → ℝ, Summable M ∧ ∀ y ∈ K, ∀ b : Fˣ,
      ‖f (algebraMap F Af (b:F) * y.val.2) *
        ∏ j, lowestWhittaker (h j) (realAxisCoord j (algebraMap F A (b:F) * y.val))‖ ≤ M b := by
  let g := fun p : Af × U => p.1 * (p.2⁻¹).val.2
  have hg : Continuous g := continuous_fst.mul
    (continuous_snd.comp (Units.continuous_val.comp continuous_snd.inv))
  have hc : IsCompact (tsupport f) := hs
  obtain ⟨I,hi,he⟩ := tt_radial_support ((hc.prod hk).image hg)
  obtain ⟨δ,hd,hδ⟩ := tt_radial_scales hk
  let l := fun j => h j+1
  have hl (j) : 2 ≤ l j := by have := hh j; unfold l; omega
  let C := B * ∏ j, ((l j - 1).factorial : ℝ)
  have hC : 0 ≤ C := by unfold C; positivity
  let M (b : Fˣ) := if (b:F) ∈ (1:J)/(I:J) then C / ttRadialExp δ 1 b else 0
  have hp (b : Fˣ) : 0 < ttRadialExp δ 1 b := prod_pos (fun _ _ => Real.exp_pos _)
  have hm (b) : 0 ≤ M b := by
    unfold M
    split
    · exact div_nonneg hC (hp b).le
    exact le_rfl
  obtain ⟨_,_,bound⟩ := tt_radial_large I hi hC hd 0
  have hsum : Summable (fun b => ‖(M b : ℂ)‖) := by
    apply (bound 1 le_rfl (fun b => (M b:ℂ)) ?_ ?_).1
    · intro b hn
      by_contra h
      exact hn (by simp only [M,if_neg h,Complex.ofReal_zero])
    intro b
    rw [Real.one_rpow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hm b)]
    unfold M
    split
    · exact (div_mul_cancel₀ _ (hp b).ne').le
    rwa [zero_mul]
  refine ⟨M,by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hm _)] using hsum,?_⟩
  intro y hy b
  let c := fun x : Fˣ => f (algebraMap F Af (x:F) * y.val.2)
  by_cases h0 : c b = 0
  · rw [show f _ = 0 from h0,zero_mul,norm_zero]
    exact hm b
  have hin : (b:F) ∈ (1:J)/(I:J) := by
    have hz : algebraMap F Af (b:F) * y.val.2 ∈ tsupport f := subset_tsupport f h0
    refine he _ ⟨(_,y),⟨hz,hy⟩,?_⟩
    change algebraMap F Af (b:F) * y.val.2 * (y⁻¹).val.2 = _
    rw [mul_assoc,show y.val.2 * (y⁻¹).val.2 = (1:Af) from congrArg Prod.snd y.val_inv,mul_one]
  let u := fun j => realAxisCoord j y.val
  have hsamp : f (algebraMap F Af (b:F) * y.val.2) *
        (∏ j, lowestWhittaker (h j) (realAxisCoord j (algebraMap F A (b:F) * y.val))) =
      ttRadialSample true l 1 u c b := by
    unfold ttRadialSample
    congr 1
    refine prod_congr rfl fun j _ => ?_
    have e : realAxisCoord j (algebraMap F A (b:F)) = Oscillation.arch IsTotallyReal.isReal (b:F) j :=
      InfinitePlace.Completion.extensionEmbedding_of_isReal_coe (IsTotallyReal.isReal j) (b:F)
    rw [map_mul,e,mul_comm]
    simp [ttRadialAxis,lowestWhittaker,l,u]
  unfold M
  rw [if_pos hin,le_div_iff₀ (hp b),hsamp]
  exact (tt_radial_sample_bound hd zero_le_one hb l hl u (hδ y hy) c (fun _ => hf _) b).2
variable (E : Finset (FinitePlace F)) (W : ∀ w : (FinitePlace F), LocalPGL (fieldAt w) → ℂ) (α : (FinitePlace F) → ℂˣ)
variable (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (σ : ∀ w (hw : w ∈ E), (L w hw).D.Ω)
    (hm : ∀ w (hw : w ∈ E) (x : (fieldAt w)ˣ) g,
      W w (localClass (mellinUnit x) * g) = whittakerAt w (L w hw) (σ w hw)
        ((L w hw).D.ρ (σ w hw) (originalEquiv w (L w hw) g) ((L w hw).h (σ w hw))) x.val)
    (sm : ∀ w (hw : w ∈ E), ∀ᶠ k in 𝓝 (1:(L w hw).D.G),
      (L w hw).D.ρ (σ w hw) k ((L w hw).h (σ w hw)) = (L w hw).h (σ w hw))

local notation "G" => Additive Fˣ
local notation "ψ" => mixedDomainChar (F:=F) mixedTraceChar
variable (ξ : Measure (AdeleRing (𝓞 F) F)) (S : Set (AdeleRing (𝓞 F) F))
    (φ : TraceQuotient F → ℂ) (h : InfinitePlace F → ℕ)
    (R : InfinitePlace F → RealPGL → ℂ)


def ttAxisTranslate (j : Bool) (y : U) : TraceGroup F :=
  if j then mellinRepresentative y * ttWeylGlobal F else mellinRepresentative y

local notation "r" => Units.map (RingHom.toMonoidHom (algebraMap F A))
local notation "Wφ" => whittakerAxis ψ ξ S φ

theorem tt_axis_translate_rational (b : G) (j : Bool) (y : U) :
    mellinRepresentative (r b.toMul) * ttAxisTranslate j y = ttAxisTranslate j (b +ᵥ y) := by
  cases j <;> simp only [ttAxisTranslate,Bool.false_eq_true,if_false,if_true,
    ← mul_assoc,← mellinRepresentative_mul] <;> rfl

theorem tt_axis_majorant (hh : ∀ j, 2 ≤ h j) (j : Bool) (f : Af → ℂ)
    (hs : HasCompactSupport f) {B : ℝ} (hb : 0 ≤ B) (hf : ∀ z, ‖f z‖ ≤ B)
    (profile : ∀ y : U, Wφ (ttAxisTranslate j y) = f y.val.2 *
      ∏ v, lowestWhittaker (h v) (realAxisCoord v y.val))
    (K : Set U) (hk : IsCompact K) :
    ∃ M : G → ℝ, Summable M ∧ ∀ y ∈ K, ∀ b : G,
      ‖Wφ (mellinRepresentative (r b.toMul) * ttAxisTranslate j y)‖ ≤ M b := by
  obtain ⟨M,hM,hb'⟩ := tt_whittaker_majorant h hh f hs hb hf K hk
  refine ⟨M ∘ Additive.toMul,(Additive.toMul : G ≃ Fˣ).summable_iff.mpr hM,?_⟩
  intro y hy b
  rw [tt_axis_translate_rational,profile]
  exact hb' y hy b.toMul

variable [Countable F] (hh : ∀ j, 2 ≤ h j)
    (ha : ∀ w ∉ E, ‖(α w:ℂ)‖ = 1)
    (tables : ∀ w ∉ E, MixedSphericalTable w (W w) (α w))
    (profile : ∀ v y hy, R v (mellinDiag y hy) = lowestWhittaker (h v) y)
    (rot : ∀ v g θ, R v (g * realClass (klRotation θ)) =
      Complex.exp (θ * Complex.I) ^ (2*h v) * R v g)
    (a : ℂ) (factor : ∀ g : TraceGroup F, whittakerAxis (mixedDomainChar (F:=F) mixedTraceChar) ξ S φ g =
      a * ((∏ᶠ w, W w (g.1 w)) * ∏ v, R v (g.2 v)))

include hm sm hh ha tables profile rot factor in
theorem tt_axis_profiles (j : Bool) :
    ∃ (f : Af → ℂ) (B : ℝ), 0 ≤ B ∧ HasCompactSupport f ∧ (∀ z, ‖f z‖ ≤ B) ∧
    (∀ y : U, Wφ (ttAxisTranslate j y) = f y.val.2 *
      ∏ v, lowestWhittaker (h v) (realAxisCoord v y.val)) ∧
    ∀ K : Set U, IsCompact K → ∃ M : G → ℝ, Summable M ∧ ∀ y ∈ K, ∀ b : G,
      ‖Wφ (mellinRepresentative (r b.toMul) * ttAxisTranslate j y)‖ ≤ M b := by
  let p := fun v => Complex.exp ((-(Real.pi/2):ℝ) * Complex.I) ^ (2*h v)
  let c := if j then a * ∏ v, p v else a
  let f := fun z => c * ttFiniteExtension (ttShiftProfile W j) z
  obtain ⟨hs,B,hB,hf⟩ := tt_both_extensions E W α L σ hm sm ha tables j c
  have eval (y : U) : Wφ (ttAxisTranslate j y) = f y.val.2 *
      ∏ v, lowestWhittaker (h v) (realAxisCoord v y.val) := by
    have ef (w : P) : W w ((ttAxisTranslate j y).1 w) =
        ttShiftProfile W j w (mellinFiniteUnit w y) := by
      cases j
      · rfl
      change W w ((mellinRepresentative y).1 w * (ttWeylGlobal F).1 w) = _
      rw [tt_weyl_finite]
      rfl
    have er (v : V) : R v ((ttAxisTranslate j y).2 v) =
        (if j then p v else 1) * lowestWhittaker (h v) (realAxisCoord v y.val) := by
      cases j
      · simp only [ttAxisTranslate,Bool.false_eq_true,if_false,one_mul,mellinRepresentative_real,profile]
      change R v ((mellinRepresentative y).2 v * (ttWeylGlobal F).2 v) = _
      rw [tt_weyl_rotation,rot,mellinRepresentative_real,profile]
      rfl
    unfold f
    rw [factor,tt_extension_eval]
    simp_rw [ef,er]
    rw [prod_mul_distrib]
    unfold c
    cases j <;> simp only [Bool.false_eq_true,if_false,if_true,prod_const_one] <;> ring
  exact ⟨f,B,hB,hs,hf,eval,tt_axis_majorant ξ S φ h hh j f hs hB hf eval⟩

include hm sm hh ha tables profile rot factor in
theorem tt_axis_summable (j : Bool) (y : U) :
    Summable (fun b : G => Wφ (mellinRepresentative (r b.toMul) * ttAxisTranslate j y)) := by
  obtain ⟨_,_,_,_,_,_,hmj⟩ := tt_axis_profiles E W α L σ hm sm ξ S φ h R hh ha tables
    profile rot a factor j
  obtain ⟨M,hM,hb⟩ := hmj {y} isCompact_singleton
  exact Summable.of_norm_bounded M hM (hb y (Set.mem_singleton _))

include hm sm hh ha tables profile rot factor in
theorem tt_selected_axis [ξ.IsAddHaarMeasure] [ξ.Regular] (hs : IsAddFundamentalDomain F S ξ)
    (vol : (ξ.restrict S).real Set.univ = 1) (hφ : Continuous φ)
    (cusp : ∀ (j : Bool) (y : U), (∫ x in S, φ (leftProjection (diagonalPGL F).range
      (axisUnipotent x * ttAxisTranslate j y)) ∂ξ) = 0)
    (Lfin : ℂ → ℂ) (hf : Differentiable ℂ Lfin) (ray : MixedEulerRay E α Lfin) :
    TTSelectedWhittaker E L σ α ξ S φ h Lfin := by
  have exp (j : Bool) (y : U) : φ (leftProjection (diagonalPGL F).range (ttAxisTranslate j y)) =
      ∑' b : G, Wφ (ttAxisTranslate j (b +ᵥ y)) := by
    rw [tt_fourier_at ξ S hs φ vol hφ _ (cusp j y)
        (tt_axis_summable E W α L σ hm sm ξ S φ h R hh ha tables profile rot a factor j y)]
    simp_rw [tt_axis_translate_rational]
  choose f B hB hs hb eq _ using tt_axis_profiles E W α L σ hm sm ξ S φ h R hh ha tables
    profile rot a factor
  refine ⟨hf,ray,ha,exp false,⟨f,max (B false) (B true),le_max_of_le_left (hB false),?_,eq false,?_⟩,
    W,R,tt_model_shell E W L σ hm,profile,tables,a,factor⟩
  · intro j
    refine ⟨hs j,fun z => (hb j z).trans ?_⟩
    cases j
    · exact le_max_left _ _
    exact le_max_right _ _
  intro y
  rw [tt_weyl_transport]
  refine (exp true y).trans ?_
  simp_rw [eq]
  exact (Additive.toMul : G ≃ Fˣ).tsum_eq (fun b => f true (algebraMap F Af (b:F) * y.val.2) *
    ∏ v, lowestWhittaker (h v) (realAxisCoord v (algebraMap F A (b:F) * y.val)))
end QuadraticTwists.Hilbert.Hecke
