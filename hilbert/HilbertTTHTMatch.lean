import HilbertTTFiniteTriangle
import HilbertTTRealTriangle
import HilbertTTOrbitMellin
import HilbertTTRadialPeriod

/-! §26, v1 lines 5882–5898, 5923–5946 and 5952–5978.
Match the finite Fourier transform of both triangular coefficients to the
full idèle Mellin test. The right Weyl phase is in the direct coefficient,
the real Fourier constants enter only on the dual side. The two direct
terms at zero agree for each right translate. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation Filter
open scoped Classical ENNReal
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel mixedUnitCountable
  mixedIdeleMeas mixedIdeleBorel mixedTorusAction mixedTorusVAdd finiteGroupTop
  adelicMeas adelicBorel ttAfMeas ttAfBorel fieldMeas addA axisAction axisConst axisMeas axisInv
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "I" => Ideal (𝓞 F)
local notation "A" => AdeleRing (𝓞 F) F
local notation "U" => (AdeleRing (𝓞 F) F)ˣ
local notation "Af" => FiniteAdeleRing (𝓞 F) F
local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))
local notation "ι" => algebraMap F A
local notation "Ψ" => (mixedDomainChar (F:=F) mixedTraceChar)
variable (E : Finset (FinitePlace F))
  (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure]
  (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
  (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
  (η : Measure (FiniteAdeleRing (𝓞 F) F)) [hη : η.IsAddHaarMeasure]
  (hm : η (integralAdeles F) = ∏ w ∈ E, differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w)

def ttDirectTensor (a : I) (l : V → ℕ) (i j : Bool) (z : Af) :=
  ttFiniteTensor (ttTriangleAt E L ν a i j) z * ∏ v, ttRadialFactor (l v) i

variable {a : Ideal (𝓞 F)}

include mass cover hm hη in
omit [IsTotallyReal F] in
theorem tt_ht_dual (ha : a ≠ 0) (l : V → ℕ) (i j : Bool) :
    ttRadialDual η ttPeriodPhase (ttDirectTensor E L ν a l i j) l =
      ttOrbitTensor E L ν a l i j := by
  funext x
  unfold ttRadialDual ttDirectTensor ttOrbitTensor
  simp_rw [← mul_assoc]
  rw [integral_mul_const]
  have he := tt_triangle_fourier E L ν mass cover η hm ha i j x
  apply congrArg (· * ∏ v, ttRadialGamma (l v))
  apply congrArg (· * ∏ v, ttRadialFactor (l v) i)
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with z
  exact mul_comm _ _

include mass cover hm hη in
omit [IsTotallyReal F] in
theorem tt_ht_support (ha : a ≠ 0) (l : V → ℕ) (i j : Bool) :
    let f := ttDirectTensor E L ν a l i j
    let g := ttOrbitTensor E L ν a l i j
    Continuous f ∧ HasCompactSupport f ∧ Continuous g ∧ HasCompactSupport g := by
  obtain ⟨hf,hs,hg,ht⟩ := tt_triangle_lc E L ν mass cover η hm ha i j
  exact ⟨hf.continuous.mul continuous_const,hs.mul_right,
    (hg.continuous.mul continuous_const).mul continuous_const,ht.mul_right.mul_right⟩

include mass in
theorem tt_ht_zero (a : I) (l : V → ℕ) (i j : Bool) :
    ttRadialTest false l (fun _ => if j then -1 else 1) (ttDirectTensor E L ν a l i j) 0 =
      ttDirectTensor E L ν a l i false 0 := by
  simp only [ttRadialTest,ttRadialAxis,map_zero,mul_zero,Complex.ofReal_zero,add_zero,
    one_pow,inv_one,prod_const_one,mul_one,Bool.false_eq_true,if_false]
  cases j
  · rfl
  unfold ttDirectTensor
  rw [show (0:A).2 = 0 by rfl,tt_triangle_zero E L ν mass]

variable [SigmaFinite η] [IsLocallyFiniteMeasure η]

include mass cover hm hη in
theorem tt_ht_fourier (ha : a ≠ 0) (l : V → ℕ) (hl : ∀ v, 2 ≤ l v)
    (i j : Bool) (y : U) :
    let H := fun x => ttRadialPhase ttPeriodPhase (x*y.val) *
      ttRadialTest false l (fun _ => if j then -1 else 1)
        (ttDirectTensor E L ν a l i j) x
    Integrable H (ttRadialAdditive η) ∧
      (∫ x, H x ∂ttRadialAdditive η) = ttHTProduct E L ν a (fun v => 2*l v-1) l i j y := by
  intro H
  obtain ⟨hf,hs,_⟩ := tt_ht_support E L ν mass cover η hm ha l i j
  have he := tt_radial_adelic_transform η _ _ tt_period_phase_continuous hf hs l hl
    (fun _ => if j then -1 else 1) (by intro v; cases j <;> simp) y.val
  rw [tt_ht_dual E L ν mass cover η hm ha] at he
  rw [tt_orbit_test E L ν a l hl]
  exact he

variable [Countable F] [(ttRadialAdditive η).IsAddLeftInvariant] {s : Set (AdeleRing (𝓞 F) F)}
    (hs : IsAddFundamentalDomain F s (ttRadialAdditive η))
    (vol : ((ttRadialAdditive η).restrict s).real Set.univ = 1)
    (unique : ∀ φ Q : (AdeleRing (𝓞 F) F) → ℂ, Continuous φ → Continuous Q →
      (∀ a : F, ∀ x, φ ((algebraMap F (AdeleRing (𝓞 F) F)) a+x) = φ x) → (∀ a : F, ∀ x, Q ((algebraMap F (AdeleRing (𝓞 F) F)) a+x) = Q x) →
      (∀ a : F, (∫ x in s, (mixedDomainChar (F:=F) mixedTraceChar) ((algebraMap F (AdeleRing (𝓞 F) F)) a*x) * φ x ∂ttRadialAdditive η) =
        ∫ x in s, (mixedDomainChar (F:=F) mixedTraceChar) ((algebraMap F (AdeleRing (𝓞 F) F)) a*x) * Q x ∂ttRadialAdditive η) → φ = Q)
    (scale : ∀ z : (AdeleRing (𝓞 F) F)ˣ, (ttRadialAdditive η).map (fun x => x * (z⁻¹).val) =
      ENNReal.ofReal (mellinNorm z) • ttRadialAdditive η)

include mass cover hm hη hs vol unique scale in
theorem tt_ht_poisson (ha : a ≠ 0) (l : V → ℕ) (hl : ∀ v, 2 ≤ l v) (i j : Bool) (z : U) :
    let ε : V → ℝ := fun _ => if j then -1 else 1
    (mellinNorm z : ℂ) * (∑' x : F, ttRadialTest true l ε
      (ttOrbitTensor E L ν a l i j) (ι x * z.val)) =
        ∑' x : F, ttRadialTest false l ε (ttDirectTensor E L ν a l i j) (ι x * (z⁻¹).val) := by
  intro ε
  obtain ⟨hf,hfs,hg,hgs⟩ := tt_ht_support E L ν mass cover η hm ha l i j
  rw [← tt_ht_dual E L ν mass cover η hm ha] at hg hgs ⊢
  exact tt_period_poisson η hs vol unique l hl ε (by intro v; cases j <;> simp [ε])
    _ hf hfs hg hgs z (scale z)

include mass cover hm hη hs vol unique scale in
theorem tt_ht_tails (ha : a ≠ 0) (l : V → ℕ) (hl : ∀ v, 2 ≤ l v) (i j : Bool)
    (compact : IsCompact {y : mellinClass F | mellinClassNorm (F:=F) y = 1})
    (ξ : Measure U) [ξ.IsHaarMeasure] {u : Set U}
    (hu : IsAddFundamentalDomain (Additive Fˣ) u ξ) (n : ℕ) :
    ttRadialTails (fun r => ∫ y, ttRadialFibre l (fun _ => if j then -1 else 1)
      (ttOrbitTensor E L ν a l i j) (r,y) ∂ttClassFibre ξ u)
      ((ttClassFibre ξ u).real Set.univ • ttDirectTensor E L ν a l i false 0)
      ((n:ℝ)+1) (2/(Fintype.card V:ℝ)) := by
  letI := tt_fibre_finite ξ hu compact
  obtain ⟨hf,hfs,hg,hgs⟩ := tt_ht_support E L ν mass cover η hm ha l i j
  rw [← tt_ht_zero E L ν mass a l i j]
  exact tt_radial_lift_tails compact _ (tt_fibre_ae ξ u) l hl _
    (by intro v; cases j <;> simp) _ _ hf hg hfs hgs
    (fun z _ => tt_ht_poisson E L ν mass cover η hm hs vol unique scale ha l hl i j z) n

/- Remove only the Fourier zero from the dual series. The original
zero is retained explicitly on the direct side. -/
include mass cover hm hη hs vol unique scale in
theorem tt_ht_orbit (ha : a ≠ 0) (l : V → ℕ) (hl : ∀ v, 2 ≤ l v) (i j : Bool) (z : U) :
    let ε : V → ℝ := fun _ => if j then -1 else 1
    ttDualProfile (ttHTProduct E L ν a (fun v => 2*l v-1) l i j) (z : mellinClass F) =
      ttDirectTensor E L ν a l i false 0 +
        ttRadialSeries (ttRadialTest false l ε (ttDirectTensor E L ν a l i j)) z⁻¹ := by
  intro ε
  have hp := tt_ht_poisson E L ν mass cover η hm hs vol unique scale ha l hl i j z
  obtain ⟨hf,hfs,hg,hgs⟩ := tt_ht_support E L ν mass cover η hm ha l i j
  have he : ∀ v, |ε v| = 1 := by intro v; cases j <;> simp [ε]
  dsimp only at hp
  rw [(tt_radial_full_sum true l hl ε he _ hg hgs z).2,
    (tt_radial_full_sum false l hl ε he _ hf hfs z⁻¹).2,
    tt_radial_transform_zero,zero_add,tt_ht_zero E L ν mass] at hp
  rw [ttDualProfile,tt_dual_orbit,tt_orbit_test E L ν a l hl,mul_comm]
  exact hp

/- The upper direct series includes zero. The lower one omits it.
The inverse argument is needed for the lower dual profile. -/
include mass cover hm hη hs vol unique scale in
theorem tt_ht_pair (ha : a ≠ 0) (l : V → ℕ) (hl : ∀ v, 2 ≤ l v) (i : Bool) (z : U) :
    let J := fun j => ttRadialTest false l (fun _ => if j then -1 else 1)
      (ttDirectTensor E L ν a l i j)
    let D := fun j => ttDualProfile (ttHTProduct E L ν a (fun v => 2*l v-1) l i j)
    (∑' x : F, J false (ι x * (z⁻¹).val)) + ttRadialSeries (J true) z =
      D false (z : mellinClass F) + D true ((z⁻¹ : U) : mellinClass F) -
      ttDirectTensor E L ν a l i false 0 := by
  intro J D
  obtain ⟨hf,hfs,_⟩ := tt_ht_support E L ν mass cover η hm ha l i false
  have hu := (tt_radial_full_sum false l hl (fun _ => if false then -1 else 1)
    (by simp) _ hf hfs z⁻¹).2
  rw [tt_ht_zero E L ν mass] at hu
  have h := tt_ht_orbit E L ν mass cover η hm hs vol unique scale ha l hl i
  unfold J D
  rw [hu,h false z,h true z⁻¹,inv_inv]
  abel

end QuadraticTwists.Hilbert.Hecke
