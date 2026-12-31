import Manin.BigAngular
import Manin.BigConstant
import Manin.BigSimplex
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Proposition 11.1. The same result applies to either the adelic fiber
or the whole group. The angular convergence and the unit slab estimate
are inputs for the indicated measure and positive height. -/
namespace Manin

open MeasureTheory Filter Topology Asymptotics Set

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {H : Y → ℝ}
    {a M : ℝ} {b : ℕ}

theorem big_height_finite (hH : ∀ y, 0 < H y) (hm : Measurable H)
    (ha : 0 < a) (hM : 0 ≤ M) (hs : BigSlabBound μ (fun y => Real.log (H y)) a b M)
    (B : ℝ) : μ {y | H y ≤ B} < ⊤ := by
  refine lt_of_le_of_lt (measure_mono ?_) (big_slab_finite hm.log ha hM hs (Real.log B))
  exact fun y hy => Real.log_le_log (hH y) hy

theorem big_height_limit (hH : ∀ y, 0 < H y) (hm : Measurable H)
    (ha : 0 < a) (hM : 0 ≤ M) (hs : BigSlabBound μ (fun y => Real.log (H y)) a b M)
    {A : ℝ} (hA : 0 ≤ A) (hv : BigAngularTests μ (fun y => Real.log (H y)) a b A) :
    Tendsto (fun B : ℝ => μ.real {y | H y ≤ B} / bigScale a b B)
      atTop (𝓝 (A / a)) := by
  apply (big_angular_limit hm.log ha hM hs hA hv).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  have he : {y | Real.log (H y) ≤ Real.log B} = {y | H y ≤ B} := by
    ext y
    exact Real.log_le_log_iff (hH y) hB
  rw [he]

variable {J Ω : Type*} [Fintype J]

theorem big_volume_asymptotic {ℓ ρ : J → ℝ} {I : Ω → ℝ} {ζ : J → Ω → ℝ}
    (hH : ∀ y, 0 < H y) (hm : Measurable H)
    (ha : 0 < a) (hℓ : ∀ j, 0 < ℓ j) (hρ : ∀ j, 0 < ρ j)
    (hI : ∀ v, 0 < I v) (hζ : ∀ j v, 0 < ζ j v)
    (he : Summable fun v => ‖bigEulerFactor I ζ v - 1‖)
    {m : ℝ} (hvol : m = 1 / ((Nat.factorial (Fintype.card J - 1) : ℝ) * ∏ j, ℓ j))
    (hM : 0 ≤ M) (hs : BigSlabBound μ (fun y => Real.log (H y)) a (Fintype.card J) M)
    (hv : BigAngularTests μ (fun y => Real.log (H y)) a (Fintype.card J)
      (bigLeading ρ I ζ * m)) :
    (∀ B : ℝ, μ {y | H y ≤ B} < ⊤) ∧ 0 < bigConstant a ℓ ρ I ζ ∧
      Tendsto (fun B : ℝ => μ.real {y | H y ≤ B} / bigScale a (Fintype.card J) B)
        atTop (𝓝 (bigConstant a ℓ ρ I ζ)) ∧
      (fun B : ℝ => μ.real {y | H y ≤ B}) ~[atTop]
        (fun B => bigConstant a ℓ ρ I ζ * bigScale a (Fintype.card J) B) := by
  have hc := big_constant_pos ha hℓ hρ hI hζ he
  have hcoeff : bigLeading ρ I ζ * m / a = bigConstant a ℓ ρ I ζ := by
    rw [← big_constant_simplex a ℓ ρ I ζ hvol, one_div, div_eq_mul_inv]
  have hp : 0 ≤ bigLeading ρ I ζ * m := by
    have hp' : 0 < bigLeading ρ I ζ * m / a := by rwa [hcoeff]
    exact le_of_lt (by simpa only [div_mul_cancel₀ _ ha.ne'] using mul_pos hp' ha)
  have ht := big_height_limit hH hm ha hM hs hp hv
  rw [hcoeff] at ht
  refine ⟨big_height_finite hH hm ha hM hs, hc, ht, ?_⟩
  apply (isEquivalent_iff_tendsto_one ?_).mpr
  · have hd := ht.div_const (bigConstant a ℓ ρ I ζ)
    rw [div_self hc.ne'] at hd
    change Tendsto (fun B : ℝ => μ.real {y | H y ≤ B} /
      (bigConstant a ℓ ρ I ζ * bigScale a (Fintype.card J) B)) atTop (𝓝 1)
    simpa only [div_div_eq_mul_div, div_mul_eq_div_div_swap] using hd
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
    exact (mul_pos hc (big_scale_pos a (Fintype.card J) hB)).ne'

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)]
    {C : Set E} {e : (E →L[ℝ] ℝ) ≃L[ℝ] (Fin (n+1) → ℝ)}
    {dt : Measure (E →L[ℝ] ℝ)} [dt.IsAddHaarMeasure]

theorem big_volume_simplex {ℓ ρ : Fin (n+1) → ℝ} {I : Ω → ℝ} {ζ : Fin (n+1) → Ω → ℝ}
    (hH : ∀ y, 0 < H y) (hm : Measurable H)
    (ha : 0 < a) (hℓ : ∀ j, 0 < ℓ j) (hρ : ∀ j, 0 < ρ j)
    (hI : ∀ v, 0 < I v) (hζ : ∀ j v, 0 < ζ j v)
    (he : Summable fun v => ‖bigEulerFactor I ζ v - 1‖)
    (hdt : dt.map e = volume)
    (hC : ∀ t : E →L[ℝ] ℝ, t ∈ dualRegion C ↔ ∀ j, 0 ≤ e t j)
    (hM : 0 ≤ M) (hs : BigSlabBound μ (fun y => Real.log (H y)) a (n+1) M)
    (hv : BigAngularTests μ (fun y => Real.log (H y)) a (n+1)
      (bigLeading ρ I ζ * (quotientSlice dt (e.trans (bigOrthantChart ℓ hℓ)) C).real univ)) :
    (∀ B : ℝ, μ {y | H y ≤ B} < ⊤) ∧ 0 < bigConstant a ℓ ρ I ζ ∧
      Tendsto (fun B : ℝ => μ.real {y | H y ≤ B} / bigScale a (n+1) B)
        atTop (𝓝 (bigConstant a ℓ ρ I ζ)) ∧
      (fun B : ℝ => μ.real {y | H y ≤ B}) ~[atTop]
        (fun B => bigConstant a ℓ ρ I ζ * bigScale a (n+1) B) := by
  have hv' := big_simplex ℓ hℓ e dt hdt hC
  have hv'' : (quotientSlice dt (e.trans (bigOrthantChart ℓ hℓ)) C).real univ =
      1 / ((Nat.factorial (Fintype.card (Fin (n+1)) - 1) : ℝ) * ∏ j, ℓ j) := by
    simpa only [Fintype.card_fin, Nat.add_sub_cancel] using hv'
  simpa only [Fintype.card_fin] using big_volume_asymptotic (μ := μ) hH hm ha hℓ hρ hI hζ he hv'' hM
    (by simpa only [Fintype.card_fin] using hs) (by simpa only [Fintype.card_fin] using hv)

end Manin
