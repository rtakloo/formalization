import HilbertUpperAssembly
import HilbertOrbitSummable

/-! §25. Absolute summability before grouping the upper Bruhat
terms. At fixed y each ratio gives a separate translation on the
unfolded x-axis. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation
open scoped Classical
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F
local notation "P" => FinitePlace F
local notation "ι" => algebraMap F U
attribute [local instance] adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}

theorem upper_absolute (μ : Measure U) [μ.IsAddHaarMeasure] (v : V) (n : V → ℕ)
    (hn : ∀ j, 3 ≤ n j) (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F) :
    let f := upperOrbital (eulerTest n r E t) 1
    (∀ b, Integrable (f b) μ) ∧ Summable fun b => ∫ z, ‖f b z‖ ∂μ := by
  intro f
  obtain ⟨hH,hi,Cu,hCu,hub⟩ := upper_assembly μ n hn r E t 1 (fun _ => 1)
    measurable_const (fun _ => norm_one)
  refine ⟨fun b => by simpa only [one_mul] using hi b,?_⟩
  refine upper_mass v _ hH (fun j => (n j:ℝ)+1)
    (fun j => by have h : (3:ℝ) ≤ n j := by exact_mod_cast hn j
                 dsimp; linarith only [h])
    (fun i => ∫ z, ‖f i z‖ ∂μ) (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (mul_nonneg hCu (pow_nonneg Real.pi_pos.le (Fintype.card V)))
    (fun i h => (hub i h).1) (fun i h => (hub i h).2.1) ?_
  intro i h
  obtain ⟨ht,_,g,hg,he,hb'⟩ := hub i h
  have hm := (upper_factors (fun j => (coords i j)⁻¹) (fun j => inv_pos.mpr (ht j))
    n hn g hg he).2
  rw [mul_assoc]
  exact hb'.trans (mul_le_mul_of_nonneg_left hm hCu)

theorem upper_summable (μ : Measure U) [μ.IsAddHaarMeasure] {s : Set U}
    (hs : IsAddFundamentalDomain F s μ) [IsFiniteMeasure (μ.restrict s)]
    (v : V) (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F) :
    let f := upperOrbital (eulerTest n r E t) 1
    let ν := μ.restrict s
    ∀ᵐ z ∂ν.prod ν, Summable fun p : Fˣ × F =>
      f p.1 (ι p.2 + z.1 - ι (p.1:F) * z.2) := by
  intro f ν
  letI : Countable Fˣ := Function.Injective.countable (f:=fun x : Fˣ => (x:F)) Units.ext
  let a := fun (p : Fˣ × F) (z : U × U) => f p.1 (ι p.2 + z.1 - ι (p.1:F) * z.2)
  have ha (p) : Measurable (a p) := by
    have hl : Measurable (fun z : U × U => ι p.2 + z.1) :=
      (continuous_const.add continuous_id).measurable.comp measurable_fst
    have hr : Measurable (fun z : U × U => ι (p.1:F) * z.2) :=
      (continuous_const.mul continuous_id).measurable.comp measurable_snd
    exact upper_meas n r E t 1 p.1 (place_sub (place_comp hl) (place_comp hr))
  have hm := measurable_summable a ha
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  apply (Measure.ae_ae_comm (p:=fun x y => Summable fun p => a p (x,y)) hm).mpr
  refine Filter.Eventually.of_forall fun y => ?_
  obtain ⟨hi,hf⟩ := upper_absolute μ v n hn r E t
  let g := fun (b : Fˣ) (x : U) => f b (x - ι (b:F) * y)
  have hg (b) : Integrable (g b) μ :=
    ((measurePreserving_sub_right μ (ι (b:F) * y)).integrable_comp
      (hi b).aestronglyMeasurable).mpr (hi b)
  exact unfold_summable_ae hs g hg (hf.congr fun b =>
    (integral_sub_right_eq_self (μ:=μ) (fun x => ‖f b x‖) (ι (b:F)*y)).symm)

end QuadraticTwists.Hilbert.Hecke
