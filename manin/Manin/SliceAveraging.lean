import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Basic

/-! Proposition 6.1, step 2. Replacing a function by its average on
a whole slice preserves the integral, including for an empty or null slice. -/

namespace Manin
open MeasureTheory Set

variable {G : Type*} [MeasurableSpace G] {ν : Measure G}

/-- Replacement on one slice. No division by a positive mass is needed
in the null case because both restricted integrals vanish. -/
theorem integral_slice_replace {S : Set G} {f g : G → ℂ}
    (hS : MeasurableSet S) (hfin : ν S ≠ ⊤)
    (hf : Integrable f ν) (hg : Integrable g ν)
    (hout : ∀ y, y ∉ S → f y = g y)
    (hin : ∀ y ∈ S, g y = (ν.real S)⁻¹ • ∫ t in S, f t ∂ν) :
    (∫ y, f y ∂ν) = ∫ y, g y ∂ν := by
  rw [← integral_add_compl hS hf, ← integral_add_compl hS hg]
  refine congrArg₂ (· + ·) ?_ (setIntegral_congr_fun hS.compl fun y hy => hout y hy)
  by_cases h : ν S = 0
  · simp only [Measure.restrict_zero_set h, integral_zero_measure]
  have hne := (measureReal_ne_zero_iff hfin).mpr h
  have he : EqOn g (fun _ => (ν.real S)⁻¹ • ∫ t in S, f t ∂ν) S := fun y hy => hin y hy
  rw [setIntegral_congr_fun hS he, setIntegral_const, smul_smul, mul_inv_cancel₀ hne, one_smul]

variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z} [SFinite m] [SFinite ν]
    {Ω : Z → Set G} {f g w : Z → G → ℂ}

/-- Integrate the slice identity over the outside parameters. Only the
individual slices must be measurable, given the two integrable functions. -/
theorem integral_prod_slice_replace
    (hΩ : ∀ z, MeasurableSet (Ω z)) (hfin : ∀ z, ν (Ω z) ≠ ⊤)
    (hf : Integrable (fun x : Z × G => f x.1 x.2) (m.prod ν))
    (hg : Integrable (fun x : Z × G => g x.1 x.2) (m.prod ν))
    (hout : ∀ z y, y ∉ Ω z → f z y = g z y)
    (hin : ∀ z, ∀ y ∈ Ω z, g z y = (ν.real (Ω z))⁻¹ • ∫ t in Ω z, f z t ∂ν) :
    (∫ x : Z × G, f x.1 x.2 ∂m.prod ν) = ∫ x : Z × G, g x.1 x.2 ∂m.prod ν := by
  rw [integral_prod _ hf, integral_prod _ hg]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae, hg.prod_right_ae] with z hfz hgz
  exact integral_slice_replace (hΩ z) (hfin z) hfz hgz (hout z) (hin z)

/-- A weight constant on each slice can be placed outside its average.
Only the weighted functions require global integrability. -/
theorem integral_prod_weighted_slice_replace
    (hΩ : ∀ z, MeasurableSet (Ω z)) (hfin : ∀ z, ν (Ω z) ≠ ⊤)
    (hf : Integrable (fun x : Z × G => w x.1 x.2 * f x.1 x.2) (m.prod ν))
    (hg : Integrable (fun x : Z × G => w x.1 x.2 * g x.1 x.2) (m.prod ν))
    (hout : ∀ z y, y ∉ Ω z → f z y = g z y)
    (hin : ∀ z, ∀ y ∈ Ω z, g z y = (ν.real (Ω z))⁻¹ • ∫ t in Ω z, f z t ∂ν)
    (hw : ∀ z, ∀ y ∈ Ω z, ∀ t ∈ Ω z, w z y = w z t) :
    (∫ x : Z × G, w x.1 x.2 * f x.1 x.2 ∂m.prod ν) =
      ∫ x : Z × G, w x.1 x.2 * g x.1 x.2 ∂m.prod ν := by
  refine integral_prod_slice_replace (f := fun z y => w z y * f z y)
    (g := fun z y => w z y * g z y) hΩ hfin hf hg
    (fun z y hy => congrArg (w z y * ·) (hout z y hy)) ?_
  intro z y hy
  have he : EqOn (fun t => w z t * f z t) (fun t => w z y * f z t) (Ω z) :=
    fun t ht => congrArg (· * f z t) (hw z y hy t ht).symm
  dsimp only
  rw [hin z y hy, setIntegral_congr_fun (hΩ z) he, integral_const_mul, mul_smul_comm]

end Manin
