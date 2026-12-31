import Manin.RelativeOrder
import Manin.ShellExceptional
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-! Example 9.4. In the two split coordinates the trace is a linear
form. Its numerator is nonzero on the chart with first coordinate
one, evaluated at the origin of the second coordinate. On the punctured
three-dimensional fiber, each residue level has at most q² points. -/

namespace Manin

variable {K : Type*} [Field K]

noncomputable def unitary_example_leading (c d : K) : (K × K × K) →ₗ[K] K where
  toFun z := c * z.1 + d * z.2.1
  map_add' := by
    rintro ⟨x,y,z⟩ ⟨a,b,k⟩
    change c * (x+a) + d * (y+b) = (c*x+d*y) + (c*a+d*b)
    ring
  map_smul' := by
    rintro a ⟨x,y,z⟩
    change c * (a*x) + d * (a*y) = a * (c*x+d*y)
    ring

theorem unitary_example_trace_weights (σ : K ≃+* K) (hs : Function.Involutive σ)
    (c x z : K) :
    c * (z^2 / σ z * x) + σ (c * (z^2 / σ z * x)) =
    unitary_example_leading c (σ c) (z^2 / σ z * x, (σ z)^2 / z * σ x, 0) := by
  change _ = c * (z^2 / σ z * x) + σ c * ((σ z)^2 / z * σ x)
  rw [map_mul,map_mul,map_div₀,map_pow,hs z]

theorem unitary_example_leading_nonzero {c : K} (hc : c ≠ 0) (d : K) :
    unitary_example_leading c d ≠ 0 := by
  intro h
  have he := DFunLike.congr_fun h (1,0,0)
  change c*1 + d*0 = 0 at he
  exact hc (by simpa using he)

theorem unitary_example_rescale (c d : K) (z : K × K × K) {w : K} (hw : w ≠ 0) :
    w * unitary_example_leading c d (w⁻¹ • z) = unitary_example_leading c d z := by
  rw [map_smul,smul_eq_mul,mul_inv_cancel_left₀ hw]

/-- With x = 1 on the chart and second coordinate y vanishing at the
chosen point, the numerator of (c + d*y)/w remains nonzero even after
subtracting a regular correction. Taking a = 0 already gives order one. -/
theorem unitary_example_pole {R L : Type*} [CommRing R] [CommRing L]
    {ι : R →+* K} {ρ : R →+* L} (hi : Function.Injective ι)
    {w c d y : R} (hw : w ≠ 0) (hw₀ : ρ w = 0) (hy : ρ y = 0) (hc : ρ c ≠ 0)
    (a : R) :
    let g := ι (c + d*y) / ι w - ι a
    ι (c + d*y - w*a) = ι w * g ∧ ρ (c + d*y - w*a) = ρ c ∧ g ∉ Set.range ι := by
  let g := ι (c + d*y) / ι w - ι a
  have hw' : ι w ≠ 0 := (map_ne_zero_iff ι hi).mpr hw
  have hrep : ι (c + d*y - w*a) = ι w * g := by
    unfold g
    rw [map_sub,map_mul,mul_sub,mul_div_cancel₀ _ hw']
  have hres : ρ (c + d*y - w*a) = ρ c := by
    simp [hw₀,hy]
  refine ⟨hrep,hres,?_⟩
  have h := relative_order_obstruction (d := 1) (g := g) (A := c + d*y - w*a)
    hi hw₀ zero_lt_one (by rw [pow_one]; exact hrep) (hres.trans_ne hc)
  rw [Nat.sub_self, pow_zero, one_mul] at h
  exact h

variable [Fintype K] [DecidableEq K]

theorem unitary_example_punctured_card (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    Fintype.card {z : K × K × K // z ≠ 0} = Fintype.card K ^ 3 - 1 := by
  rw [Fintype.card_subtype_compl (fun z : K × K × K => z = 0), Fintype.card_subtype_eq,
    Fintype.card_prod,Fintype.card_prod,show Fintype.card K * (Fintype.card K * Fintype.card K) =
      Fintype.card K ^ 3 by ring]

theorem unitary_example_level {c : K} (hc : c ≠ 0) (d b : K) :
    (Finset.univ.filter (fun z : {z : K × K × K // z ≠ 0} =>
      unitary_example_leading c d z.val = b)).card ≤ Fintype.card K ^ 2 := by
  rw [← Fintype.card_subtype (fun z : {z : K × K × K // z ≠ 0} =>
    unitary_example_leading c d z.val = b),sq,← Fintype.card_prod]
  refine Fintype.card_le_of_injective
    (fun z : {z : {z : K × K × K // z ≠ 0} // unitary_example_leading c d z.val = b} =>
      z.val.val.2) ?_
  intro z z' he
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext ?_ he
  have hh := z.property.trans z'.property.symm
  change c * z.val.val.1 + d * z.val.val.2.1 =
    c * z'.val.val.1 + d * z'.val.val.2.1 at hh
  change z.val.val.2 = z'.val.val.2 at he
  rw [he] at hh
  exact mul_left_cancel₀ hc (add_right_cancel hh)

theorem unitary_example_fraction {c : K} (hc : c ≠ 0) (d b : K) :
    ((Finset.univ.filter (fun z : {z : K × K × K // z ≠ 0} =>
      unitary_example_leading c d z.val = b)).card : ℝ) /
      Fintype.card {z : K × K × K // z ≠ 0} ≤ 2 / (Fintype.card K : ℝ) := by
  have hp : 0 < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have h3 : 2 ≤ Fintype.card K ^ 3 := h2.trans (Nat.le_self_pow (by decide) _)
  have hZ : (Fintype.card K : ℝ)^3 / 2 ≤
      (Fintype.card {z : K × K × K // z ≠ 0} : ℝ) := by
    have h3' : (2 : ℝ) ≤ (Fintype.card K : ℝ)^3 := by exact_mod_cast h3
    rw [unitary_example_punctured_card,Nat.cast_sub (show 1 ≤ Fintype.card K ^ 3 by omega),
      Nat.cast_one,Nat.cast_pow]
    linarith
  have h := shell_exceptional_fraction hp (pow_pos hp 3) (show (0 : ℝ) ≤ 1 from zero_le_one)
    (Finset.univ.filter (fun z : {z : K × K × K // z ≠ 0} =>
      unitary_example_leading c d z.val = b)) (by
        rw [one_mul,le_div_iff₀ hp,pow_succ]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast unitary_example_level hc d b) hp.le) hZ
  simpa only [mul_one] using h

end Manin
