import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! Proposition 11.1. The normalized local integrals have a positive
unordered product. A test changes only finitely many factors and may
have zero local integral. All places use the same formula, with the
local zeta factors set to one at the infinite places. -/

namespace Manin

variable {J Ω : Type*} [Fintype J]

noncomputable def bigEulerFactor {R : Type*} [Field R] (I : Ω → R) (ζ : J → Ω → R)
    (v : Ω) : R := I v / ∏ j, ζ j v

theorem big_euler_factor_eq (I : Ω → ℝ) (ζ : J → Ω → ℝ) (v : Ω) :
    bigEulerFactor I ζ v = I v * ∏ j, (ζ j v)⁻¹ := by
  rw [bigEulerFactor,div_eq_mul_inv,Finset.prod_inv_distrib]

theorem big_euler_archimedean {R : Type*} [Field R] (I : Ω → R) (ζ : J → Ω → R)
    (v : Ω) (h : ∀ j, ζ j v = 1) : bigEulerFactor I ζ v = I v := by
  simp [bigEulerFactor,h]

theorem big_euler_modify {R : Type*} [Field R] [TopologicalSpace R] [ContinuousMul R]
    {I T : Ω → R} {ζ : J → Ω → R} {b : R}
    (hI : ∀ v, I v ≠ 0) (h : HasProd (bigEulerFactor I ζ) b)
    (s : Finset Ω) (ht : ∀ v ∉ s, T v = I v) :
    HasProd (bigEulerFactor T ζ) (b * ∏ v ∈ s, T v / I v) := by
  have he : HasProd (fun v => T v / I v) (∏ v ∈ s, T v / I v) :=
    hasProd_prod_of_ne_finset_one fun v hv => by rw [ht v hv,div_self (hI v)]
  refine (h.mul he).congr_fun fun v => ?_
  exact ((mul_comm (I v / ∏ j, ζ j v) (T v / I v)).trans
    (div_mul_div_cancel₀ (hI v))).symm

variable {I : Ω → ℝ} {ζ : J → Ω → ℝ} (hI : ∀ v, 0 < I v)
    (hζ : ∀ j v, 0 < ζ j v) (hs : Summable fun v => ‖bigEulerFactor I ζ v - 1‖)

include hI hζ hs in
theorem big_euler_product : HasProd (bigEulerFactor I ζ) (∏' v, bigEulerFactor I ζ v) ∧
    0 < ∏' v, bigEulerFactor I ζ v := by
  have hp (v) : 0 < bigEulerFactor I ζ v :=
    div_pos (hI v) (Finset.prod_pos fun j _ => hζ j v)
  have hlog : Summable fun v => Real.log (bigEulerFactor I ζ v) := by
    simpa only [add_sub_cancel] using Real.summable_log_one_add_of_summable hs.of_norm
  refine ⟨(Real.multipliable_of_summable_log hp hlog).hasProd,?_⟩
  rw [← Real.rexp_tsum_eq_tprod hp hlog]
  exact Real.exp_pos _

include hI hζ hs in
theorem big_euler_tested {T : Ω → ℝ} (s : Finset Ω) (ht : ∀ v ∉ s, T v = I v) :
    HasProd (bigEulerFactor T ζ)
      ((∏' v, bigEulerFactor I ζ v) * ∏ v ∈ s, T v / I v) :=
  big_euler_modify (fun v => (hI v).ne') (big_euler_product hI hζ hs).1 s ht

/- Comparison of different fibers need not be a finite modification. -/
include hI hζ hs in
theorem big_euler_ratio {T : Ω → ℝ} (ht : ∀ v, 0 < T v)
    (hs' : Summable fun v => ‖bigEulerFactor T ζ v - 1‖) :
    HasProd (fun v => T v / I v)
      ((∏' v, bigEulerFactor T ζ v) / (∏' v, bigEulerFactor I ζ v)) := by
  obtain ⟨hp,hn⟩ := big_euler_product hI hζ hs
  have hp' := (big_euler_product ht hζ hs').1
  unfold HasProd at hp hp' ⊢
  refine (hp'.div hp hn.ne').congr' (Filter.Eventually.of_forall fun s => ?_)
  change (∏ v ∈ s, bigEulerFactor T ζ v) / (∏ v ∈ s, bigEulerFactor I ζ v) =
    ∏ v ∈ s, T v / I v
  rw [← Finset.prod_div_distrib]
  have hz (v : Ω) : 0 < ∏ j, ζ j v := Finset.prod_pos (fun j _ => hζ j v)
  exact Finset.prod_congr rfl fun v _ => div_div_div_cancel_right₀ (hz v).ne' _ _

end Manin
