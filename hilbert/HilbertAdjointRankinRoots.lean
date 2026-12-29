import HilbertAdjointSimplePole

/-! §29, v1 lines 6736–6739. The good factors have four tensor
parameters. At infinity start with two complex gamma factors per
place. Only the bad factors require a separate local comparison. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Finset
open scoped Topology
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
set_option maxHeartbeats 900000

theorem adjoint_rankin_good_roots {E : Finset P} {a : P → Fin 2 → ℂˣ}
    {β : P × Fin 3 → ℂ} (hm : adjointTripleMatch E (fun w => a w 0) β)
    (w : P) (hw : w ∉ E) (hd : a w 0 * a w 1 = 1) (s : ℂ) :
    (∏ i : Fin 2, ∏ j : Fin 2,
      (1 - ((a w i : ℂ) / (a w j : ℂ)) * adjointPrimePower w s)⁻¹) =
      (1-adjointPrimePower w s)⁻¹ * adjointTriple β w s := by
  have h : (a w 1 : ℂ) = (a w 0 : ℂ)⁻¹ :=
    (inv_eq_of_mul_eq_one_right (show (a w 0 : ℂ) * (a w 1 : ℂ) = 1 by
      rw [← Units.val_mul, hd]; rfl)).symm
  rw [adjoint_triple_good E hm w hw s]
  simp only [Fin.prod_univ_two, div_self (a w 0).ne_zero, div_self (a w 1).ne_zero]
  simp only [h, inv_inv, div_inv_eq_mul, div_eq_mul_inv, one_mul, adjointEulerFactor, goodEuler,
    adjointPrimePower, pow_two, mul_inv]
  ac_rfl

theorem adjoint_rankin_real_roots (n : V → ℕ) (s : ℂ) :
    (∏ v : V, Complex.Gammaℂ s * Complex.Gammaℂ (s + (n v : ℂ))) =
      Complex.Gammaℝ s ^ Fintype.card V * adjointGammaFactor (fun v => n v + 1) s := by
  unfold adjointGammaFactor
  simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]
  simp_rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one s, mul_assoc]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]


theorem adjoint_rankin_roots_completed {E : Finset P} {a : P → Fin 2 → ℂˣ}
    {β : P × Fin 3 → ℂ} (hβ : adjointTripleMatch E (fun w => a w 0) β)
    (hd : ∀ w ∉ E, a w 0 * a w 1 = 1) (n : V → ℕ)
    {R : ℂ → ℂ} (hm : MeromorphicAt R 1) (ho : hm.order = ((-1 : ℤ) : WithTop ℤ))
    (c : ℂ) (T : P → ℂ → ℂ)
    (hT : ∀ᶠ s in 𝓝[{s : ℂ | 1 < s.re}] 1, ∀ w ∉ E, T w s =
      ∏ i : Fin 2, ∏ j : Fin 2,
        (1 - ((a w i : ℂ) / (a w j : ℂ)) * adjointPrimePower w s)⁻¹)
    (hbad : ∀ᶠ s in 𝓝[{s : ℂ | 1 < s.re}] 1, ∀ w ∈ E,
      T w s = (1-adjointPrimePower w s)⁻¹ * adjointTriple β w s)
    (hR : ∀ᶠ s in 𝓝[{s : ℂ | 1 < s.re}] 1,
      R s = Complex.exp (c*s) * ((∏' w, T w s) *
        ∏ v : V, Complex.Gammaℂ s * Complex.Gammaℂ (s + (n v : ℂ)))) :
    ∃ r : ℂ, Tendsto (fun s : ℂ => (s-1)*R s) (𝓝[≠] 1) (𝓝 r) ∧
      r / Complex.exp c ≠ 0 ∧
      Tendsto (fun s => adjointRankinRegular (F:=F) β s *
        (Complex.Gammaℝ s ^ Fintype.card V *
          adjointGammaFactor (fun v => n v + 1) s))
        (𝓝[{s : ℂ | 1 < s.re}] 1) (𝓝 (r / Complex.exp c)) := by
  apply adjoint_simple_completed β n hm ho c
  filter_upwards [hT, hbad, hR] with s hs bad eq
  have localEq : (fun w => T w s) =
      fun w => (1-adjointPrimePower w s)⁻¹ * adjointTriple β w s := by
    funext w
    by_cases hw : w ∈ E
    · exact bad w hw
    · exact (hs w hw).trans (adjoint_rankin_good_roots hβ w hw (hd w hw) s)
  rw [eq, adjoint_rankin_real_roots n s, localEq]

end QuadraticTwists.Hilbert.Hecke
