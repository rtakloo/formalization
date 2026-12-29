import HilbertSinglePlace
import HilbertIndexRange

/-! §25. Vanishing on the full diagonal if any good prime occurs.
Odd exponents have empty support. For positive even exponents a
translation at a single place preserves the entire test. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F
local notation "P" => FinitePlace F
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}

theorem diagonal_good_test (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F)
    (q : Places S K) (hq : goodPlace q ∉ E) :
    finiteTest r E t (goodPlace q) = sphericalMatrix (goodPlace q) (r q) := by
  have he : ∃ p : Places S K, goodPlace p = goodPlace q := ⟨q,rfl⟩
  funext M
  rw [finiteTest,if_neg hq,dif_pos he,good_inj he.choose_spec]

variable [IsTotallyReal F]

theorem diagonal_support (n : V → ℕ) (r : Places S K → ℕ) (E : Finset P)
    (t : LocalTests F) (D : ℂ) (z : U) (h : upperOrbital (eulerTest n r E t) D 1 z ≠ 0)
    (q : Places S K) (hq : goodPlace q ∉ E) : ∃ i, r q = 2*i := by
  have hn : finiteTest r E t (goodPlace q) (matrixFinite (goodPlace q) (adelicUpper 1 z)) ≠ 0 := by
    intro he
    apply h
    rw [upperOrbital,eulerTest,finprod_eq_zero (fun w => finiteTest r E t w (matrixFinite w (adelicUpper 1 z))) (goodPlace q) he (upper_finite_support r E t 1 z),
      zero_mul,zero_div]
  rw [upper_finite_matrix,diagonal_good_test r E t q hq,sphericalMatrix] at hn
  split at hn
  · rename_i hl
    obtain ⟨i,hi,_⟩ := (diagonal_shell _ _ _).mp hl
    exact ⟨i,hi⟩
  exact (hn rfl).elim

set_option maxHeartbeats 1300000 in
theorem diagonal_invariant (n : V → ℕ) (r : Places S K → ℕ) (E : Finset P)
    (t : LocalTests F) (D : ℂ) (q : Places S K) (hq : goodPlace q ∉ E)
    (i : ℕ) (hi : r q = 2*i) (y : fieldAt (goodPlace q))
    (hy : ‖y‖ ≤ (Ideal.absNorm (goodPlace q).maximalIdeal.asIdeal:ℝ)^i) (z : U) :
    upperOrbital (eulerTest n r E t) D 1 (z - singlePlace (goodPlace q) y) =
    upperOrbital (eulerTest n r E t) D 1 z := by
  unfold upperOrbital eulerTest
  refine congrArg (fun x : ℂ => x / D) ?_
  refine congrArg₂ (fun x y : ℂ => x * y) ?_ ?_
  · apply finprod_congr
    intro v
    rw [upper_finite_matrix,upper_finite_matrix]
    change finiteTest r E t v (upperAt _ 1 (z.2 v.maximalIdeal -
      (singlePlace (goodPlace q) y).2 v.maximalIdeal)) = _
    by_cases hv : v = goodPlace q
    · subst v
      rw [single_same,diagonal_good_test r E t q hq,hi,sub_eq_add_neg]
      exact diagonal_shift _ _ _ i (by rwa [norm_neg])
    rw [single_other _ _ v hv,sub_zero]
  apply prod_congr rfl
  intro j _
  rw [upper_real_matrix,upper_real_matrix]
  have he : (z - singlePlace (goodPlace q) y).1 j = z.1 j := sub_zero _
  rw [he]

attribute [local instance] adelicMeas adelicBorel

theorem diagonal_nonunit (n : V → ℕ) (r : Places S K → ℕ) (hr : idealIndex r ≠ ⊤)
    (E : Finset P) (hE : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (t : LocalTests F) (D : ℂ) (μ : Measure U) [μ.IsAddLeftInvariant]
    (ψ : U → ℂ) (τ : ∀ w : P, fieldAt w → ℂ)
    (ha : ∀ x y, ψ (x+y) = ψ x * ψ y) (hψ : ψ 0 = 1)
    (h0 : ∀ w ∉ E, ∀ y ∈ w.maximalIdeal.adicCompletionIntegers F, τ w y = 1)
    (hp : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) * ∏ j, charOne (archCoord j (y.1 j)))
    (hc : ∀ w ∉ E, ∃ y, ‖y‖ ≤ (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) ∧ τ w y ≠ 1) :
    ∫ x, ψ (-x) * upperOrbital (eulerTest n r E t) D 1 x ∂μ = 0 := by
  obtain ⟨q,hq⟩ := Function.ne_iff.mp (mt (index_unit r).mpr hr)
  change r q ≠ 0 at hq
  have hw : goodPlace q ∉ E := fun h => Finset.disjoint_left.mp (good_disjoint E hE K)
    h (mem_image.mpr ⟨q,mem_univ _,rfl⟩)
  let f := upperOrbital (eulerTest n r E t) D 1
  by_cases hf : ∀ z, f z = 0
  · change (∫ x, ψ (-x) * f x ∂μ) = 0
    simp [hf]
  obtain ⟨z,hz⟩ := not_forall.mp hf
  obtain ⟨i,hi⟩ := diagonal_support n r E t D z hz q hw
  obtain ⟨y,hy,ht⟩ := hc _ hw
  have hn : 1 < (Ideal.absNorm (goodPlace q).maximalIdeal.asIdeal:ℝ) := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm (goodPlace q).maximalIdeal
  let u := singlePlace (goodPlace q) y
  have hT : ψ u = τ (goodPlace q) y := single_character E ψ τ hψ h0 hp _ hw y
  have he (x : U) : ψ (-(x-u)) * f (x-u) = τ (goodPlace q) y * (ψ (-x) * f x) := by
    have hv : f (x-u) = f x := diagonal_invariant n r E t D q hw i hi y
      (hy.trans (le_self_pow₀ hn.le (by omega))) x
    rw [hv,neg_sub,sub_eq_add_neg,ha,hT,mul_assoc]
  have H := integral_sub_right_eq_self (μ:=μ) (fun x => ψ (-x) * f x) u
  simp only [he,integral_const_mul] at H
  exact (mul_eq_zero.mp (show (τ (goodPlace q) y-1) * (∫ x, ψ (-x) * f x ∂μ) = 0 by
    rw [sub_mul,H,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr ht)

end QuadraticTwists.Hilbert.Hecke
