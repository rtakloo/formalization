import HilbertAdjointEvenSeries

/-! §29 lines 6771–6784. Work with any finite enlargement U of S,
in particular the union with all primes of norm at most R. The bound
depends only on these places, independently of weights and parameters. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F

def adjointQ (w : P) : ℝ := Ideal.absNorm w.maximalIdeal.asIdeal

theorem adjoint_cutoff_finite (R : ℝ) : {w : P | adjointQ w ≤ R}.Finite := by
  have h : Function.Injective (fun w : P => w.maximalIdeal.asIdeal) :=
    fun _ _ e => FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext e)
  exact ((Ideal.finite_setOf_absNorm_le ⌊R⌋₊).preimage h.injOn).subset
    fun w hw => Nat.le_floor (show adjointQ w ≤ R from hw)

def adjointCutoff (S : Finset P) (R : ℝ) : Finset P :=
  S ∪ (adjoint_cutoff_finite (F := F) R).toFinset

theorem adjoint_cutoff_mem (S : Finset P) (R : ℝ) (w : P) :
    S ⊆ adjointCutoff S R ∧
    (w ∈ adjointCutoff S R \ S ↔ w ∉ S ∧ adjointQ w ≤ R) := by
  refine ⟨subset_union_left,?_⟩
  simp only [adjointCutoff,mem_sdiff,mem_union,Set.Finite.mem_toFinset,Set.mem_setOf_eq]
  tauto

theorem adjoint_weight_bound (q x : ℝ) (hq : 1 < q) (hx : |x| ≤ 2) :
    0 < adjointWeight q x ∧ adjointWeight q x ≤ (1+q⁻¹)/(1-q⁻¹)^2 := by
  have hp := zero_lt_one.trans hq
  have ht := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
  have hx' : x^2 ≤ 2^2 := by nlinarith [sq_abs x,abs_nonneg x]
  have hd : (1-q⁻¹)^2 ≤ (1+q⁻¹)^2-q⁻¹*x^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hx' (inv_nonneg.mpr hp.le)]
  unfold adjointWeight
  exact ⟨div_pos (by positivity) (lt_of_lt_of_le (sq_pos_of_pos ht) hd),
    div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ht) hd⟩

def adjointMass (b : Finset P → ℝ) (D : ℝ) (S : Finset P) :=
  b S / (D * ∏ w ∈ S, adjointZetaOne w)

set_option maxHeartbeats 600000 in
theorem adjoint_weight_cutoff (S U : Finset P) (hs : S ⊆ U)
    (g : ∀ w ∈ U \ S, AdjointGoodData w)
    (x A : P → ℝ) (hx : ∀ w hw, x w = 2 * ((g w hw).α : ℂ).re)
    (hA : ∀ w hw, let r := (↑(adjointQ w) : ℂ)⁻¹
                  let a := ((g w hw).α : ℂ)
                  (A w : ℂ) = ((1-a^2*r)*(1-r)*(1-(a⁻¹)^2*r))⁻¹)
    (b : Finset P → ℝ) (D : ℝ) (hD : D ≠ 0)
    (hn : ∀ T, S ⊆ T → T ⊆ U → ∀ w (hw : w ∈ U \ S), w ∉ T →
      ∃ (C : ℝ) (τ : fieldAt w → ℂ) (d : ℕ) (L : TracePlace w τ d) (σ : L.D.Ω),
      (1 = C * b T * (∫ y, ‖adjointNewvector w (g w hw).T (g w hw).u y‖^2 ∂(g w hw).ν)) ∧
      (1 = C * b (insert w T) * (∫ y, ‖whittakerAt w L σ (L.h σ) y‖^2 ∂L.P.ν))) :
    let p := ∏ w ∈ U \ S, adjointWeight (adjointQ w) (x w)
    adjointMass b D U = adjointMass b D S * p ∧ 0 < p ∧
      p ≤ ∏ w ∈ U \ S, (1+(adjointQ w)⁻¹)/(1-(adjointQ w)⁻¹)^2 := by
  intro p
  have bound (w : P) (hw : w ∈ U \ S) := adjoint_weight_bound (adjointQ w) (x w)
    (by unfold adjointQ; exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
    (by
      rw [hx w hw,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_of_le_one_right (by norm_num)
        ((Complex.abs_re_le_norm _).trans_eq (g w hw).ha))
  refine ⟨?_,prod_pos (fun w hw => (bound w hw).1),
    prod_le_prod (fun w hw => (bound w hw).1.le) (fun w hw => (bound w hw).2)⟩
  have H (V : Finset P) (hv : V ⊆ U \ S) :
      adjointMass b D (S ∪ V) = adjointMass b D S *
        ∏ w ∈ V, adjointWeight (adjointQ w) (x w) := by
    induction V using Finset.induction_on with
    | empty => simp
    | @insert w V hnot ih =>
      obtain ⟨hw,hv'⟩ := insert_subset_iff.mp hv
      have ht : S ∪ V ⊆ U := union_subset hs (hv'.trans sdiff_subset)
      have hw' : w ∉ S ∪ V := fun h => (mem_union.mp h).elim (mem_sdiff.mp hw).2 hnot
      obtain ⟨C,τ,d,L,σ,ho,hn'⟩ := hn _ subset_union_left ht w hw hw'
      have step := (adjoint_enlarge w _ hw' (g w hw) L σ (A w) (hA w hw)
        C _ _ D 0 1 hD ho hn').2.2.2.1
      have e : adjointWeight (adjointQ w) (x w) = A w / adjointZetaTwo w := by
        rw [hx w hw]
        exact (adjoint_even_series w (g w hw) (A w) (hA w hw)).2
      rw [union_insert,prod_insert hnot,e,mul_comm (A w / adjointZetaTwo w),← mul_assoc]
      exact step.trans (congrArg (· * (A w / adjointZetaTwo w)) (ih hv'))
  simpa only [union_sdiff_of_subset hs] using H (U \ S) (Subset.refl _)

end QuadraticTwists.Hilbert.Hecke
