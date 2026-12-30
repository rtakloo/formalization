import Mathlib.Analysis.PSeries
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! §3, Lemma 3.3. A bounded number of places above each rational
prime reduces the error estimates to an ordinary convergent p-series. -/

namespace Manin

open Filter Asymptotics

/-- The extended cardinality bound entails both finite fibers and a
uniform bound on their sizes. -/
theorem summable_comp_bounded_fibers {V : Type*} {p : V → ℕ} {d : ℕ}
    (hd : ∀ n, {v | p v = n}.encard ≤ d) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hs : Summable f) : Summable (fun v => f (p v)) := by
  let s := fun n => {v | p v = n}
  have he : ∀ v, ∃! n, v ∈ s n := fun v => ⟨p v, rfl, fun _ h => Eq.symm h⟩
  haveI : ∀ n, Fintype (s n) := fun n => (Set.finite_of_encard_le_coe (hd n)).fintype
  refine (summable_partition (fun v => hf (p v)) he).mpr ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => hf _) ?_ (hs.mul_left (d : ℝ))
  intro n
  have hc : Fintype.card (s n) ≤ d := by
    have h := hd n
    rw [Set.encard, ENat.card_eq_coe_fintype_card] at h
    exact Nat.cast_le.mp h
  have hp (v : s n) : p v = n := v.property
  rw [tsum_fintype]
  simp only [hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (hf n)

variable {p : ℕ → ℕ} {q : ℕ → ℝ} {d : ℕ} (hp : ∀ v, 2 ≤ p v)
    (hq : ∀ v, (p v : ℝ) ≤ q v) (hd : ∀ n, {v | p v = n}.encard ≤ d)

include hp hq hd

/-- The residue cardinality is at least the underlying rational prime. -/
theorem summable_residue_rpow {ε : ℝ} (hε : 0 < ε) :
    Summable (fun v => q v ^ (-(1 + ε))) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + ε))) :=
    Real.summable_nat_rpow.mpr (neg_lt_neg (lt_add_of_pos_right _ hε))
  have hp' (v : ℕ) : 0 < (p v : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (hp v))
  have hsp : Summable (fun v => (p v : ℝ) ^ (-(1 + ε))) :=
    summable_comp_bounded_fibers hd (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) (-(1 + ε))) hs
  apply Summable.of_nonneg_of_le _ _ hsp
  · exact fun v => Real.rpow_nonneg ((hp' v).le.trans (hq v)) _
  · exact fun v => Real.rpow_le_rpow_of_nonpos (hp' v) (hq v)
      (neg_nonpos.mpr (add_nonneg zero_le_one hε.le))

theorem summable_residue_inv_sq : Summable (fun v => (q v)⁻¹ ^ 2) := by
  have hq' (v : ℕ) : 0 ≤ q v := (Nat.cast_nonneg _).trans (hq v)
  simpa only [Real.rpow_neg (hq' _), show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, inv_pow] using summable_residue_rpow hp hq hd (ε := 1) zero_lt_one

/-- The error term used in the estimate for regularized local factors. -/
theorem summable_local_errors {ε : ℝ} (hε : 0 < ε) {δ : ℕ → ℝ}
    (hδ : δ =O[atTop] (fun v => q v ^ (-(1 + ε)))) :
    Summable (fun v => δ v + (q v)⁻¹ ^ 2) :=
  (summable_of_isBigO_nat (summable_residue_rpow hp hq hd hε) hδ).add
    (summable_residue_inv_sq hp hq hd)

/-- The deviations of the reference masses are absolutely summable. -/
theorem summable_reference_errors {ε : ℝ} (hε : 0 < ε) {a : ℕ → ℝ}
    (ha : (fun v => a v - 1) =O[atTop] (fun v => q v ^ (-(1 + ε)))) :
    Summable (fun v => ‖a v - 1‖) :=
  by simpa only [Real.norm_eq_abs] using (summable_of_isBigO_nat (summable_residue_rpow hp hq hd hε) ha).abs

end Manin
