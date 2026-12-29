import HilbertMixedLatticeSum
import HilbertMixedWeightedCost

/-! §25. Absolute summation of the signed orbit majorant in the
scaled lattice, with fixed modulus and variable Hecke ideal. -/
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped nonZeroDivisors
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "J" => FractionalIdeal (𝓞 F)⁰ F

theorem mixed_weighted_lattice (s : V → ℝ) (hs : ∀ j, 0 < s j)
    (B I : Ideal (𝓞 F)) (f : Fˣ → ℂ) {D e ε K : ℝ}
    (hD : 0 ≤ D) (hb : 0 < (Ideal.absNorm B:ℝ)) (he : 0 < e) (hu : 2*e ≤ ε)
    (hp : 1 ≤ 2-2*e) (hk : (∏ j, s j) = K) (hl : 1 ≤ (Ideal.absNorm I:ℝ))
    (hr : (Ideal.absNorm I:ℝ) ≤ K)
    (h : ∀ t, (f t ≠ 0 → (t:F) ∈ (1:J)/((B*I : Ideal (𝓞 F)):J)) ∧
      ‖f t‖ ≤ D * Real.sqrt K * (Ideal.absNorm I:ℝ)^(1/2+e) *
        ∏ j, (max 1 |mixedCoords s t j|)^(e-2)) :
    Summable f ∧ (∑' t, ‖f t‖) ≤ mixedWeightedCost (Fintype.card V) D (Ideal.absNorm B:ℝ) e *
      K^(-3/2+ε) * (Ideal.absNorm I:ℝ)^(5/2+ε) := by
  have hbi : 0 < (Ideal.absNorm (B*I):ℝ) := by
    rw [map_mul,Nat.cast_mul]
    exact mul_pos hb (zero_lt_one.trans_le hl)
  have hc : 0 ≤ D * Real.sqrt K * (Ideal.absNorm I:ℝ)^(1/2+e) := by positivity
  obtain ⟨hsm,hbnd⟩ := mixed_lattice_sum (Classical.arbitrary V) s hs (B*I) hbi
    (fun t => ‖f t‖) hc he.le hp (by linarith) (fun _ => norm_nonneg _)
    (fun t ht => (h t).1 (norm_ne_zero_iff.mp ht)) (fun t _ => (h t).2)
  rw [hk,map_mul,Nat.cast_mul] at hbnd
  exact ⟨hsm.of_norm,hbnd.trans (mixed_weighted_cost _ hD hb he hu (hl.trans hr) hl).2⟩

end QuadraticTwists.Hilbert.Hecke
