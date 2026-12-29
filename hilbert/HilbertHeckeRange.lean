import HilbertHeckeRegroup

/-! §28. Common divisors of the two ideal indices. The zero divisor
is impossible on nonzero support. The resulting trace index is
automatically in the X² range. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset NumberField
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "I" => Ideal (𝓞 F)
local notation "N" => Ideal.absNorm

def triples (t D : Finset I) := ((t ×ˢ t) ×ˢ D).filter
  (fun z => z.2 ∣ z.1.1 ∧ z.2 ∣ z.1.2)

theorem hecke_range (t D : Finset I) {X : ℝ}
    (ht : ∀ a ∈ t, a ≠ 0 ∧ (N a:ℝ) ≤ X)
    (z : (I × I) × I) (hz : z ∈ triples t D) :
    (N (traceIndex (reducedPair z)):ℝ) ≤ X^2 ∧
      z.2^2 * traceIndex (reducedPair z) = z.1.1 * z.1.2 := by
  obtain ⟨hz,h1,h2⟩ := mem_filter.mp hz
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_product.mp hz).1
  have hd : z.2 ≠ 0 := fun e => (ht _ ha).1 (zero_dvd_iff.mp (e ▸ h1))
  have he : z.2^2 * traceIndex (reducedPair z) = z.1.1 * z.1.2 := by
    unfold traceIndex reducedPair
    simp only [sq,mul_mul_mul_comm z.2 z.2,factor_spec h1,factor_spec h2]
  refine ⟨?_,he⟩
  have hn : (1:ℝ) ≤ N z.2 := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hd)
  have h := congrArg (fun a : I => (N a:ℝ)) he
  simp only [map_mul,map_pow,Nat.cast_mul,Nat.cast_pow] at h
  refine (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hn (n := 2))).trans ?_
  rw [h,sq]
  exact mul_le_mul (ht _ ha).2 (ht _ hb).2 (by positivity)
    (le_trans (by positivity) (ht _ ha).2)

omit [NumberField F] in
theorem common_divisors (t D : Finset I) (w : I → I → I → ℝ) :
    (∑ a ∈ t, ∑ b ∈ t, ∑ d ∈ D.filter (fun d => d ∣ a ∧ d ∣ b),
      w a b (factorOut d a * factorOut d b)) =
    ∑ z ∈ triples t D, w z.1.1 z.1.2 (traceIndex (reducedPair z)) := by
  unfold triples
  rw [sum_filter,sum_product,sum_product]
  simp only [sum_filter,traceIndex,reducedPair]

end QuadraticTwists.Hilbert.Hecke
