import HilbertWWValuation
import HilbertIdealIndex

/-! §25. Work with the actual ideal of the Hecke operator. Outside its
indexing set use the fixed exceptional modulus (exponent zero elsewhere). -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain Finset
open scoped nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
  {S : Set (Ideal (𝓞 F))} {K : ℝ}
local notation "J" => FractionalIdeal (𝓞 F)⁰ F

def goodPrime (q : Places S K) : HeightOneSpectrum (𝓞 F) :=
  ⟨q.val,q.property.2.1,q.property.1⟩

def goodPlace (q : Places S K) := FinitePlace.mk (goodPrime q)

theorem good_inj : Function.Injective (goodPlace (S:=S) (K:=K)) := by
  intro x y h
  exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal (FinitePlace.mk_eq_iff.mp h))

def detSupport (L : Ideal (𝓞 F)) (r : Places S K → ℕ) (b : Fˣ) : Prop :=
  (∀ q, ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ d^2 * goodPlace q (b:F) = normP q ^ (-(r q:ℝ))) ∧
  (∀ v : HeightOneSpectrum (𝓞 F), (∀ q : Places S K, goodPrime q ≠ v) →
    ∃ n : ℕ, L ≤ v.asIdeal ^ n ∧
      (Ideal.absNorm v.asIdeal:ℝ)^(-(n:ℝ)) ≤ FinitePlace.mk v (b:F))

theorem index_support (L : Ideal (𝓞 F)) (r : Places S K → ℕ)
    (hl : L ≠ ⊥) (b : Fˣ) (h : detSupport L r b) :
    (b:F)⁻¹ ∈ (1:J)/((L * idealIndex r : Ideal (𝓞 F)):J) := by
  classical
  have hi : idealIndex r ≠ 0 := prod_ne_zero_iff.mpr fun q _ => pow_ne_zero _ q.property.1
  apply inverse_local _ (mul_ne_zero hl hi) b
  intro v
  by_cases hv : ∃ q : Places S K, goodPrime q = v
  · obtain ⟨q,rfl⟩ := hv
    obtain ⟨d,hd,hu,e⟩ := h.1 q
    refine ⟨r q,Ideal.mul_le_left.trans (Ideal.dvd_iff_le.mp
      (dvd_prod_of_mem (fun p : Places S K => p.val ^ r p) (mem_univ q))),?_⟩
    change normP q ^ (-(r q:ℝ)) ≤ goodPlace q (b:F)
    rw [← e]
    exact mul_le_of_le_one_left ((goodPlace q).val.nonneg _) (pow_le_one₀ hd hu)
  obtain ⟨n,hn,hb⟩ := h.2 v (not_exists.mp hv)
  exact ⟨n,Ideal.mul_le_right.trans hn,hb⟩

end QuadraticTwists.Hilbert.Hecke
