import QuadraticTwists.ObservableBound
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! # A uniform finite Hecke approximation to a positive part

For a fixed set of primes, finite linear combinations of eigenvalues at
supported indices form an algebra by the full Hecke relation. We approximate
the positive part of the transfer observable by polynomials in this algebra.
The coefficients do not depend on the population or the eigenform.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Transfer
open Finset Sieve

def HeckeSpan (P : Finset ℕ) (f : ∀ F : Population, Fin F.d → ℝ) : Prop :=
  ∃ (S : Finset ℕ) (c : ℕ → ℝ), (∀ s ∈ S, LocalIndex P s) ∧
    ∀ (F : Population) (i : Fin F.d), f F i = ∑ s ∈ S, c s * eigen F i s

namespace HeckeSpan
variable {P : Finset ℕ} {f g : ∀ F : Population, Fin F.d → ℝ}

theorem single {n : ℕ} (hn : LocalIndex P n) : HeckeSpan P (fun F i => eigen F i n) :=
  ⟨{n},fun _ => 1,by simpa using hn,by simp⟩

theorem constant (c : ℝ) : HeckeSpan P (fun _ _ => c) := by
  refine ⟨{1},fun _ => c,?_,by simp [eigen_one]⟩
  simp only [mem_singleton,forall_eq]
  exact ⟨Nat.one_pos,fun p hp hd => (hp.ne_one (Nat.eq_one_of_dvd_one hd)).elim⟩

theorem add (hf : HeckeSpan P f) (hg : HeckeSpan P g) :
    HeckeSpan P (fun F i => f F i + g F i) := by
  obtain ⟨S,a,ha,hu⟩ := hf
  obtain ⟨T,b,hb,hv⟩ := hg
  refine ⟨S ∪ T,fun s => (if s ∈ S then a s else 0) + (if s ∈ T then b s else 0),
    fun s hs => (mem_union.mp hs).elim (ha s) (hb s),?_⟩
  intro F i
  simp only [hu,hv,add_mul,ite_mul,zero_mul,sum_add_distrib,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr (subset_union_left : S ⊆ S ∪ T),
    inter_eq_right.mpr (subset_union_right : T ⊆ S ∪ T)]

theorem scale (c : ℝ) (hf : HeckeSpan P f) :
    HeckeSpan P (fun F i => c * f F i) := by
  obtain ⟨S,a,ha,hu⟩ := hf
  exact ⟨S,fun s => c * a s,ha,by simp only [hu,Finset.mul_sum,mul_assoc,implies_true]⟩

theorem finite_sum {ι : Type} (S : Finset ι)
    (v : ι → ∀ F : Population, Fin F.d → ℝ) (h : ∀ s ∈ S, HeckeSpan P (v s)) :
    HeckeSpan P (fun F i => ∑ s ∈ S, v s F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact constant 0
  | @insert s S hs ih =>
    simp only [sum_insert hs]
    exact add (h s (mem_insert_self _ _)) (ih fun t ht => h t (mem_insert_of_mem ht))

theorem reduced_index {m n b : ℕ} (hm : LocalIndex P m) (hn : LocalIndex P n)
    (h₁ : b ∣ m) (h₂ : b ∣ n) : LocalIndex P (m/b * (n/b)) := by
  have hb := Nat.pos_of_dvd_of_pos h₁ hm.1
  refine ⟨Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hm.1 h₁) hb)
    (Nat.div_pos (Nat.le_of_dvd hn.1 h₂) hb),?_⟩
  intro p hp hd
  exact (hp.dvd_mul.mp hd).elim (fun h => hm.2 p hp (h.trans (Nat.div_dvd_of_dvd h₁)))
    (fun h => hn.2 p hp (h.trans (Nat.div_dvd_of_dvd h₂)))

theorem pair (H : SecondStart.Hecke) {m n : ℕ} (hm : LocalIndex P m) (hn : LocalIndex P n) :
    HeckeSpan P (fun F i => eigen F i m * eigen F i n) := by
  simp_rw [H _ _ _ _ hm.1 hn.1,← Finset.sum_filter]
  apply finite_sum _ (fun b F i => eigen F i (m/b*(n/b)))
  intro b hb
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hb
  exact single (reduced_index hm hn (Nat.mem_divisors.mp h₁).1 h₂)

theorem mul (H : SecondStart.Hecke) (hf : HeckeSpan P f) (hg : HeckeSpan P g) :
    HeckeSpan P (fun F i => f F i * g F i) := by
  obtain ⟨S,a,ha,hu⟩ := hf
  obtain ⟨T,b,hb,hv⟩ := hg
  simp only [hu,hv,Finset.sum_mul,Finset.mul_sum]
  apply finite_sum T (fun n F i => ∑ m ∈ S, a m * eigen F i m * (b n * eigen F i n))
  intro n hn
  apply finite_sum S (fun m F i => a m * eigen F i m * (b n * eigen F i n))
  intro m hm
  simp_rw [mul_mul_mul_comm (a m) _ (b n)]
  exact scale _ (pair H (ha m hm) (hb n hn))

theorem power (H : SecondStart.Hecke) (hf : HeckeSpan P f) (k : ℕ) :
    HeckeSpan P (fun F i => f F i ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact constant 1
  | succ k ih => simp only [pow_succ]; exact mul H ih hf

theorem polynomial (H : SecondStart.Hecke) (hf : HeckeSpan P f) (q : Polynomial ℝ) :
    HeckeSpan P (fun F i => q.eval (f F i)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact add hp hq
  | monomial n c => simp only [Polynomial.eval_monomial]; exact scale c (power H hf n)

end HeckeSpan

theorem observable_span (N : ℕ) : HeckeSpan (places N) (fun F i => observable F N i) := by
  apply HeckeSpan.finite_sum (range N) (fun m F i => u m * eigen F i ((m+1)^2))
  intro m hm
  exact HeckeSpan.scale _ (HeckeSpan.single (local_square N hm))

/-- A single finite list of Hecke coefficients approximates the same
continuous function of the observable simultaneously for all forms. -/
theorem continuous_approximation (H : SecondStart.Hecke) (D : Ramanujan) (N : ℕ)
    (g : ℝ → ℝ) (hg : Continuous g) {ε : ℝ} (he : 0 < ε) :
    ∃ (S : Finset ℕ) (c : ℕ → ℝ), (∀ s ∈ S, LocalIndex (places N) s) ∧
      ∀ (F : Population) (i : Fin F.d),
        |g (observable F N i) - ∑ s ∈ S, c s * eigen F i s| ≤ ε := by
  obtain ⟨M,_,hM⟩ := observable_bound H D N
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn (-M) M g hg.continuousOn ε he
  obtain ⟨S,c,hs,hc⟩ := HeckeSpan.polynomial H (observable_span N) q
  refine ⟨S,c,hs,?_⟩
  intro F i
  rw [← hc F i,abs_sub_comm]
  exact (hq _ (abs_le.mp (hM F i))).le

theorem approximation (H : SecondStart.Hecke) (D : Ramanujan) (N : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (S : Finset ℕ) (c : ℕ → ℝ), (∀ s ∈ S, LocalIndex (places N) s) ∧
      ∀ (F : Population) (i : Fin F.d),
        |max (observable F N i) 0 - ∑ s ∈ S, c s * eigen F i s| ≤ ε :=
  continuous_approximation H D N (fun x => max x 0) (continuous_id.max continuous_const) he

end QuadraticTwists.Arithmetic.Transfer
