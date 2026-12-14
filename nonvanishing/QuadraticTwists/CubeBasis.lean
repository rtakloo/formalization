import QuadraticTwists.TestApprox
import QuadraticTwists.ModelHecke
import QuadraticTwists.LocalGeometric

/-! # Uniform Hecke approximation on the whole local cube

For comparison with a limiting law in Corollary 1.5 the same expansion
must work on all local assignments, including points that need not occur
in any of the finite populations.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Transfer
open Finset Sieve

def basis {P : Finset ℕ} (r : ℕ) (x : Cube P) :=
  Typical.coefficient (fun p => if h : p ∈ P then (x ⟨p,h⟩ : ℝ) else 0) r

theorem basis_hecke {P : Finset ℕ} (x : Cube P) :
    Typical.Hecke (fun r => basis r x) :=
  Typical.coefficient_hecke _

theorem basis_prime {P : Finset ℕ} (p : ↥P) (hp : Nat.Prime p.val) (x : Cube P) :
    basis p.val x = (x p : ℝ) := by
  rw [basis,Typical.coefficient_prime _ hp,dif_pos p.property]

theorem basis_one {P : Finset ℕ} (x : Cube P) : basis 1 x = 1 := by
  simp [basis,Typical.coefficient]

theorem basis_product {P : Finset ℕ} {r : ℕ} (hr : LocalIndex P r) (x : Cube P) :
    basis r x = ∏ p : ↥P, Typical.U (r.factorization p.val) (x p).val := by
  have hs : r.primeFactors ⊆ P := fun p h =>
    hr.2 p (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h)
  rw [basis,Typical.coefficient_on _ hs]
  refine prod_congr rfl fun p _ => ?_
  rw [dif_pos p.property]

private theorem prime_step {l : ℕ → ℝ} (h : Typical.Hecke l)
    {p m : ℕ} (hp : Nat.Prime p) (hm : 0 < m) :
    l (p*m) = l p * l m - if p ∣ m then l (m/p) else 0 := by
  rw [h p m hp.pos hm,hp.divisors,sum_insert (by simp [hp.ne_one.symm])]
  simp [Nat.div_self hp.pos]

/-- The two Hecke systems agree by descending from pm to m and, if p divides m,
to m/p. In particular, no coprimality between a prime and the remaining
part of the index is required. -/
theorem basis_coords (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (D : Ramanujan)
    (H : SecondStart.Hecke) {r : ℕ} (hr : LocalIndex P r) (F : Population) (i : Fin F.d) :
    basis r (coords P hp D F i) = eigen F i r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases he : r = 1
    · rw [he,basis_one,eigen_one]
    obtain ⟨p,hp',m,rfl⟩ := Nat.exists_prime_and_dvd he
    have hpm := hr.2 p hp' (dvd_mul_right _ m)
    have hm : 0 < m := Nat.pos_of_dvd_of_pos (dvd_mul_left m p) hr.1
    have hlt : m < p*m := lt_mul_of_one_lt_left hm hp'.one_lt
    have hl : LocalIndex P m :=
      ⟨hm,fun q hq hd => hr.2 q hq (hd.trans (dvd_mul_left m p))⟩
    have h₁ : basis p (coords P hp D F i) = eigen F i p :=
      basis_prime (P := P) ⟨p,hpm⟩ hp' _
    rw [prime_step (basis_hecke (coords P hp D F i)) hp' hm,
      prime_step (l := eigen F i) (H F i) hp' hm,h₁,ih m hlt hl]
    by_cases hd : p ∣ m
    · have hk : LocalIndex P (m/p) :=
        ⟨Nat.div_pos (Nat.le_of_dvd hm hd) hp'.pos,
          fun q hq h => hl.2 q hq (h.trans (Nat.div_dvd_of_dvd hd))⟩
      rw [if_pos hd,if_pos hd,ih (m/p) ((Nat.div_le_self m p).trans_lt hlt) hk]
    · rw [if_neg hd,if_neg hd]

theorem basis_continuous (P : Finset ℕ) (r : ℕ) :
    Continuous (basis (P:=P) r) := by
  have hu (n : ℕ) : Continuous (Typical.U n) := by
    induction n using Nat.twoStepInduction with
    | zero => exact continuous_const
    | one => exact continuous_id
    | more k ih ih' => exact (continuous_id.mul ih').sub ih
  unfold basis Typical.coefficient
  refine continuous_finset_prod _ fun p _ => (hu _).comp ?_
  by_cases h : p ∈ P
  · simp only [dif_pos h]
    exact continuous_subtype_val.comp (continuous_apply _)
  · simp only [dif_neg h]
    exact continuous_const

def CubeSpan (P : Finset ℕ) (f : Cube P → ℝ) : Prop :=
  ∃ (S : Finset ℕ) (c : ℕ → ℝ), (∀ s ∈ S, LocalIndex P s) ∧
    ∀ x : Cube P, f x = ∑ s ∈ S, c s * basis s x

namespace CubeSpan
variable {P : Finset ℕ} {f g : Cube P → ℝ}

theorem single {n : ℕ} (hn : LocalIndex P n) : CubeSpan P (fun x => basis n x) :=
  ⟨{n},fun _ => 1,by simpa using hn,by simp⟩

theorem constant (c : ℝ) : CubeSpan P (fun _ => c) := by
  refine ⟨{1},fun _ => c,?_,by simp [basis_one]⟩
  simp only [mem_singleton,forall_eq]
  exact ⟨Nat.one_pos,fun p hp hd => (hp.ne_one (Nat.eq_one_of_dvd_one hd)).elim⟩

theorem add (hf : CubeSpan P f) (hg : CubeSpan P g) :
    CubeSpan P (fun x => f x + g x) := by
  obtain ⟨S,a,ha,hu⟩ := hf
  obtain ⟨T,b,hb,hv⟩ := hg
  refine ⟨S ∪ T,fun s => (if s ∈ S then a s else 0) + (if s ∈ T then b s else 0),
    fun s hs => (mem_union.mp hs).elim (ha s) (hb s),?_⟩
  intro x
  simp only [hu,hv,add_mul,ite_mul,zero_mul,sum_add_distrib,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr (subset_union_left : S ⊆ S ∪ T),
    inter_eq_right.mpr (subset_union_right : T ⊆ S ∪ T)]

theorem scale (c : ℝ) (hf : CubeSpan P f) :
    CubeSpan P (fun x => c * f x) := by
  obtain ⟨S,a,ha,hu⟩ := hf
  exact ⟨S,fun s => c * a s,ha,by simp only [hu,Finset.mul_sum,mul_assoc,implies_true]⟩

theorem finite_sum {ι : Type} (S : Finset ι)
    (v : ι → Cube P → ℝ) (h : ∀ s ∈ S, CubeSpan P (v s)) :
    CubeSpan P (fun x => ∑ s ∈ S, v s x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact constant 0
  | @insert s S hs ih =>
    simp only [sum_insert hs]
    exact add (h s (mem_insert_self _ _)) (ih fun t ht => h t (mem_insert_of_mem ht))

theorem pair {m n : ℕ} (hm : LocalIndex P m) (hn : LocalIndex P n) :
    CubeSpan P (fun x => basis m x * basis n x) := by
  simp_rw [basis_hecke _ _ _ hm.1 hn.1,← Finset.sum_filter]
  apply finite_sum _ (fun b x => basis (m/b*(n/b)) x)
  intro b hb
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hb
  exact single (HeckeSpan.reduced_index hm hn (Nat.mem_divisors.mp h₁).1 h₂)

theorem mul (hf : CubeSpan P f) (hg : CubeSpan P g) :
    CubeSpan P (fun x => f x * g x) := by
  obtain ⟨S,a,ha,hu⟩ := hf
  obtain ⟨T,b,hb,hv⟩ := hg
  simp only [hu,hv,Finset.sum_mul,Finset.mul_sum]
  apply finite_sum T (fun n x => ∑ m ∈ S, a m * basis m x * (b n * basis n x))
  intro n hn
  apply finite_sum S (fun m x => a m * basis m x * (b n * basis n x))
  intro m hm
  simp_rw [mul_mul_mul_comm (a m) _ (b n)]
  exact scale _ (pair (ha m hm) (hb n hn))

end CubeSpan

def cubeAlgebra (P : Finset ℕ) : Subalgebra ℝ C(Cube P,ℝ) where
  carrier := {g | CubeSpan P g}
  add_mem' := fun {_ _} hf hg => CubeSpan.add hf hg
  mul_mem' := fun {_ _} hf hg => CubeSpan.mul hf hg
  algebraMap_mem' := fun c => CubeSpan.constant c

/-- A single finite list of local coefficients approximates the test uniformly
on the full cube. The proof uses the real Stone-Weierstrass theorem. -/
theorem basis_approx (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (G : Cube P → ℝ) (hg : Continuous G) {ε : ℝ} (he : 0 < ε) :
    ∃ (S : Finset ℕ) (c : ℕ → ℝ), (∀ s ∈ S, LocalIndex P s) ∧
      ∀ x : Cube P, |G x - ∑ s ∈ S, c s * basis s x| ≤ ε := by
  have hsep : (cubeAlgebra P).SeparatesPoints := by
    intro x y hxy
    rw [Ne,funext_iff,not_forall] at hxy
    obtain ⟨p,hp'⟩ := hxy
    have h := hp p.val p.property
    have hl : LocalIndex P p.val := by
      refine ⟨h.pos,?_⟩
      intro q hq hd
      rcases (Nat.dvd_prime h).mp hd with he|he
      · exact (hq.ne_one he).elim
      · exact he.symm ▸ p.property
    refine ⟨_,⟨⟨basis p.val,basis_continuous P p.val⟩,CubeSpan.single hl,rfl⟩,?_⟩
    change basis p.val x ≠ basis p.val y
    rw [basis_prime p h,basis_prime p h]
    exact fun he => hp' (Subtype.ext he)
  obtain ⟨g,hg'⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints _ hsep G hg ε he
  have hspan : CubeSpan P g.val := g.property
  obtain ⟨S,c,hS,hc⟩ := hspan
  refine ⟨S,c,hS,?_⟩
  intro x
  rw [← hc x,abs_sub_comm,← Real.norm_eq_abs]
  exact (hg' x).le

end QuadraticTwists.Arithmetic.Transfer
