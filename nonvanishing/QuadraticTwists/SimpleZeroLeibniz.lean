import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! §21.1, (21.5). The Leibniz rule for an iterated derivative of a
finite product, expanded over tuples of indices.

The mixed coefficient test of (21.5) is a Taylor coefficient in two
shifts of a sum of products over the prime places.  Differentiating the
product `m` times distributes the derivatives over the places, and the
resulting term depends only on how many derivatives each place receives.
Recording the distribution as a tuple of places, rather than as a
multiplicity function, keeps the combinatorics of the assembly in the
same form as in (21.4). -/
noncomputable section
namespace QuadraticTwists.Leibniz
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- How many entries of a tuple land on a given index. -/
def multi {n : ℕ} (t : Fin n → ι) (j : ι) : ℕ := (univ.filter (fun i => t i = j)).card

theorem multi_empty (t : Fin 0 → ι) (j : ι) : multi t j = 0 := by
  simp [multi]

theorem multi_cons {n : ℕ} (a : ι) (t : Fin n → ι) (j : ι) :
    multi (Fin.cons a t) j = multi t j + (if a = j then 1 else 0) := by
  simp only [multi, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [add_comm]

/-- Splitting a tuple into its head and its tail. -/
def consEquiv (α : Type) (n : ℕ) : (Fin (n+1) → α) ≃ α × (Fin n → α) where
  toFun f := (f 0, Fin.tail f)
  invFun p := Fin.cons p.1 p.2
  left_inv f := Fin.cons_self_tail f
  right_inv p := by simp

theorem sum_tuple_succ {α : Type} [Fintype α] {n : ℕ} (f : (Fin (n+1) → α) → ℝ) :
    ∑ t : Fin (n+1) → α, f t = ∑ a : α, ∑ t' : Fin n → α, f (Fin.cons a t') := by
  have h1 : ∑ t : Fin (n+1) → α, f t = ∑ p : α × (Fin n → α), f (Fin.cons p.1 p.2) := by
    refine Fintype.sum_equiv (consEquiv α n) _ _ fun t => ?_
    show f t = f (Fin.cons (t 0) (Fin.tail t))
    rw [Fin.cons_self_tail]
  rw [h1, Fintype.sum_prod_type]

/-- One differentiation of a product over the places, with the
derivatives of the local factors given by a family indexed by the number
of derivatives already taken. -/
theorem hasDerivAt_prod (A : ℕ → ι → ℝ → ℝ)
    (hA : ∀ (a : ℕ) (j : ι) (x : ℝ), HasDerivAt (A a j) (A (a+1) j x) x)
    {n : ℕ} (t : Fin n → ι) (x : ℝ) :
    HasDerivAt (fun z => ∏ j, A (multi t j) j z)
      (∑ i : ι, (∏ j ∈ univ.erase i, A (multi t j) j x) * A (multi t i + 1) i x) x := by
  have h := HasDerivAt.finset_prod (𝕜 := ℝ) (u := (univ : Finset ι))
    (f := fun j z => A (multi t j) j z) (f' := fun j => A (multi t j + 1) j x)
    (x := x) (fun j _ => hA _ _ _)
  simpa only [smul_eq_mul] using h

/-- The iterated derivative of a finite combination of products over the
places, expanded over tuples: each tuple records which place each
derivative hits. -/
theorem iteratedDeriv_sum_prod {κ : Type} [Fintype κ] (c : κ → ℝ) (A : κ → ℕ → ι → ℝ → ℝ)
    (hA : ∀ (k : κ) (a : ℕ) (j : ι) (x : ℝ), HasDerivAt (A k a j) (A k (a+1) j x) x) :
    ∀ (n : ℕ) (x : ℝ), iteratedDeriv n (fun z => ∑ k, c k * ∏ j, A k 0 j z) x
      = ∑ k, c k * ∑ t : Fin n → ι, ∏ j, A k (multi t j) j x := by
  intro n
  induction n with
  | zero =>
    intro x
    simp only [iteratedDeriv_zero, multi_empty]
    refine sum_congr rfl fun k _ => ?_
    rw [Finset.sum_const, Finset.card_univ]
    simp
  | succ n ih =>
    intro x
    have hfun : (iteratedDeriv n fun z => ∑ k, c k * ∏ j, A k 0 j z)
        = fun z => ∑ k, c k * ∑ t : Fin n → ι, ∏ j, A k (multi t j) j z := funext ih
    have hd : HasDerivAt (fun z => ∑ k, c k * ∑ t : Fin n → ι, ∏ j, A k (multi t j) j z)
        (∑ k, c k * ∑ t : Fin n → ι,
          ∑ i : ι, (∏ j ∈ univ.erase i, A k (multi t j) j x) * A k (multi t i + 1) i x) x := by
      refine HasDerivAt.sum fun k _ => HasDerivAt.const_mul _ ?_
      exact HasDerivAt.sum fun t _ => hasDerivAt_prod (A k) (hA k) t x
    rw [iteratedDeriv_succ, hfun, hd.deriv]
    refine sum_congr rfl fun k _ => congrArg (c k * ·) ?_
    have hstep : ∀ (a : ι) (t : Fin n → ι),
        (∏ j, A k (multi (Fin.cons a t) j) j x)
          = (∏ j ∈ univ.erase a, A k (multi t j) j x) * A k (multi t a + 1) a x := by
      intro a t
      rw [← Finset.mul_prod_erase univ (fun j => A k (multi (Fin.cons a t) j) j x)
        (mem_univ a), multi_cons]
      simp only [if_pos rfl]
      rw [mul_comm]
      refine congrArg (· * A k (multi t a + 1) a x) (prod_congr rfl fun j hj => ?_)
      rw [multi_cons, if_neg (Ne.symm (Finset.ne_of_mem_erase hj)), add_zero]
    calc (∑ t : Fin n → ι, ∑ i : ι,
            (∏ j ∈ univ.erase i, A k (multi t j) j x) * A k (multi t i + 1) i x)
        = ∑ i : ι, ∑ t : Fin n → ι,
            (∏ j ∈ univ.erase i, A k (multi t j) j x) * A k (multi t i + 1) i x :=
          Finset.sum_comm
      _ = ∑ a : ι, ∑ t : Fin n → ι, ∏ j, A k (multi (Fin.cons a t) j) j x :=
          sum_congr rfl fun a _ => sum_congr rfl fun t _ => (hstep a t).symm
      _ = ∑ t' : Fin (n+1) → ι, ∏ j, A k (multi t' j) j x :=
          (sum_tuple_succ (fun t' : Fin (n+1) → ι => ∏ j, A k (multi t' j) j x)).symm

/-- The mixed iterated derivative in two shifts, expanded over a pair of
tuples: one for the derivatives in each shift. -/
theorem iteratedDeriv_sum_prod₂ {κ : Type} [Fintype κ] (c : κ → ℝ)
    (A : κ → ℕ → ℕ → ι → ℝ → ℝ → ℝ)
    (hx : ∀ (k : κ) (a b : ℕ) (j : ι) (y x : ℝ),
      HasDerivAt (fun z => A k a b j z y) (A k (a+1) b j x y) x)
    (hy : ∀ (k : κ) (a b : ℕ) (j : ι) (x y : ℝ),
      HasDerivAt (A k a b j x) (A k a (b+1) j x y) y)
    (M N : ℕ) (x y : ℝ) :
    iteratedDeriv M (fun z => iteratedDeriv N (fun u => ∑ k, c k * ∏ j, A k 0 0 j z u) y) x
      = ∑ k, c k * ∑ t : Fin M → ι, ∑ r : Fin N → ι,
          ∏ j, A k (multi t j) (multi r j) j x y := by
  have hinner : ∀ z, iteratedDeriv N (fun u => ∑ k, c k * ∏ j, A k 0 0 j z u) y
      = ∑ p : κ × (Fin N → ι), c p.1 * ∏ j, A p.1 0 (multi p.2 j) j z y := by
    intro z
    rw [iteratedDeriv_sum_prod c (fun k b j u => A k 0 b j z u)
      (fun k b j u => hy k 0 b j z u) N y, Fintype.sum_prod_type]
    exact sum_congr rfl fun k _ => by rw [Finset.mul_sum]
  rw [funext hinner, iteratedDeriv_sum_prod (fun p : κ × (Fin N → ι) => c p.1)
    (fun p a j z => A p.1 a (multi p.2 j) j z y)
    (fun p a j z => hx p.1 a (multi p.2 j) j y z) M x, Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  dsimp only
  calc (∑ r : Fin N → ι, c k * ∑ t : Fin M → ι, ∏ j, A k (multi t j) (multi r j) j x y)
      = ∑ r : Fin N → ι, ∑ t : Fin M → ι, c k * ∏ j, A k (multi t j) (multi r j) j x y :=
        sum_congr rfl fun r _ => by rw [Finset.mul_sum]
    _ = ∑ t : Fin M → ι, ∑ r : Fin N → ι, c k * ∏ j, A k (multi t j) (multi r j) j x y :=
        Finset.sum_comm
    _ = c k * ∑ t : Fin M → ι, ∑ r : Fin N → ι, ∏ j, A k (multi t j) (multi r j) j x y := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun t _ => by rw [Finset.mul_sum]

end QuadraticTwists.Leibniz
