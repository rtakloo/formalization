import Manin.FiniteCancel
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-! §3, Lemma 3.3, Step 2. Expand a finite product of absolutely
summable series of weighted translations. Both primes within a place
and places within a finite truncation may be treated this way. -/

namespace Manin

open scoped BoundedContinuousFunction

theorem hasSum_mul_operators {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : I → (E →L[ℂ] E)} {g : J → (E →L[ℂ] E)} {x y : E →L[ℂ] E}
    (hf : HasSum f x) (hg : HasSum g y) (hs : Summable fun k : I × J => f k.1 * g k.2) :
    HasSum (fun k : I × J => f k.1 * g k.2) (x * y) :=
  hf.mul hg hs

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]

/-- Absolute summability of the scalar coefficients justifies multiplying
the operator series, even if many pairs give the same total shift. -/
theorem hasSum_atomShift_mul {I J : Type*}
    {A B : (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)} {u : I → W} {v : J → W} {c : I → ℂ} {d : J → ℂ}
    (hA : HasSum (fun i => atomShift (u i) (c i)) A)
    (hB : HasSum (fun j => atomShift (v j) (d j)) B)
    (hs : Summable fun p : I × J => ‖c p.1 * d p.2‖) :
    HasSum (fun p : I × J => atomShift (u p.1 + v p.2) (c p.1 * d p.2)) (A * B) := by
  have hi : Summable (fun p : I × J =>
      atomShift (u p.1) (c p.1) * atomShift (v p.2) (d p.2)) := by
    refine hs.of_norm_bounded _ fun p => ?_
    rw [atomShift_mul]
    exact norm_atomShift_le _ _
  simpa only [atomShift_mul] using hasSum_mul_operators hA hB hi

/-- The total shift is additive and the coefficient is multiplicative.
The family of index types can vary from factor to factor. -/
theorem regularProduct_atom_expansion {I : ℕ → Type*}
    {A : ℕ → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))}
    (w : ∀ i, I i → W) (z : ∀ i, I i → ℂ) (m : ℕ)
    (hz : ∀ i < m, Summable (fun k => ‖z i k‖))
    (hA : ∀ i < m, HasSum (fun k => atomShift (w i k) (z i k)) (A i)) :
    Summable (fun k : ∀ i : Fin m, I i => ‖∏ i : Fin m, z i (k i)‖) ∧
    HasSum (fun k : ∀ i : Fin m, I i =>
      atomShift (∑ i : Fin m, w i (k i)) (∏ i : Fin m, z i (k i))) (regularProduct A m) := by
  induction m with
  | zero =>
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    have h0 : atomShift (0 : W) 1 = 1 := by
      ext F t
      rw [atomShift_apply, sub_zero, one_mul]
      rfl
    simpa only [Fintype.sum_unique, Fin.sum_univ_zero, Fin.prod_univ_zero, h0] using
      (hasSum_fintype (fun k : ∀ i : Fin 0, I i =>
        atomShift (∑ i : Fin 0, w i (k i)) (∏ i : Fin 0, z i (k i))))
  | succ m ih =>
    obtain ⟨hprod, hsum⟩ := ih (fun i hi => hz i (Nat.lt_succ_of_lt hi))
      (fun i hi => hA i (Nat.lt_succ_of_lt hi))
    let e : ((∀ i : Fin m, I i) × I m) ≃ (∀ i : Fin (m+1), I i) :=
      (Equiv.prodComm _ _).trans (Fin.snocEquiv fun i : Fin (m+1) => I i)
    have es (k : (∀ i : Fin m, I i) × I m) (i : Fin m) : e k i.castSucc = k.1 i :=
      Fin.snoc_castSucc (α := fun i : Fin (m+1) => I i) (x := k.2) (p := k.1) i
    have el (k : (∀ i : Fin m, I i) × I m) : e k (Fin.last m) = k.2 :=
      Fin.snoc_last (α := fun i : Fin (m+1) => I i) (x := k.2) (p := k.1)
    have hw (k : (∀ i : Fin m, I i) × I m) :
        (∑ i : Fin (m+1), w i (e k i)) = (∑ i : Fin m, w i (k.1 i)) + w m k.2 := by
      rw [Fin.sum_univ_castSucc]
      simp only [es, el]
      rfl
    have hc (k : (∀ i : Fin m, I i) × I m) :
        (∏ i : Fin (m+1), z i (e k i)) = (∏ i : Fin m, z i (k.1 i)) * z m k.2 := by
      rw [Fin.prod_univ_castSucc]
      simp only [es, el]
      rfl
    have hs := hprod.mul_norm (hz m m.lt_succ_self)
    constructor
    · apply e.summable_iff.mp
      simpa only [Function.comp_def, hc] using hs
    · apply e.hasSum_iff.mp
      have ht := hasSum_atomShift_mul hsum (hA m m.lt_succ_self) hs
      simpa only [Function.comp_def, hw, hc] using ht

/-- The local geometric inverse indexed by one exponent for each prime. -/
theorem localInverse_expansion (w : ℕ → W) {z : ℕ → ℂ} {m : ℕ}
    (hz : ∀ i < m, ‖z i‖ < 1) :
    Summable (fun k : Fin m → ℕ => ‖∏ i : Fin m, z i ^ k i‖) ∧
    HasSum (fun k : Fin m → ℕ =>
      atomShift (∑ i : Fin m, k i • w i) (∏ i : Fin m, z i ^ k i)) (localInverse w z m) :=
  regularProduct_atom_expansion (I := fun _ => ℕ) (A := fun i => atomicInverse (w i) (z i))
    (fun i k => k • w i) (fun i k => z i ^ k) m
    (fun i hi => summable_norm_geometric_of_norm_lt_one (hz i hi))
    (fun i hi => (summable_atomShift (w i) (hz i hi)).hasSum)

/-- A finite set of places, with possibly different numbers of primes above each. -/
theorem regularProduct_localInverse_expansion (w : ℕ → ℕ → W) {z : ℕ → ℕ → ℂ}
    {m : ℕ → ℕ} (hz : ∀ v, ∀ i < m v, ‖z v i‖ < 1) (n : ℕ) :
    Summable (fun k : ∀ v : Fin n, Fin (m v) → ℕ =>
      ‖∏ v : Fin n, ∏ i : Fin (m v), z v i ^ k v i‖) ∧
    HasSum (fun k : ∀ v : Fin n, Fin (m v) → ℕ =>
      atomShift (∑ v : Fin n, ∑ i : Fin (m v), k v i • w v i)
        (∏ v : Fin n, ∏ i : Fin (m v), z v i ^ k v i))
      (regularProduct (fun v => localInverse (w v) (z v) (m v)) n) :=
  regularProduct_atom_expansion (I := fun v => Fin (m v) → ℕ)
    (A := fun v => localInverse (w v) (z v) (m v))
    (fun v k => ∑ i : Fin (m v), k i • w v i)
    (fun v k => ∏ i : Fin (m v), z v i ^ k i) n
    (fun v _ => (localInverse_expansion (w v) (hz v)).1)
    (fun v _ => (localInverse_expansion (w v) (hz v)).2)

end Manin
