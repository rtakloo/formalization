import QuadraticTwists.LocalGeometric
import QuadraticTwists.MixedCoeff

/-! # Short products in the resonator
A trace estimate at every index through ∏ p^e controls the monomial
∏ λ(p)^e with explicit loss 2^(∑ e). The same lemma handles the two
twists, their product, and the unweighted eighth moment.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Large
open Finset Real Sieve Typical

def walk (v : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, r => v r
  | k+1, 0 => walk v k 1
  | k+1, r+1 => walk v k (r+2) + walk v k r

variable {n : ℕ} {ι : Type} [DecidableEq ι]

theorem walk_error (x w : Fin n → ℝ) (v : ℕ → ℝ) (z : ℝ) {E : ℝ} (hE : 0 ≤ E)
    (k r : ℕ) (h : ∀ j ≤ k+r, |(∑ i, w i * U j (x i)) - z*v j| ≤ E) :
    |(∑ i, w i * ((x i)^k * U r (x i))) - z*walk v k r| ≤ 2^k * E := by
  induction k generalizing r with
  | zero => simpa [walk] using h r (by omega)
  | succ k ih =>
    cases r with
    | zero =>
      have he := ih 1 (fun j hj => h j (by omega))
      simp only [walk,U,pow_succ,mul_one] at he ⊢
      exact he.trans (by rw [mul_assoc]; gcongr; linarith)
    | succ r =>
      have he := ih (r+2) (fun j hj => h j (by omega))
      have hf := ih r (fun j hj => h j (by omega))
      have h₁ (i : Fin n) :
          w i * (x i ^ (k+1) * U (r+1) (x i)) =
          w i * (x i ^ k * U (r+2) (x i)) + w i * (x i ^ k * U r (x i)) := by
        rw [Transfer.cheb_rec]; ring
      simp_rw [h₁]
      rw [sum_add_distrib,walk,mul_add,add_sub_add_comm,pow_succ,mul_comm _ (2:ℝ),
        mul_assoc,two_mul]
      exact (abs_add_le _ _).trans (add_le_add he hf)

theorem product_walk (s : Finset ι) (x : Fin n → ι → ℝ) (v : ι → ℕ → ℝ)
    (e : ι → ℕ) (w : Fin n → ℝ) (z : ℝ) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ d : ι → ℕ, (∀ p ∈ s, d p ≤ e p) →
      |(∑ i, w i * ∏ p ∈ s, U (d p) (x i p)) - z * ∏ p ∈ s, v p (d p)| ≤ E) :
    |(∑ i, w i * ∏ p ∈ s, (x i p)^(e p)) - z * ∏ p ∈ s, walk (v p) (e p) 0| ≤
      2^(∑ p ∈ s, e p) * E := by
  induction s using Finset.induction_on generalizing w z with
  | empty => simpa using h e (fun _ _ => le_rfl)
  | @insert p s hp ih =>
    let W (i : Fin n) := w i * ∏ q ∈ s, (x i q)^(e q)
    let Z := z * ∏ q ∈ s, walk (v q) (e q) 0
    have he : ∀ j ≤ e p + 0, |(∑ i, W i * U j (x i p)) - Z*v p j| ≤
        2^(∑ q ∈ s, e q) * E := by
      intro j hj
      have hu := ih (fun i => w i * U j (x i p)) (z*v p j) (by
        intro d hd
        let d' := Function.update d p j
        have hd' : ∀ q ∈ insert p s, d' q ≤ e q := by
          intro q hq
          rcases mem_insert.mp hq with rfl|hq₀
          · simpa [d'] using hj
          · have hn : q ≠ p := by rintro rfl; exact hp hq₀
            simpa [d',hn] using hd q hq₀
        have ht := h d' hd'
        have eq : d' p = j := Function.update_self _ _ _
        have eq' (q : ι) (hq : q ∈ s) : d' q = d q :=
          Function.update_of_ne (by rintro rfl; exact hp hq) _ _
        simp only [prod_insert hp,eq] at ht
        have ex (i : Fin n) : (∏ q ∈ s, U (d' q) (x i q)) = ∏ q ∈ s, U (d q) (x i q) :=
          prod_congr rfl fun q hq => by rw [eq' q hq]
        have ev : (∏ q ∈ s, v q (d' q)) = ∏ q ∈ s, v q (d q) :=
          prod_congr rfl fun q hq => by rw [eq' q hq]
        simpa only [ex,ev,mul_assoc] using ht)
      simpa only [W,Z,mul_right_comm _ (U j _),mul_right_comm z (v p j)] using hu
    have hh := walk_error (fun i => x i p) W (v p) Z (by positivity) (e p) 0 he
    simp only [W,Z,U,mul_one] at hh
    simpa only [prod_insert hp,sum_insert hp,pow_add,mul_assoc,
      mul_comm (x _ p ^ e p),mul_comm (walk (v p) (e p) 0)] using hh

open HarmonicBox
variable {S : Finset ℕ}

def Multiplicative (φ : ℕ → ℝ) : Prop :=
  φ 1 = 1 ∧ ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → φ (m*n) = φ m * φ n

theorem encode_phi (hp : ∀ p ∈ S, Nat.Prime p) {φ : ℕ → ℝ} (hφ : Multiplicative φ)
    (d : ↥S → ℕ) : φ (encode S d) = ∏ p : ↥S, φ (p.val ^ d p) := by
  unfold encode
  generalize (univ : Finset ↥S) = s
  induction s using Finset.induction_on with
  | empty => simp [hφ.1]
  | @insert p s h ih =>
    rw [prod_insert h,prod_insert h,← ih]
    apply hφ.2 _ _ (pow_pos (hp _ p.property).pos _)
      (prod_pos fun q _ => pow_pos (hp _ q.property).pos _)
    apply Nat.Coprime.prod_right
    intro q hq
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.pow_right
    exact (Nat.coprime_primes (hp _ p.property) (hp _ q.property)).mpr
      fun he => h ((Subtype.ext he : p = q).symm ▸ hq)

theorem encode_eigen (hp : ∀ p ∈ S, Nat.Prime p) (hh : SecondStart.Hecke)
    (F : Population) (i : Fin F.d) (d : ↥S → ℕ) :
    eigen F i (encode S d) = ∏ p : ↥S, U (d p) (eigen F i p.val) := by
  rw [encode_phi hp (φ := eigen F i)
    ⟨eigen_one _ _,fun _ _ hm hn hc => eigen_coprime hh _ _ hm hn hc⟩]
  exact prod_congr rfl fun p _ => Transfer.eigen_prime_power hh (hp _ p.property) _ _ _

theorem trace_walk (hp : ∀ p ∈ S, Nat.Prime p) (hh : SecondStart.Hecke)
    (F : Population) (w : Fin F.d → ℝ) (e : ↥S → ℕ) (z : ℝ)
    (φ : ℕ → ℝ) (hφ : Multiplicative φ) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ m : ℕ, 0 < m → m ≤ encode S e →
      |(∑ i, w i * eigen F i m) - z * φ m| ≤ E) :
    |(∑ i, w i * ∏ p : ↥S, (eigen F i p.val)^(e p)) -
      z * ∏ p : ↥S, walk (fun r => φ (p.val^r)) (e p) 0| ≤ 2^(∑ p, e p) * E := by
  apply product_walk univ (fun i p => eigen F i p.val) (fun p r => φ (p.val ^ r)) e w z hE
  intro d hd
  have he := h (encode S d) (positive hp d) (by
    unfold encode
    exact prod_le_prod' fun p h => Nat.pow_le_pow_right (hp _ p.property).pos (hd p h))
  simpa only [encode_eigen hp hh,encode_phi hp hφ] using he

end QuadraticTwists.Arithmetic.Large
