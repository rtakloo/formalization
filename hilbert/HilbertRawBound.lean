import HilbertAbsorption

/-! §28. First bound in (typ) with a decaying remainder, using the
§24 trace with epsilon 1/4 and the prime estimates at the two cutoffs. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Real QuadraticTwists.Hilbert.Primes QuadraticTwists.Typical
open scoped ContDiff

theorem raw_bound (w : ℝ → ℝ) (hd : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hw : ∀ x, 1 ≤ x → w x = 0) (hn : ∀ x, |w x| ≤ 1) {A : ℝ} (ha : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P ι : Type} [Fintype P] [DecidableEq P]
      (p : P → ℝ) (r : Finset P) (K θ B D : ℝ)
      (s : Finset ι) (v : ι → ℝ) (t : ι → P → ℝ),
      let R := log (log K)
      let X := K^θ
      let Y := K^(1/R^4:ℝ)
      let J := ⌈R^2⌉₊
      (∀ j, 2 ≤ p j) → 1 < K → 0 < θ → θ < 1/3 →
      8 ≤ R → 2*A ≤ R → 148 ≤ θ*R^2 → 4 ≤ Y → (∀ j ∈ r, p j ≤ Y) →
      0 ≤ B → 0 ≤ D →
      (∑ j, 1/p j) ≤ log (log X)+A →
      log (log Y)-A ≤ (∑ j ∈ r, 1/p j) →
      tiltConstant * (∑ j, 1/(p j)^(3/2:ℝ)) ≤ 2*A →
      (∀ k : P → ℕ, 1 ≤ size p k → size p k ≤ K →
        |(∑ i ∈ s, v i * basis k (t i)) - B * (if k = 0 then 1 else 0)| ≤
          D * K^(-3+1/4:ℝ) * (size p k)^(3/2+1/4:ℝ)) →
      let a := fun j => 1/√(p j)
      let W := fun d => w (log (Squarefree.index p d)/log X)
      (∑ i ∈ s, v i * ((∑ m, Squarefree.coeff p W m *
        ∏ j, if m j then a j*t i j else 1) * amp J (∑ j ∈ r, a j*t i j))^2) ≤
        B * (C * exp (3*R) * R^8) +
        D/X := by
  obtain ⟨C,hC,H⟩ := spectral_bound w hd hc hw hn (show 0 ≤ 2*A by positivity)
  refine ⟨C,hC,?_⟩
  intro P ι _ _ p r K θ B D s v t R X Y J hp hk ht ht' hR hA hθ hy hr hb hd' hu hl hz tr a W
  have kp := zero_lt_one.trans hk
  have hx : 1 < X := one_lt_rpow hk ht
  have hX : X ≤ K := rpow_le_self_of_one_le hk.le (by linarith)
  have h3 : X^3 ≤ K := by
    unfold X
    rw [← rpow_mul_natCast kp.le]
    apply rpow_le_self_of_one_le hk.le
    norm_num
    linarith
  have hj : R^2 ≤ (J:ℝ) := Nat.le_ceil _
  have hj' : (J:ℝ) ≤ 2*R^2 := by
    have h := Nat.ceil_lt_add_one (sq_nonneg R)
    unfold J
    nlinarith
  have hJ : 4*(R+2*A) ≤ (J:ℝ) := by nlinarith
  obtain ⟨hm,htail⟩ := ranges p r hx hX (show 0 < R by linarith) rfl hu hl
  have hmass : (∑ j, 1/p j) ≤ R+2*A := by linarith
  have loss := range_loss hk (show 1 ≤ R by linarith) rfl
    (show R+2*A ≤ 2*R by linarith) hj' hθ
  obtain ⟨hs,he⟩ := absorb hp r hx h3 hy hr hmass (by linarith) hJ loss hd'
  refine (H p r X Y R B (D/K) J s v t hp hx (by linarith) hr hb (by positivity)
    (by linarith) (by linarith) hmass htail hz ?_).trans (add_le_add le_rfl he)
  intro k h
  have h1 : 1 ≤ size p k := Finset.prod_induction _ (fun z => 1 ≤ z) (fun x y hx' hy' => by nlinarith) le_rfl (fun j _ => one_le_pow₀ (by linarith [hp j]))
  exact (tr k h1 (h.trans hs)).trans (trace_uniform hk.le (by linarith) (h.trans hs) hd')

end QuadraticTwists.Hilbert.Hecke
