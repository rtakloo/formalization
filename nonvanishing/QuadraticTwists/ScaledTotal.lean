import QuadraticTwists.ScaledAtom
import QuadraticTwists.ScaledIndex

/-! # Summing the separated lattice estimate over divisors and signs

The atom estimate holds for every divisor `g` of the common period and
every sign of the first coordinate. There are `tau Q` divisors and two
signs, so the total cost is the bill of §8.
-/
noncomputable section
namespace QuadraticTwists.Scaled
open MobiusBox Poisson Finset Real Lattice Arithmetic.TraceError
open SaddleSum (coefficient Triple principalTerm candidates)
open scoped Classical

variable {Q : ℕ} {D E : Primitive} {K C T l R B : ℝ}
variable {i : Period Q D} {j : Period Q E}

/-- Divisors and factorizations are counted by the same function. -/
theorem card_divisors (n : ℕ) : (n.divisors.card : ℝ) = tau n := by
  rw [tau,← Nat.map_div_right_divisors,Finset.card_map]

/-- The atom bound is a bound for each of the `2*tau Q` atoms. -/
theorem atom_nonneg (hk : 2 ≤ K) (hc : 1 ≤ C) (hl : 0 < l) (hB : 0 ≤ B) :
    0 ≤ (8*π / √(2*π*(K-1))) * B * (boxCount K * price K C T l R 1 1 * Aggregate.Z^2) := by
  have h₁ : 0 ≤ boxCount K := by unfold boxCount; positivity
  have h₂ := price_nonneg hk hc hl T R 1 1
  have h₃ : (0:ℝ) ≤ 8*π / √(2*π*(K-1)) := by positivity
  have : 0 ≤ boxCount K * price K C T l R 1 1 * Aggregate.Z^2 := by positivity
  exact mul_nonneg (mul_nonneg h₃ hB) this

/-- **The separated leading sum of §8.** Arbitrary bounded coefficients on
the two factorizations and the dual weight of the moment. -/
theorem total_bound (hk : 2 ≤ K) (hc : 1 ≤ C) (hr : 0 < R) (hl : 0 < l)
    (hQl : (Q:ℝ) ≤ l) (hs : l^(4/3:ℝ)*R ≤ K^(2/3:ℝ))
    (hz : l^2*R ≤ K) (vd : Differencing) (cf : FirstDerivative C)
    (ht : 0 < T) (htau : ∀ n : ℕ, (n:ℝ) ≤ 2*K → tau n ≤ T) (hQ : (Q:ℝ) ≤ 2*K)
    (H : Factors i j B) (hB : 0 ≤ B)
    {f h : ℕ → ℕ → ℂ} {γ : ℕ → ℕ → ℂ} (hf : ∀ a b, ‖f a b‖ ≤ 1)
    (hh : ∀ c d, ‖h c d‖ ≤ 1)
    (hγ : ∀ u ∈ Aggregate.indices R, ∀ v ∈ Aggregate.indices (R/u),
      ‖γ u v‖ ≤ 8*π / ((u:ℝ)*√(v:ℝ))) :
    ‖∑ u ∈ Aggregate.indices R, ∑ v ∈ Aggregate.indices (R/u),
      ∑ t ∈ candidates (Q^2*v), coefficient i j v t * summand K i j f h γ u v t‖ ≤
      bill K C T l R B := by
  set A : ℝ := (8*π / √(2*π*(K-1))) * B *
    (boxCount K * price K C T l R 1 1 * Aggregate.Z^2) with hA
  have hAn : 0 ≤ A := atom_nonneg hk hc hl hB
  have key : ∀ u ∈ Aggregate.indices R,
      (∑ v ∈ Aggregate.indices (R/u), ∑ t ∈ candidates (Q^2*v),
        coefficient i j v t * summand K i j f h γ u v t) =
      ∑ g ∈ Q.divisors, ∑ s : Bool, ∑ r ∈ domain (Q/g) ⌊R/u⌋₊,
        if free (Q/g) r ∧ primitive r then
          coefficient i j r.2.2 (triple g s r) *
            summand K i j f h γ u r.2.2 (triple g s r)
        else 0 := fun u _ => reindex i j ⌊R/u⌋₊ (fun v t => summand K i j f h γ u v t)
  rw [Finset.sum_congr rfl key,Finset.sum_comm]
  refine (norm_sum_le _ _).trans ?_
  have step : ∀ g ∈ Q.divisors,
      ‖∑ u ∈ Aggregate.indices R, ∑ s : Bool, ∑ r ∈ domain (Q/g) ⌊R/u⌋₊,
        if free (Q/g) r ∧ primitive r then
          coefficient i j r.2.2 (triple g s r) *
            summand K i j f h γ u r.2.2 (triple g s r)
        else 0‖ ≤ 2*A := by
    intro g hd
    rw [Finset.sum_comm]
    have hgl : ((Q/g:ℕ):ℝ) ≤ l :=
      le_trans (by exact_mod_cast Nat.div_le_self Q g) hQl
    refine (norm_sum_le _ _).trans ?_
    have hb : ∀ s : Bool, ‖∑ u ∈ Aggregate.indices R, ∑ r ∈ domain (Q/g) ⌊R/u⌋₊,
        if free (Q/g) r ∧ primitive r then
          coefficient i j r.2.2 (triple g s r) *
            summand K i j f h γ u r.2.2 (triple g s r)
        else 0‖ ≤ A := fun s =>
      atom_bound hk hc hr hl hgl hs hz vd cf ht htau H hd s hf hh hγ
    calc ∑ s : Bool, ‖_‖ ≤ ∑ _s : Bool, A := Finset.sum_le_sum (fun s _ => hb s)
      _ = 2*A := by simp [Finset.sum_const,two_mul]
  refine (Finset.sum_le_sum step).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,bill]
  have hcard : ((Q.divisors.card:ℝ)) ≤ T := (card_divisors Q).trans_le (htau Q hQ)
  calc ((Q.divisors.card:ℝ))*(2*A) ≤ T*(2*A) :=
        mul_le_mul_of_nonneg_right hcard (by linarith)
    _ = T*2*A := by ring

/-- The contracted finite sum of the Mellin separation is the sum over
candidates with the dual weight in front. -/
theorem contract_eq_sum (K : ℝ) (i : Period Q D) (j : Period Q E)
    (f h : ℕ → ℕ → ℂ) (γ : ℕ → ℕ → ℂ) (u v : ℕ) :
    (∑ t ∈ candidates (Q^2*v), coefficient i j v t * summand K i j f h γ u v t) =
      γ u v * SaddleMellin.contract K i j v f h := by
  rw [SaddleMellin.contract,Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by
    unfold summand SaddleMellin.bare
    ring

/-- **The leading saddle sum of the square moment, estimated.** The only
remaining inputs are the two universal lattice premises, the divisor
bound through `T` and the finite separation of the Poisson coefficient. -/
theorem dual_estimate (J : Arithmetic.Instance) {η : ℝ} {R : ℝ} (hη : 0 < η)
    (hR : InRange J η R) (hlog : 1 < log (Arithmetic.Sieve.K J))
    (Hm : Arithmetic.MellinBounds.Inputs)
    {χ ψ : Primitive} (i : Period J.D.q χ) (j : Period J.D.q ψ)
    {β : ℕ → ℝ} {κ : ℕ → ℂ} {ω : ℂ}
    (hb : ∀ n, |β n| ≤ 1) (hκ : ∀ n, ‖κ n‖ ≤ 1) (hw : ‖ω‖ = 1)
    (hc : 1 ≤ C) (vd : Differencing) (cf : FirstDerivative C)
    (ht : 0 < T) (htau : ∀ n : ℕ, (n:ℝ) ≤ 2*Arithmetic.Sieve.K J → tau n ≤ T)
    (hQ : (J.D.q:ℝ) ≤ 2*Arithmetic.Sieve.K J)
    (H : Factors i j B) (hB : 0 ≤ B) :
    |∑ u ∈ Aggregate.indices R, ∑ v ∈ Aggregate.indices (R/u),
      β (u*v) * SaddleSum.entry u v (κ u) ω
        (SaddleSum.main J J (Arithmetic.Sieve.K J) i j u v)| ≤
      SaddleMellin.constant * (1+log (log (Arithmetic.Sieve.K J)))^2 *
        bill (Arithmetic.Sieve.K J) C T (J.D.q:ℝ) R B := by
  have hk : 2 ≤ Arithmetic.Sieve.K J := by
    have he : 1 ≤ Arithmetic.MellinBounds.ell J := by
      unfold Arithmetic.MellinBounds.ell; exact_mod_cast J.F.weight_pos
    linarith [Arithmetic.MellinBounds.twice_ell J]
  have hql : (0:ℝ) < (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  have hz : (J.D.q:ℝ)^2*R ≤ Arithmetic.Sieve.K J :=
    hR.2.2.1.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by linarith : 1-η ≤ 1)).trans_eq (Real.rpow_one _))
  have hbill : 0 ≤ bill (Arithmetic.Sieve.K J) C T (J.D.q:ℝ) R B := by
    rw [bill]
    have := atom_nonneg (K := Arithmetic.Sieve.K J) (C := C) (T := T) (l := (J.D.q:ℝ))
      (R := R) (B := B) hk hc hql hB
    nlinarith [ht.le]
  refine SaddleMellin.square_transfer J hη hR hlog Hm i j hb hκ hw hbill ?_
  intro f g γ hf hg hγ
  have := total_bound (i := i) (j := j) hk hc (by linarith [hR.2.1]) hql le_rfl
    hR.2.2.2 hz vd cf ht htau hQ H hB hf hg hγ
  rwa [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl
    (fun v _ => contract_eq_sum (Arithmetic.Sieve.K J) i j f g γ u v))] at this

end QuadraticTwists.Scaled
