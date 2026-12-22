import QuadraticTwists.SaddleMellin

/-! # The Mellin transfer with the density as a parameter

The passage from the separated weights of §6 to the contracted finite
sum uses the density only through its integrability, its mass, and the
pointwise factorization. Stating those three as hypotheses lets the
same chain carry the differentiated weights of §21.
-/
noncomputable section
namespace QuadraticTwists.SaddleMellin
open Arithmetic Arithmetic.MellinBounds Arithmetic.SmoothMellin
open SaddleSum Real MeasureTheory Set Poisson

variable {Q : ℕ} {χ ψ : Primitive} {K X M : ℝ}

/-- The finite main sum of §6 with an arbitrary weight in place of the
product of the two smooth profiles. -/
def genMain (W : ℕ → ℕ → Triple → ℂ) (K : ℝ) (i : Period Q χ) (j : Period Q ψ) (u v : ℕ) :=
  sum i j v (candidates (Q^2*v)) (fun p => principalTerm (K-1) Q (Q^2*v) p (W u v p))

/-- The separated form of one main sum, for one pair `u,v`. -/
theorem genMain_split {σ : ℝ × ℝ → ℂ} {W : ℕ → ℕ → Triple → ℂ}
    (i : Period Q χ) (j : Period Q ψ) (u v : ℕ)
    (hint : ∀ p ∈ candidates (Q^2*v),
      Integrable (fun r => σ r * weightFactor K r u (Q^2*v) p))
    (hsep : ∀ p ∈ candidates (Q^2*v),
      W u v p = ∫ r, σ r * weightFactor K r u (Q^2*v) p) :
    Integrable (fun r => σ r * freeSum K i j u v r) ∧
      genMain W K i j u v = ∫ r, σ r * freeSum K i j u v r := by
  set Z := Q^2*v with hZ
  set f := fun (p : Triple) (r : ℝ × ℝ) => bare K i j v p * (σ r * weightFactor K r u Z p)
    with hf
  have hi (p : Triple) (hp : p ∈ candidates Z) : Integrable (f p) := (hint p hp).const_mul _
  have he (r : ℝ × ℝ) : σ r * freeSum K i j u v r = ∑ p ∈ candidates Z, f p r := by
    rw [freeSum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [hf]; ring
  simp_rw [he]
  refine ⟨integrable_finset_sum _ hi,?_⟩
  rw [integral_finset_sum _ hi]
  unfold genMain sum
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [hf]
  dsimp only
  rw [integral_const_mul,← hsep p hp,bare]
  unfold principalTerm leading
  ring

/-- One Mellin norm is the whole cost of the interchange. -/
theorem gen_cost {σ : ℝ × ℝ → ℂ} (hσ : Integrable σ) (hM : (∫ r, ‖σ r‖) ≤ M)
    (f : ℝ × ℝ → ℂ) (hX : 0 ≤ X) (hf : ∀ r, ‖f r‖ ≤ X) :
    ‖∫ r, σ r * f r‖ ≤ M * X := by
  apply (norm_integral_le_of_norm_le (hσ.norm.mul_const X)
    (Filter.Eventually.of_forall fun r => ?_)).trans
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hM hX
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hf r) (norm_nonneg _)

/-- Arbitrary finite dual sums of the generic main sums. -/
theorem gen_weighted {σ : ℝ × ℝ → ℂ} {W : ℕ → ℕ → Triple → ℂ}
    (i : Period Q χ) (j : Period Q ψ) (hσ : Integrable σ) (hM : (∫ r, ‖σ r‖) ≤ M)
    {ι : Type*} (S : Finset ι) (U V : ι → ℕ)
    (hint : ∀ m ∈ S, ∀ p ∈ candidates (Q^2*V m),
      Integrable (fun r => σ r * weightFactor K r (U m) (Q^2*V m) p))
    (hsep : ∀ m ∈ S, ∀ p ∈ candidates (Q^2*V m),
      W (U m) (V m) p = ∫ r, σ r * weightFactor K r (U m) (Q^2*V m) p)
    (β : ι → ℂ) (hX : 0 ≤ X)
    (hb : ∀ r : ℝ × ℝ, ‖∑ m ∈ S, β m * freeSum K i j (U m) (V m) r‖ ≤ X) :
    ‖∑ m ∈ S, β m * genMain W K i j (U m) (V m)‖ ≤ M * X := by
  have hm (m : ι) (h : m ∈ S) := genMain_split i j (U m) (V m) (hint m h) (hsep m h)
  refine le_trans (le_of_eq (congrArg norm ?_)) (gen_cost hσ hM _ hX hb)
  simp only [Finset.mul_sum]
  have hi (m : ι) (h : m ∈ S) : Integrable (fun r =>
      σ r * (β m * freeSum K i j (U m) (V m) r)) := by
    simp_rw [mul_left_comm _ (β m)]
    exact (hm m h).1.const_mul (β m)
  rw [integral_finset_sum S hi]
  refine Finset.sum_congr rfl fun m h => ?_
  simp_rw [mul_left_comm _ (β m),integral_const_mul,(hm m h).2]

/-- **The transfer.** An estimate for arbitrary bounded coefficients in
the contracted finite sum gives the same estimate, at the cost of the
Mellin mass, for the weighted sum of generic main terms. -/
theorem gen_uniform {σ : ℝ × ℝ → ℂ} {W : ℕ → ℕ → Triple → ℂ} (hk : 1 < log K)
    (i : Period Q χ) (j : Period Q ψ) (hσ : Integrable σ) (hM : (∫ r, ‖σ r‖) ≤ M)
    {ι : Type*} (S : Finset ι) (U V : ι → ℕ)
    (hint : ∀ m ∈ S, ∀ p ∈ candidates (Q^2*V m),
      Integrable (fun r => σ r * weightFactor K r (U m) (Q^2*V m) p))
    (hsep : ∀ m ∈ S, ∀ p ∈ candidates (Q^2*V m),
      W (U m) (V m) p = ∫ r, σ r * weightFactor K r (U m) (Q^2*V m) p)
    (β : ι → ℂ) (hu : ∀ m ∈ S, 0 < U m) (hz : ∀ m ∈ S, ((Q^2*V m:ℕ):ℝ) ≤ K) (hX : 0 ≤ X)
    (hb : ∀ (f g : ℕ → ℕ → ℂ) (γ : ι → ℂ),
      (∀ a b, ‖f a b‖ ≤ 1) → (∀ c d, ‖g c d‖ ≤ 1) → (∀ m ∈ S, ‖γ m‖ ≤ ‖β m‖) →
      ‖∑ m ∈ S, γ m * contract K i j (V m) f g‖ ≤ X) :
    ‖∑ m ∈ S, β m * genMain W K i j (U m) (V m)‖ ≤ M * X := by
  apply gen_weighted i j hσ hM S U V hint hsep β hX
  intro r
  set γ := fun m => β m * insertFactor K r (U m) with hγ
  have hg (m : ι) (h : m ∈ S) : ‖γ m‖ ≤ ‖β m‖ := by
    rw [hγ]
    dsimp only
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (inserted_bound (hu m h) (one_div_pos.mpr (zero_lt_one.trans hk)) _)
  refine le_trans (le_of_eq (congrArg norm ?_))
    (hb (Xfamily K r) (Yfamily K r) γ (fun _ _ => clip_bound _) (fun _ _ => clip_bound _) hg)
  refine Finset.sum_congr rfl fun m h => ?_
  rw [contract_eq hk i j (hu m h) (hz m h) r,hγ,← mul_assoc]

end QuadraticTwists.SaddleMellin
