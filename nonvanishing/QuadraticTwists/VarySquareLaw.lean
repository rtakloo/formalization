import QuadraticTwists.WindowLaw

/-! # A simultaneous six-limit criterion from local basis tests in §20.3. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VarySquare
open Finset Filter Topology Sieve TraceError Transfer Gaussian Intervals
open scoped Classical

section
variable {n : ℕ → ℕ} {x y ρ v w f : Gaussian.Vector n} {m b : ℝ}

theorem raw_law (h : Gaussian.WickRows x y f m) (hi : AllIntervals x y f m) :
    LawLimit x y f m := by
  refine ⟨?_,hi⟩
  intro S c
  have ht := tendsto_finset_sum S (fun r _ =>
    (h r.1 r.2).const_mul (c r))
  rw [mul_sum]
  apply Tendsto.congr' _ (show Tendsto _ atTop (𝓝 (∑ r ∈ S, m * (c r * (wick r.1 * wick r.2)))) by
    simpa only [mul_left_comm,mul_assoc,mul_comm] using ht)
  filter_upwards with k
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem raw_six (μ : Laws n) (M : MethodOfMoments) (hn : ∀ k i, 0 ≤ ρ k i)
    (h : Gaussian.WickRows x y ρ m)
    (hv : Gaussian.WickRows x y (prod ρ v) m) (hw : Gaussian.WickRows x y (prod ρ w) m)
    (hs : Gaussian.WickRows x y (prod ρ (square v)) b)
    (ht : Gaussian.WickRows x y (prod ρ (square w)) b)
    (hu : Gaussian.WickRows x y (prod ρ (prod v w)) m) :
    SixLimits x y ρ v w m b := by
  have h1 : ∀ k i, 0 ≤ prod ρ (square v) k i :=
    fun k i => mul_nonneg (hn k i) (sq_nonneg _)
  have h2 : ∀ k i, 0 ≤ prod ρ (square w) k i :=
    fun k i => mul_nonneg (hn k i) (sq_nonneg _)
  exact ⟨raw_law h (h.positive μ M hn),
    raw_law hv (hv.signed μ M (h.add hs) (fun k i => add_nonneg (hn k i) (h1 k i))
      (by
        intro k i
        simp only [prod,square,plus,← mul_add]
        linarith only [mul_nonneg (hn k i) (show 0 ≤ v k i + (1 + v k i ^ 2) by nlinarith [sq_nonneg (v k i + 1/2)])])),
    raw_law hw (hw.signed μ M (h.add ht) (fun k i => add_nonneg (hn k i) (h2 k i))
      (by
        intro k i
        simp only [prod,square,plus,← mul_add]
        linarith only [mul_nonneg (hn k i) (show 0 ≤ w k i + (1 + w k i ^ 2) by nlinarith [sq_nonneg (w k i + 1/2)])])),
    raw_law hs (hs.positive μ M h1),raw_law ht (ht.positive μ M h2),
    raw_law hu (hu.signed μ M (hs.add ht) (fun k i => add_nonneg (h1 k i) (h2 k i))
      (by
        intro k i
        simp only [prod,square,plus,← mul_add]
        exact mul_nonneg (hn k i) (by
          nlinarith [sq_nonneg (v k i + w k i),sq_nonneg (v k i),sq_nonneg (w k i)])))⟩

end

variable (J : ℕ → Instance) (P : Finset ℕ)
  (x y : Gaussian.Vector (fun k => (J k).F.d))

def BasisTests (v : Gaussian.Vector (fun k => (J k).F.d)) (b : ℝ) : Prop :=
  ∀ i j r : ℕ, LocalIndex P r → Tendsto (fun k =>
    mean (J k).F (fun t => eigen (J k).F t r * (v k t * mon x y i j k t))) atTop
      (𝓝 (if r = 1 then b * (wick i * wick j) else 0))

theorem product_rows (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hp : ∀ p ∈ P, Nat.Prime p) (hω : ∀ k t, 0 < weight (J k).F t)
    (D : Ramanujan) (G : Cube P → ℝ) (hg : Continuous G)
    {v w : Gaussian.Vector (fun k => (J k).F.d)} {z b c : ℝ}
    (hv : BasisTests J P x y (square v) b) (hw' : BasisTests J P x y (square w) c)
    (hm : BasisTests J P x y (prod v w) z) :
    Gaussian.WickRows x y (prod (Intervals.density P hp D G J) (prod v w)) (z * localMass P G) := by
  intro i j
  have he : LocalIndex P 1 := ⟨one_pos,fun _ hp hd => (hp.not_dvd_one hd).elim⟩
  have hz := hv (i*2) (j*2) 1 he
  have hu := hw' 0 0 1 he
  simp only [eigen_one,one_mul,if_true,mon,square,pow_mul,← mul_pow] at hz
  simp only [eigen_one,one_mul,if_true,mon,square,pow_zero,mul_one] at hu
  have hb := product_bounded J (fun k t => v k t * mon x y i j k t)
    w hω (square_bounded _ _ hz) (square_bounded _ _ hu)
  have hb' : BoundedRow J (fun k t => prod v w k t * mon x y i j k t) := by
    simpa only [prod,mul_right_comm (v _ _) (mon x y i j _ _)] using hb
  have ht := test_continuous J H hw hω hh D P hp _ _ hb' (hm i j) G hg
  rw [mul_right_comm z]
  simpa only [prod,Intervals.density,localMass,mean,mul_assoc] using ht


theorem six_basis (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hp : ∀ p ∈ P, Nat.Prime p) (hω : ∀ k t, 0 < weight (J k).F t)
    (D : Ramanujan) (G : Cube P → ℝ) (hg : Continuous G)
    (hG : ∀ z, 0 ≤ G z) (M : MethodOfMoments)
    {v w : Gaussian.Vector (fun k => (J k).F.d)} {b : ℝ}
    (h : BasisTests J P x y (fun _ _ => 1) 1)
    (hv : BasisTests J P x y v 1) (hw' : BasisTests J P x y w 1)
    (hs : BasisTests J P x y (square v) b) (ht : BasisTests J P x y (square w) b)
    (hu : BasisTests J P x y (prod v w) 1) :
    SixLimits x y (Intervals.density P hp D G J) v w (localMass P G) (b*localMass P G) := by
  let u : Gaussian.Vector (fun k => (J k).F.d) := fun _ _ => 1
  have h₀ : BasisTests J P x y (square u) 1 := by simpa only [BasisTests,square,u,one_pow] using h
  have h₁ : BasisTests J P x y (prod u u) 1 := by simpa only [BasisTests,prod,u,one_mul] using h
  have hv' : BasisTests J P x y (prod v u) 1 := by simpa only [BasisTests,prod,u,mul_one] using hv
  have hw'' : BasisTests J P x y (prod w u) 1 := by simpa only [BasisTests,prod,u,mul_one] using hw'
  have hs' : BasisTests J P x y (prod v v) b := by simpa only [BasisTests,prod,square,sq] using hs
  have ht' : BasisTests J P x y (prod w w) b := by simpa only [BasisTests,prod,square,sq] using ht
  apply raw_six (fun k => uniform (J k).F) M (fun k i => mul_nonneg (hω k i).le (hG _))
  · simpa only [Gaussian.WickRows,prod,u,one_mul,mul_one] using
      product_rows J P x y H hh hw hp hω D G hg h₀ h₀ h₁
  · simpa only [Gaussian.WickRows,prod,u,one_mul,mul_one] using
      product_rows J P x y H hh hw hp hω D G hg hs h₀ hv'
  · simpa only [Gaussian.WickRows,prod,u,one_mul,mul_one] using
      product_rows J P x y H hh hw hp hω D G hg ht h₀ hw''
  · simpa only [Gaussian.WickRows,prod,square,sq] using product_rows J P x y H hh hw hp hω D G hg hs hs hs'
  · simpa only [Gaussian.WickRows,prod,square,sq] using product_rows J P x y H hh hw hp hω D G hg ht ht ht'
  · simpa only [one_mul] using product_rows J P x y H hh hw hp hω D G hg hs ht hu

end QuadraticTwists.Arithmetic.Joint.VarySquare
