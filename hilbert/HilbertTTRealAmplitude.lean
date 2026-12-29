import HilbertTTDyadicGeometry

/-! §27, v1 lines 6058–6094 and 6175–6183. A direct comparison
M ≤ α + √|zy| avoids a separate large-box threshold. The two local
analytic estimates are inputs. Work with fourth powers to retain the
quarter exponent exactly. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real Finset
set_option maxHeartbeats 1200000

theorem tt_real_geometry (z y U V P H : ℝ)
    (hp : 0 < P) (hh : 1 ≤ H) (ha : 0 < z+y) (hu : z+y ≤ H*P)
    (hz : 0 < U) (hy : 0 < V) (hU : U ≤ |z|) (hV : V ≤ |y|)
    (hl : P ≤ 4*H*max U V) :
    let M := max U V
    let D := max 1 (M/P)
    let ρ := min U V / M
    let A := 2*√|z*y|/(z+y)
    D ≤ 2*H*max 1 A ∧ ρ*D^2 ≤ (2*H^2)^2*A^2 ∧ (1 < A → z*y < 0) := by
  intro M D ρ A
  have hH := zero_lt_one.trans_le hh
  have hm : 0 < M := hz.trans_le (le_max_left _ _)
  have he : A*(z+y) = 2*√|z*y| := div_mul_cancel₀ _ ha.ne'
  have hA : 0 ≤ A := by unfold A; positivity
  have hs : M ≤ z+y + √|z*y| := by
    have hmin : min |z| |y| ≤ √|z*y| := by
      apply Real.le_sqrt_of_sq_le
      rw [abs_mul,sq]
      exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (by positivity) (abs_nonneg _)
    have hz' : |z| ≤ z+y + |y| := by
      have h := abs_sub (z+y) y
      rwa [add_sub_cancel_right,abs_of_pos ha] at h
    have hy' : |y| ≤ z+y + |z| := by
      have h := abs_sub (z+y) z
      rwa [add_sub_cancel_left,abs_of_pos ha] at h
    rcases le_total |z| |y| with h|h
    · rw [min_eq_left h] at hmin
      exact (max_le (hU.trans h) hV).trans (by linarith)
    · rw [min_eq_right h] at hmin
      exact (max_le hU (hV.trans h)).trans (by linarith)
  refine ⟨max_le ?_ ((div_le_iff₀ hp).mpr ?_),?_,?_⟩
  · exact one_le_mul_of_one_le_of_one_le (by linarith) (le_max_left _ _)
  · have h1 := mul_le_mul_of_nonneg_right (le_max_left 1 A) ha.le
    have h2 := mul_le_mul_of_nonneg_right (le_max_right 1 A) ha.le
    have h3 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ max 1 A)
    linarith
  · have hD : D*P ≤ 4*H*M := by
      unfold D
      rw [max_mul_of_nonneg _ _ hp.le,one_mul,div_mul_cancel₀ _ hp.ne']
      exact max_le hl (le_mul_of_one_le_left hm.le (by linarith))
    have he' : ρ*M^2 = U*V := by
      unfold ρ
      rw [sq,← mul_assoc,div_mul_cancel₀ _ hm.ne']
      exact min_mul_max U V
    have hr : 0 ≤ ρ := by unfold ρ; positivity
    have hxy : U*V ≤ |z*y| := by
      rw [abs_mul]
      exact mul_le_mul hU hV hy.le (abs_nonneg _)
    apply le_of_mul_le_mul_right _ (show 0 < P^2 by positivity)
    calc
      _ = ρ*(D*P)^2 := by ring
      _ ≤ ρ*(4*H*M)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by unfold D; positivity) hD 2) hr
      _ = (4*H)^2*(U*V) := by rw [← he']; ring
      _ ≤ (4*H)^2*|z*y| := mul_le_mul_of_nonneg_left hxy (sq_nonneg _)
      _ = (2*H)^2*(A*(z+y))^2 := by rw [he,mul_pow 2 (√|z*y|),Real.sq_sqrt (abs_nonneg _)]; ring
      _ ≤ (2*H)^2*(A*(H*P))^2 := by gcongr
      _ = _ := by ring
  · intro h
    apply lt_of_not_ge
    intro hn
    have hlt := (lt_div_iff₀ ha).mp h
    rw [abs_of_nonneg hn] at hlt
    have hsq := pow_lt_pow_left₀ hlt (by positivity) (by decide : (2:ℕ) ≠ 0)
    nlinarith [Real.sq_sqrt hn,sq_nonneg (z-y)]

theorem tt_real_amplitude (z y U V P H k C : ℝ) (R : ℂ)
    (hp : 0 < P) (hh : 1 ≤ H) (ha : 0 < z+y) (hu : z+y ≤ H*P)
    (hz : 0 < U) (hy : 0 < V) (hU : U ≤ |z|) (hV : V ≤ |y|)
    (hl : P ≤ 4*H*max U V) (hk : 0 < k)
    (base : k * (2*√|z*y|/(z+y)) * ‖R‖^2 ≤ C)
    (ext : z*y < 0 → ∃ θ : ℝ, sinh θ = 2*√|z*y|/(z+y) ∧
      k * sinh θ * ‖R‖^2 * (exp θ)^3 ≤ C) :
    let D := max 1 (max U V/P)
    let ρ := min U V/max U V
    ‖R‖^4*k^2*ρ*D^8 ≤ (2*H^2)^2*(2*H)^6*C^2 := by
  intro D ρ
  let A := 2*√|z*y|/(z+y)
  obtain ⟨hd,hr,hs⟩ := tt_real_geometry z y U V P H hp hh ha hu hz hy hU hV hl
  have hA : 0 ≤ A := by unfold A; positivity
  have hc : k*A*‖R‖^2*(max 1 A)^3 ≤ C := by
    rcases le_or_gt A 1 with h|h
    · rw [max_eq_left h,one_pow,mul_one]; exact base
    obtain ⟨θ,he,hθ⟩ := ext (hs h)
    have he' : A ≤ exp θ := by
      change sinh θ = A at he
      rw [← he,Real.sinh_eq]
      linarith [Real.exp_pos θ,Real.exp_pos (-θ)]
    rw [max_eq_right h.le]
    rw [he] at hθ
    exact le_trans (by gcongr) hθ
  have hD : 0 ≤ D := by unfold D; positivity
  have hr' : ρ*D^2 ≤ (2*H^2)^2*A^2 := hr
  calc
    _ = (ρ*D^2)*D^6*(‖R‖^4*k^2) := by ring
    _ ≤ ((2*H^2)^2*A^2)*(2*H*max 1 A)^6*(‖R‖^4*k^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul hr' (pow_le_pow_left₀ hD hd 6) (by positivity) (by positivity)
    _ = (2*H^2)^2*(2*H)^6*(k*A*‖R‖^2*(max 1 A)^3)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc 2) (by positivity)

theorem tt_real_amplitude_product {ι : Type} [Fintype ι]
    (z y U V k : ι → ℝ) (P H C : ℝ) (R : ι → ℂ)
    (hp : 0 < P) (hh : 1 ≤ H) (ha : ∀ i, 0 < z i+y i) (hu : ∀ i, z i+y i ≤ H*P)
    (hz : ∀ i, 0 < U i) (hy : ∀ i, 0 < V i) (hU : ∀ i, U i ≤ |z i|) (hV : ∀ i, V i ≤ |y i|)
    (hl : ∀ i, P ≤ 4*H*max (U i) (V i)) (hk : ∀ i, 0 < k i)
    (base : ∀ i, k i * (2*√|z i*y i|/(z i+y i)) * ‖R i‖^2 ≤ C)
    (ext : ∀ i, z i*y i < 0 → ∃ θ : ℝ, sinh θ = 2*√|z i*y i|/(z i+y i) ∧
      k i * sinh θ * ‖R i‖^2 * (exp θ)^3 ≤ C) :
    let D := ∏ i, max 1 (max (U i) (V i)/P)
    let ρ := ∏ i, min (U i) (V i)/max (U i) (V i)
    ‖∏ i, R i‖^4*(∏ i, k i)^2*ρ*D^8 ≤ ((2*H^2)^2*(2*H)^6*C^2)^Fintype.card ι := by
  let d := fun i => max 1 (max (U i) (V i)/P)
  let r := fun i => min (U i) (V i)/max (U i) (V i)
  have h : (∏ i, ‖R i‖^4*(k i)^2*r i*(d i)^8) ≤ ∏ _i : ι, (2*H^2)^2*(2*H)^6*C^2 := by
    refine prod_le_prod ?_ (fun i _ => tt_real_amplitude _ _ _ _ P H _ C (R i)
      hp hh (ha i) (hu i) (hz i) (hy i) (hU i) (hV i) (hl i) (hk i) (base i) (ext i))
    intro i _
    have h1 := hz i
    have h2 := hy i
    unfold r d
    positivity
  simp only [prod_mul_distrib,prod_const,card_univ] at h
  simpa only [norm_prod,prod_pow,mul_pow] using h

end QuadraticTwists.Hilbert.Hecke
