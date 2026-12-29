import HilbertTTBoxCost
import HilbertTTRealAbsolute

/-! §27, v1 lines 6175–6206. Keep the two divisor functions and the
calibrated real projectors in the summand. The lattice and weight
bounds are uniform over coefficients of modulus at most one. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation FractionalIdeal MeasureTheory
open scoped Classical nonZeroDivisors ENNReal
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "d" => Fintype.card (InfinitePlace F)
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
set_option maxHeartbeats 2000000

def ttRegularReal (μ : Measure ℝˣ) (h : V → ℕ) (t : F) : ℂ :=
  ∏ v, (∫ p : ℝˣ × ℝˣ, realProjector (2*h v-1) (ttRegularMatrix (a₀ t v) p) ∂μ.prod μ) /
    (∫ y : ℝˣ, realProjector (2*h v-1) !![y.val,0;0,1] ∂μ)

def ttRegularWeighted (S : Set (Ideal (𝓞 F))) (C : Ideal (𝓞 F))
    (μ : Measure ℝˣ) (h : V → ℕ) (T : ℝ) (u : F × F → ℂ) (p : F × F) : ℂ :=
  let τ := fun x : F => ttDivisorAway S (spanSingleton (𝓞 F)⁰ x/(C:J))
  u p * (τ p.1 * τ p.2 * ttRegularReal μ h (-p.1/p.2)) / (T:ℂ)

variable (μ : Measure ℝˣ) [μ.IsHaarMeasure]
    (hm : μ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
include hm

theorem tt_regular_real_line (h : V → ℕ) (hh : ∀ v, 2 ≤ h v) (z y : F)
    (hz : z ≠ 0) (hy : y ≠ 0) (ha : z+y ≠ 0) :
    ttRegularReal μ h (-z/y) = ∏ v, ttLinePair (h v) (a₀ (-z/y) v) := by
  have ht : -z/y ≠ 1 := by
    intro e
    have he := (div_eq_iff hy).mp e
    rw [one_mul] at he
    exact ha (by rw [← he,add_neg_cancel])
  refine prod_congr rfl fun v _ => tt_real_product_integral μ hm (hh v) ?_ ?_
  · exact fun e => ht ((InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v)).injective
      (e.trans (map_one _).symm))
  exact (map_ne_zero (InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v))).mpr
    (div_ne_zero (neg_ne_zero.mpr hz) hy)

theorem tt_regular_box_cost (S : Set (Ideal (𝓞 F))) (C L : Ideal (𝓞 F))
    (hc : C ≠ 0) (hl : L ≠ 0) (H : ℝ) (hH : 1 ≤ H) :
    let I := (1:J)/(L:J)
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
    ∀ (T ε : ℝ) (h : V → ℕ) (U W : V → ℝ) (s : Finset (F × F)) (u : F × F → ℂ),
    1 ≤ T → 0 < ε → (∀ v, 2 ≤ h v) →
    let Y := T^(1/(d:ℝ))
    let D := ttBoxStretch T U W
    let K := ∏ v, 2*(h v:ℝ)
    let A := ((2*H^2)^2*(2*H)^6*(32*Real.pi^2)^2)^d
    let Q := divisorCost F ε * (2^d * (Ideal.absNorm L:ℝ) * (T*D))^ε
    (∀ p ∈ s, p.1 ∈ groupOf I ∧ p.2 ∈ groupOf I ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
      (∀ v, Y/H ≤ a₀ (p.1+p.2) v ∧ a₀ (p.1+p.2) v ≤ H*Y) ∧
      (∀ v, U v ≤ |a₀ p.1 v| ∧ |a₀ p.1 v| < 2*U v) ∧
      (∀ v, W v ≤ |a₀ p.2 v| ∧ |a₀ p.2 v| < 2*W v) ∧
      ‖u p‖ ≤ 1) →
    (∑ p ∈ s, ‖ttRegularWeighted S C μ h T u p‖)^4*K^2*D^2*c^2 ≤ B^4*(Q*Q)^4*A*T^6 := by
  intro I
  obtain ⟨B,c,hB,hc',hb⟩ := tt_shift_box_cost S C L hc hl H hH
  refine ⟨B,c,hB,hc',?_⟩
  intro T ε h U W s u ht he hh Y D K A Q hs
  have ht0 := zero_lt_one.trans_le ht
  have hH0 := zero_lt_one.trans_le hH
  have hY : 0 < Y := by unfold Y; positivity
  have hk : 0 < K := prod_pos fun v _ => mul_pos zero_lt_two
    (Nat.cast_pos.mpr (by have := hh v; omega))
  refine hb T K ε A U W s _ (fun p => ttRegularReal μ h (-p.1/p.2))
    ht hk he (by unfold A; positivity) ?_
  intro p hp
  obtain ⟨hz,hy,hz0,hy0,ha,hu,hw,hU⟩ := hs p hp
  refine ⟨hz,hy,hz0,hy0,ha,hu,hw,?_,?_⟩
  · unfold ttRegularWeighted
    dsimp only
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0,div_mul_cancel₀ _ ht0.ne',
      norm_mul,norm_mul,norm_mul]
    exact mul_le_of_le_one_left (by positivity) hU
  have hne : p.1+p.2 ≠ 0 := by
    intro e
    have hv := (div_pos hY hH0).trans_le (ha (Classical.arbitrary V)).1
    simp [e,arch] at hv
  dsimp only
  rw [tt_regular_real_line μ hm h hh _ _ hz0 hy0 hne]
  exact tt_line_product h hh p.1 p.2 _ _ rfl rfl T H U W ht hH ha hu hw

omit hm in
theorem tt_regular_round (B c A q N : ℝ) (hc : 0 < c) (ha : 0 ≤ A)
    (hq : 0 ≤ q) (hn : 0 ≤ N) :
    ∃ M : ℝ, 0 < M ∧ ∀ X T D Y : ℝ, 0 ≤ X → 0 < T → 0 < Y → Y ≤ D → D ≤ 2*Y →
    let Q := q * (N * (T*D))^(1/64:ℝ)
    X * D^2 * c^2 ≤ B^4*(Q*Q)^4*A*T^6 →
    X * Y^2 ≤ M^4*T^6*(T*Y)^(1/8:ℝ) := by
  let R := q * (N*2)^(1/64:ℝ)
  let M := max 1 (B^4*R^8*A/c^2)
  have hm1 : 1 ≤ M := le_max_left _ _
  refine ⟨M,zero_lt_one.trans_le hm1,?_⟩
  intro X T D Y hx ht hy hd hu Q hb
  have hd0 := hy.trans_le hd
  have he : Q ≤ R * (T*Y)^(1/64:ℝ) := by
    unfold Q R
    rw [mul_assoc,← Real.mul_rpow (by positivity) (by positivity)]
    apply mul_le_mul_of_nonneg_left _ hq
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu ht.le) hn).trans_eq (by ring)
  have he' : (Q*Q)^4 ≤ R^8 * (T*Y)^(1/8:ℝ) := by
    rw [← sq,← pow_mul]
    refine (pow_le_pow_left₀ (show 0 ≤ Q by unfold Q; positivity) he _).trans_eq ?_
    rw [mul_pow,← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hm' : B^4*R^8*A ≤ M^4*c^2 := (div_le_iff₀ (by positivity : 0 < c^2)).mp
    ((le_max_right _ _).trans (le_self_pow₀ hm1 (by decide : 4 ≠ 0)))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < c^2)
  calc
    _ ≤ X * D^2 * c^2 := by gcongr
    _ ≤ B^4*(Q*Q)^4*A*T^6 := hb
    _ ≤ B^4*(R^8 * (T*Y)^(1/8:ℝ))*A*T^6 := by gcongr
    _ = B^4*R^8*A * (T^6*(T*Y)^(1/8:ℝ)) := by ring
    _ ≤ M^4*c^2 * (T^6*(T*Y)^(1/8:ℝ)) := by gcongr
    _ = _ := by ring

theorem tt_regular_dyadic_cost (S : Set (Ideal (𝓞 F))) (C L : Ideal (𝓞 F))
    (hc : C ≠ 0) (hl : L ≠ 0) (H : ℝ) (hH : 1 ≤ H) :
    let I := (1:J)/(L:J)
    ∃ M : ℝ, 0 < M ∧
    ∀ (T : ℝ) (n : ℕ) (h : V → ℕ) (U W : V → ℝ) (s : Finset (F × F)) (u : F × F → ℂ),
    1 ≤ T → (∀ v, 2 ≤ h v) →
    let Y := T^(1/(d:ℝ))
    let D := ttBoxStretch T U W
    let K := ∏ v, 2*(h v:ℝ)
    2^n ≤ D → D ≤ 2*2^n →
    (∀ p ∈ s, p.1 ∈ groupOf I ∧ p.2 ∈ groupOf I ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
      (∀ v, Y/H ≤ a₀ (p.1+p.2) v ∧ a₀ (p.1+p.2) v ≤ H*Y) ∧
      (∀ v, U v ≤ |a₀ p.1 v| ∧ |a₀ p.1 v| < 2*U v) ∧
      (∀ v, W v ≤ |a₀ p.2 v| ∧ |a₀ p.2 v| < 2*W v) ∧
      ‖u p‖ ≤ 1) →
    (∑ p ∈ s, ‖ttRegularWeighted S C μ h T u p‖)^4*K^2*((2:ℝ)^n)^2 ≤ M^4*T^6*(T*2^n)^(1/8:ℝ) := by
  intro I
  obtain ⟨B,c,hB,hc',hb⟩ := tt_regular_box_cost μ hm S C L hc hl H hH
  obtain ⟨M,hM,hR⟩ := tt_regular_round B c (((2*H^2)^2*(2*H)^6*(32*Real.pi^2)^2)^d)
    (divisorCost F (1/64)) (2^d * (Ideal.absNorm L:ℝ)) hc' (by positivity)
    (by unfold divisorCost lossBase; positivity) (by positivity)
  refine ⟨M,hM,?_⟩
  intro T n h U W s u ht hh Y D K hd hu hs
  exact hR _ T D (2^n) (by positivity) (zero_lt_one.trans_le ht) (by positivity) hd hu
    (hb T (1/64) h U W s u ht (by norm_num) hh hs)

end QuadraticTwists.Hilbert.Hecke
