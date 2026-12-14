import QuadraticTwists.DropBound
import QuadraticTwists.SquareTrace
import QuadraticTwists.MixedTrace

/-!
# Constructive truncation of the nonzero Fourier spectrum, §5
The full moduli and dyadic sums are reduced to two finite sums.
Each remaining frequency sum is inside an individual smooth box.
-/
noncomputable section
namespace QuadraticTwists.DoublePoisson.Window
open Arithmetic Sieve Poisson Real Finset Filter Dyadic DyadicTail
open scoped Classical

def κ := 4 * Petersson.B

theorem κ_pos : 0 < κ := mul_pos (by norm_num) Petersson.B_pos

def width (X : ℝ) := (log (1+κ^2)+3*log X)/log 2
def indices (X : ℝ) := Icc (-⌈width X⌉) ⌈width X⌉
def bound (X q v ξ : ℝ) := κ * X^ξ * √(q^2*v)
def moduli (X q v ξ : ℝ) := range ⌈bound X q v ξ⌉₊

def boxes (J : Instance) (Q v : ℕ) (ξ : ℝ) (k : ℕ) :=
  ((indices (K J)) ×ˢ (indices (K J))).filter fun b =>
    ¬Removed J v (K J * Q) ξ (scale b.1) (scale b.2) k

variable {X q w ξ M N d η : ℝ} {Q v : ℕ}

theorem width_pos (hx : 1 ≤ X) : 0 ≤ width X := by
  have hl := log_nonneg hx
  have hk := log_nonneg (show 1 ≤ 1+κ^2 by nlinarith)
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  unfold width
  positivity

theorem count_indices (hx : 1 ≤ X) : ((indices X).card:ℝ) ≤ 2*width X + 3 := by
  have hr := (width_pos hx).trans (Int.le_ceil (width X))
  have hn : 0 ≤ ⌈width X⌉ := by exact_mod_cast hr
  rw [indices,Int.card_Icc,show (⌈width X⌉ + 1 - -⌈width X⌉).toNat =
    2 * (⌈width X⌉).toNat + 1 by omega]
  push_cast
  have he : ((⌈width X⌉.toNat:ℕ):ℝ) = (⌈width X⌉:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
  rw [he]
  linarith [Int.ceil_lt_add_one (width X)]

theorem count_boxes (J : Instance) (Q v : ℕ) (ξ : ℝ) (k : ℕ) :
    ((boxes J Q v ξ k).card:ℝ) ≤ (2*width (K J) + 3)^2 := by
  have ht := card_filter_le ((indices (K J)) ×ˢ (indices (K J))) (fun b =>
    ¬Removed J v (K J * Q) ξ (scale b.1) (scale b.2) k)
  rw [card_product,← sq] at ht
  apply le_trans (Nat.cast_le (α:=ℝ) |>.mpr ht)
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (count_indices (weight_gt J).le) 2

theorem index_mem {m : ℤ} (hx : 1 ≤ X)
    (h₁ : (scale m)⁻¹ ≤ (1+κ^2)*X^3) (h₂ : scale m ≤ X^3) :
    m ∈ indices X := by
  have hh := scale_pos m
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  have he := log_le_log (inv_pos.mpr hh) h₁
  have hf := log_le_log hh h₂
  rw [log_inv,scale,log_zpow,log_mul (by positivity) (by positivity),log_pow] at he
  rw [scale,log_zpow,log_pow] at hf
  push_cast at he hf
  have hw : -(m:ℝ) ≤ width X := by
    rw [width,le_div_iff₀ hp]; linarith
  have hv : (m:ℝ) ≤ width X := by
    rw [width,le_div_iff₀ hp]
    linarith [log_nonneg (show 1 ≤ 1+κ^2 by nlinarith)]
  have h := Int.le_ceil (width X)
  rw [indices,mem_Icc,neg_le]
  constructor
  · exact_mod_cast hw.trans h
  · exact_mod_cast hv.trans h


structure Data (X q w ξ : ℝ) : Prop where
  k : 1 ≤ X
  period : 1 ≤ q
  v : 1 ≤ w
  size : q^2*w ≤ X
  small : ξ ≤ 1/20

theorem Data.q_le (h : Data X q w ξ) : q ≤ X :=
  (le_self_pow₀ h.period (by norm_num : (2:ℕ) ≠ 0)).trans
    ((le_mul_of_one_le_right (sq_nonneg _) h.v).trans h.size)

theorem Data.v_le (h : Data X q w ξ) : w ≤ X :=
  (le_mul_of_one_le_left (by linarith [h.v] : 0 ≤ w) (one_le_pow₀ h.period)).trans h.size

theorem Data.upper (h : Data X q w ξ) : X*q * X^ξ ≤ X^3 := by
  have hk := zero_lt_one.trans_le h.k
  have ht := rpow_le_rpow_of_exponent_le h.k (show ξ ≤ 1 by linarith [h.small])
  rw [Real.rpow_one] at ht
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h.q_le hk.le) ht (by positivity)
    (by positivity)).trans_eq (by ring)

theorem lower_index (h : Data X q w ξ) (hd : 1 ≤ d) (hm : 0 < M) (hn : 0 < N)
    (hN : N ≤ X*q*X^ξ) (hc : d*X < κ * √(w*M*N)) :
    M⁻¹ ≤ (1+κ^2)*X^3 := by
  have hk := zero_lt_one.trans_le h.k
  have hw := zero_lt_one.trans_le h.v
  have ht := (le_mul_of_one_le_left hk.le hd).trans hc.le
  have hs := pow_le_pow_left₀ hk.le ht 2
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ w*M*N)] at hs
  have he := hs.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_right h.v_le hm.le) (hN.trans h.upper)
      hn.le (by positivity)) (sq_nonneg _))
  rw [inv_le_iff_one_le_mul₀ hm]
  apply le_of_mul_le_mul_left _ hk
  calc
    _ = X := by ring
    _ ≤ X^2 := by nlinarith [h.k]
    _ ≤ κ^2 * (X*M*X^3) := he
    _ ≤ _ := by nlinarith [show 0 ≤ M*X^4 by positivity]

theorem modulus (h : Data X q w ξ) (_hm : 0 < M) (hn : 0 < N)
    (hM : M ≤ X*q*X^ξ) (hN : N ≤ X*q*X^ξ) (hc : d*X < κ * √(w*M*N)) :
    d < bound X q w ξ := by
  have hk := zero_lt_one.trans_le h.k
  have hq := zero_lt_one.trans_le h.period
  have hw := zero_lt_one.trans_le h.v
  apply lt_of_mul_lt_mul_right _ hk.le
  apply hc.trans_le
  have hi : w*M*N ≤ (q^2*w)*(X*X^ξ)^2 := by
    rw [mul_assoc w]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hM hN hn.le (by positivity)) hw.le).trans_eq
      (by ring)
  apply (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hi) κ_pos.le).trans_eq
  rw [sqrt_mul (by positivity),sqrt_sq (by positivity),bound]
  ring


variable {J : Instance} {k : ℕ} {b : ℤ × ℤ}

theorem criterion (h : Data (K J) Q v ξ) :
    b ∈ boxes J Q v ξ k ↔ ¬Removed J v (K J*Q) ξ (scale b.1) (scale b.2) k := by
  rw [boxes,mem_filter]
  refine ⟨And.right, fun hb => ⟨?_,hb⟩⟩
  simp only [Removed,not_or,not_le] at hb
  obtain ⟨hm,hn,hc⟩ := hb
  have hp : 1 ≤ (↑(k+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos k
  rw [mem_product]
  refine ⟨index_mem h.k (lower_index h hp (scale_pos _) (scale_pos _) hn.le hc)
    (hm.le.trans h.upper),index_mem h.k (lower_index h hp (scale_pos _) (scale_pos _) hm.le ?_)
      (hn.le.trans h.upper)⟩
  rw [mul_right_comm (v:ℝ)]; exact hc

theorem keep (h : Data (K J) Q v ξ) :
    retained J v (K J*Q) ξ (boxes J Q v ξ) := by
  intro k b hb
  exact of_not_not (mt (criterion h).mpr hb)

theorem modulus_lt (h : Data (K J) Q v ξ) (hb : b ∈ boxes J Q v ξ k) :
    (↑(k+1:ℕ):ℝ) < bound (K J) Q v ξ := by
  have hh := (criterion h).mp hb
  simp only [Removed,not_or,not_le] at hh
  exact modulus h (scale_pos _) (scale_pos _) hh.1.le hh.2.1.le hh.2.2

theorem outside (h : Data (K J) Q v ξ) (hk : k ∉ moduli (K J) Q v ξ) :
    boxes J Q v ξ k = ∅ := by
  ext b
  apply iff_of_false _ (by simp)
  intro hb
  have ht := (modulus_lt h hb).le.trans (Nat.le_ceil _)
  exact hk (mem_range.mpr (by exact_mod_cast ht : k+1 ≤ ⌈bound (K J) Q v ξ⌉₊))


/-- The lower bound for either frequency spacing. The spare exponent
is recorded without shrinking η. -/
theorem spacing (h : Data X q w ξ) (hd : 1 ≤ d) (hm : 0 < M) (hn : 0 < N)
    (hN : N ≤ X*q*X^ξ) (hc : d*X < κ * √(w*M*N))
    (hs : q^2*w ≤ X^(1-η)) :
    d*X^(η-ξ)/κ^2 ≤ M/(d*q) := by
  have hk := zero_lt_one.trans_le h.k
  have hq := zero_lt_one.trans_le h.period
  have hw := zero_lt_one.trans_le h.v
  have hd' := zero_lt_one.trans_le hd
  have hp := κ_pos
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ d*X) hc.le 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ w*M*N)] at ht
  have hu := ht.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hN (by positivity)) (sq_nonneg _))
  have he : X^2 * (X^ξ)⁻¹ / X^(1-η) / X = X^(η-ξ) := by
    rw [← Real.rpow_two,← Real.rpow_neg hk.le,← Real.rpow_add hk,
      ← Real.rpow_sub hk,← Real.rpow_sub_one hk.ne']
    ring_nf
  rw [← he]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hm' := mul_le_mul_of_nonneg_right hs (show 0 ≤ κ^2 * M * X * X^ξ by positivity)
  have ht' := (mul_le_mul_of_nonneg_right hu hq.le)
  nlinarith only [ht',hm']


variable {D E : Primitive}

def full (J L : Instance) (i : Period Q D) (j : Period Q E) (u v : ℕ) : ℂ :=
  ∑' k : ℕ, ∑' b, ∑' z, packet Dyadic.partition J L i j u v (k+1) b z

def finiteSum (J L : Instance) (i : Period Q D) (j : Period Q E) (u v : ℕ) (ξ : ℝ) :=
  ∑ k ∈ moduli (K J) Q v ξ, ∑ b ∈ boxes J Q v ξ k, ∑' z,
    packet Dyadic.partition J L i j u v (k+1) b z

theorem error_bound (J L : Instance) (i : Period Q D) (j : Period Q E) (u v : ℕ)
    (h : Data (K J) Q v ξ) (hs : Summable (lost J L i j u v (boxes J Q v ξ))) :
    ‖full J L i j u v - finiteSum J L i j u v ξ‖ ≤
      ∑' k, ‖lost J L i j u v (boxes J Q v ξ) k‖ := by
  let f := fun k => ∑ b ∈ boxes J Q v ξ k, ∑' z,
    packet Dyadic.partition J L i j u v (k+1) b z
  have hf : HasSum f (finiteSum J L i j u v ξ) := by
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    simp [f,outside h hk]
  have he : full J L i j u v = (∑' k, lost J L i j u v (boxes J Q v ξ) k) +
      finiteSum J L i j u v ξ := by
    apply (hs.hasSum.add hf).congr_fun _ |>.tsum_eq
    intro k
    dsimp only [lost,f]
    rw [sub_add_cancel]
  rw [he,add_sub_cancel_right]
  exact norm_tsum_le_tsum_norm hs.norm

theorem scale_limits (J L : Instance) (i : Period Q D) (j : Period Q E)
    (h : Data (K J) Q v ξ) (he : K L = K J) (h₁ : D.q = J.D.q) (h₂ : E.q = L.D.q) :
    K J * J.D.q ≤ K J * Q ∧ K L * L.D.q ≤ K J * Q ∧ K J * Q ≤ K J ^ 2 := by
  have hk := zero_lt_one.trans (weight_gt J)
  have hi : D.q ≤ Q := Nat.le_of_dvd (qpos i) ⟨i.copies,i.exact_period.trans (Nat.mul_comm _ _)⟩
  have hj : E.q ≤ Q := Nat.le_of_dvd (qpos j) ⟨j.copies,j.exact_period.trans (Nat.mul_comm _ _)⟩
  rw [he,← h₁,← h₂,sq]
  exact ⟨mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) hk.le,
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) hk.le,
    mul_le_mul_of_nonneg_left h.q_le hk.le⟩


/-- Constants precede all weight, character, common period and insertion data.
This is the finite window reduction before the angular transformation. -/
theorem truncate (A : Formula) (H : MellinBounds.Inputs) {R : ℝ}
    (hξ : 0 < ξ) (hsmall : ξ ≤ 1/20) (hR : 0 < R) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J L : Instance, K₀ ≤ K J → K L = K J →
      ∀ (Q : ℕ) (D E : Primitive) (i : Period Q D) (j : Period Q E),
      D.q = J.D.q → E.q = L.D.q →
      (∀ n : ℕ, D.χ n = J.D.value n) → (∀ n : ℕ, E.χ n = L.D.value n) →
      ∀ u v : ℕ, 0 < u → 0 < v → (Q:ℝ)^2*v ≤ K J →
      ‖full J L i j u v - finiteSum J L i j u v ξ‖ ≤ C * K J^(-R) := by
  obtain ⟨C,K₀,hC,h⟩ := DyadicTail.uniform H (half_pos hξ) hR
  refine ⟨2*C,max K₀ 6,by positivity,?_⟩
  intro J L hk he Q D E i j h₁ h₂ hχ hψ u v hu hv hv'
  have hd : Data (K J) Q v ξ := ⟨(weight_gt J).le,by exact_mod_cast qpos i,
    by exact_mod_cast hv,hv',hsmall⟩
  obtain ⟨hk,hk'⟩ := max_le_iff.mp hk
  obtain ⟨ht₁,ht₂,ht₃⟩ := scale_limits J L i j hd he h₁ h₂
  let S := boxes J Q v ξ
  have ht := mul_pos (zero_lt_one.trans (weight_gt J)) (zero_lt_one.trans_le hd.period)
  have hb := h J L hk he u v hu hv hd.v_le (K J*Q) ht₁ ht₂ ht₃ (omitW S)
    (guarded J ht (keep hd)) (fun k => remainder_measurable Dyadic.partition (S k))
  have ha := OffSeries.mixed_absolute J L D E hχ hψ H hk' (hk'.trans_eq he.symm) hu hv
  have ht' := apply_bound J L A H i j hu hv S ha hb.1.1 hb.1.2 hb.2.1 hb.2.2
  exact (error_bound J L i j u v hd ht'.1).trans ht'.2


/-- Geometric inequalities needed to start the stationary-phase argument. -/
def angular (v M N d : ℝ) := 4*π * √(v*M*N) / d

theorem angular_bound (h : Data X q w ξ) (hd : 1 ≤ d) (hm : 0 < M) (hn : 0 < N)
    (hM : M ≤ X*q*X^ξ) (hN : N ≤ X*q*X^ξ)
    (hc : d*X < κ * √(w*M*N)) :
    4*π/κ * X < angular w M N d ∧
      angular w M N d ≤ 4*π * X^(1+ξ) * √(q^2*w) := by
  have hk := zero_lt_one.trans_le h.k
  have hq := zero_lt_one.trans_le h.period
  have hw := zero_lt_one.trans_le h.v
  have hd' := zero_lt_one.trans_le hd
  have hp := κ_pos
  have hπ := pi_pos
  have hi : w*M*N ≤ (q^2*w)*(X*X^ξ)^2 := by
    rw [mul_assoc w]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hM hN hn.le (by positivity)) hw.le).trans_eq
      (by ring)
  unfold angular
  constructor
  · rw [lt_div_iff₀ hd',div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ hp]
    exact (show 4*π*X*d = 4*π*(d*X) by ring).trans_lt
      ((mul_lt_mul_of_pos_left hc (by positivity : 0 < 4*π)).trans_eq (by ring))
  · apply (div_le_self (by positivity) hd).trans
    apply (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hi) (by positivity : 0 ≤ 4*π)).trans_eq
    rw [sqrt_mul (by positivity),sqrt_sq (by positivity),Real.rpow_add hk,Real.rpow_one]
    ring

theorem geometry (h : Data (K J) Q v ξ) (hb : b ∈ boxes J Q v ξ k)
    (hs : (Q:ℝ)^2*v ≤ K J^(1-η)) :
    let M := scale b.1
    let N := scale b.2
    let d := (↑(k+1:ℕ):ℝ)
    let Z := (Q:ℝ)^2*v
    M < K J * Q * K J^ξ ∧ N < K J * Q * K J^ξ ∧
    4*π/κ * K J < angular v M N d ∧ angular v M N d ≤ 4*π * K J^(1+ξ) * √Z ∧
    d*K J^(η-ξ)/κ^2 ≤ min (M/(d*Q)) (N/(d*Q)) := by
  have hh := (criterion h).mp hb
  simp only [Removed,not_or,not_le] at hh
  obtain ⟨hm,hn,hc⟩ := hh
  have hd : (1:ℝ) ≤ (↑(k+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos k
  have ha := angular_bound h hd (scale_pos _) (scale_pos _) hm.le hn.le hc
  refine ⟨hm,hn,ha.1,ha.2,le_min (spacing h hd (scale_pos _) (scale_pos _) hn.le hc hs)
    (spacing h hd (scale_pos _) (scale_pos _) hm.le ?_ hs)⟩
  rw [mul_right_comm (v:ℝ)]; exact hc


theorem scaling (h : Data (K J) Q v ξ) (hb : b ∈ boxes J Q v ξ k)
    (hs : (Q:ℝ)^2*v ≤ K J^(1-η)) (hξ : ξ ≤ η/2) :
    angular v (scale b.1) (scale b.2) (↑(k+1:ℕ):ℝ) ≤ 4*π * K J^(3/2:ℝ) ∧
    K J^(η-ξ)/κ^2 ≤ min (scale b.1) (scale b.2) := by
  obtain ⟨_,_,_,ha,hp⟩ := geometry h hb hs
  have hk := zero_lt_one.trans_le h.k
  have hq := zero_lt_one.trans_le h.period
  constructor
  · refine ha.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hs)
      (by positivity : 0 ≤ K J ^ (1+ξ))).trans
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hk.le,← Real.rpow_add hk]
    exact Real.rpow_le_rpow_of_exponent_le h.k (by linarith)
  · have hd : (1:ℝ) ≤ (↑(k+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos k
    have hdiv := one_le_mul_of_one_le_of_one_le hd h.period
    have hl := div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (by positivity : 0 ≤ K J^(η-ξ)) hd) (sq_nonneg κ)
    exact (hl.trans hp).trans (min_le_min (div_le_self (scale_pos _).le hdiv)
      (div_le_self (scale_pos _).le hdiv))

theorem count_moduli (X q w ξ : ℝ) (hx : 0 < X) :
    ((moduli X q w ξ).card:ℝ) < bound X q w ξ + 1 := by
  rw [moduli,card_range]
  have hp := κ_pos
  exact Nat.ceil_lt_add_one (by unfold bound; positivity)

def square (J : Instance) (u v : ℕ) (ξ : ℝ) : ℂ :=
  finiteSum J J (individual (Transform.datum J)) (individual (Transform.datum J)) u v ξ

def mixed (P : Arithmetic.Pair) (u v : ℕ) (ξ : ℝ) : ℂ :=
  finiteSum (TraceError.left P) (Joint.second P) (MixedTrace.firstPeriod P)
    (MixedTrace.secondPeriod P) u v ξ

theorem square_truncate (A : Formula) (H : MellinBounds.Inputs) {R : ℝ}
    (hξ : 0 < ξ) (hsmall : ξ ≤ 1/20) (hR : 0 < R) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J →
      ∀ u v : ℕ, 0 < u → 0 < v → (J.D.q:ℝ)^2*v ≤ K J →
      ‖Transform.waves Dyadic.partition J u v - square J u v ξ‖ ≤ C * K J^(-R) := by
  obtain ⟨C,K₀,hC,h⟩ := truncate A H hξ hsmall hR
  refine ⟨C,K₀,hC,?_⟩
  intro J hk u v hu hv hs
  unfold square Transform.waves Transform.term Transform.wave
  have h' := h J J hk rfl (Transform.datum J).q (Transform.datum J)
    (Transform.datum J) (individual (Transform.datum J)) (individual (Transform.datum J))
    rfl rfl (Gauss.nat_value J.D) (Gauss.nat_value J.D) u v hu hv hs
  unfold full at h'
  exact h'

theorem mixed_truncate (A : Formula) (H : MellinBounds.Inputs) {R : ℝ}
    (hξ : 0 < ξ) (hsmall : ξ ≤ 1/20) (hR : 0 < R) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ P : Arithmetic.Pair, K₀ ≤ K (TraceError.left P) →
      ∀ u v : ℕ, 0 < u → 0 < v → (MixedTrace.Q P:ℝ)^2*v ≤ K (TraceError.left P) →
      ‖MixedTrace.waves P Dyadic.partition u v - mixed P u v ξ‖ ≤
        C * K (TraceError.left P)^(-R) := by
  obtain ⟨C,K₀,hC,h⟩ := truncate A H hξ hsmall hR
  exact ⟨C,K₀,hC,fun P hk => h (TraceError.left P) (Joint.second P) hk rfl
    (MixedTrace.Q P) (Gauss.data P.D₁) (Gauss.data P.D₂)
    (MixedTrace.firstPeriod P) (MixedTrace.secondPeriod P) rfl rfl
    (Gauss.nat_value _) (Gauss.nat_value _)⟩


def exterior (J : Instance) (f : ℕ → ℕ → ℂ) (r : ℕ) :=
  ∑ u ∈ r.divisors, 4 * (alpha J.D u:ℂ) * OffSeries.outer J * f u (r/u)

theorem summed (J : Instance) {Q r : ℕ} (hQ : 0 < Q)
    (hr : (Q:ℝ)^2*r ≤ K J) {C R : ℝ} (hC : 0 < C)
    (f g : ℕ → ℕ → ℂ)
    (h : ∀ u v : ℕ, 0 < u → 0 < v → (Q:ℝ)^2*v ≤ K J →
      ‖f u v - g u v‖ ≤ C * K J^(-(R+1))) :
    ‖exterior J f r - exterior J g r‖ ≤ 8*π*C * K J^(-R) := by
  have hk := zero_lt_one.trans (weight_gt J)
  have hcard : (r.divisors.card : ℝ) ≤ K J :=
    (Nat.cast_le.mpr (Nat.card_divisors_le_self r)).trans
      ((le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀
        (show (1:ℝ) ≤ Q by exact_mod_cast hQ))).trans hr)
  rw [exterior,exterior,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _u ∈ r.divisors, 8*π*C*K J^(-(R+1)) := by
      apply sum_le_sum
      intro u hu
      have hv := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hu).2)
        (Nat.dvd_of_mem_divisors hu)) (Nat.pos_of_mem_divisors hu)
      have he := h u (r/u) (Nat.pos_of_mem_divisors hu) hv
        ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_le_self r u))
          (sq_nonneg (Q:ℝ))).trans hr)
      rw [← mul_sub,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,OffSeries.outer]
      have ho : ‖2*(π:ℂ)*(-1:ℂ)^J.F.halfWeight‖ = 2*π := by simp [norm_mul,abs_of_pos pi_pos]
      rw [ho]
      have hw := FirstMoment.character J.D u
      apply (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw (norm_nonneg (4:ℂ))) (by positivity)) he
          (norm_nonneg _) (by positivity)).trans_eq
      norm_num
      ring
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 8*π*C*K J^(-(R+1)))).trans_eq
      rw [mul_left_comm,mul_comm (K J) (K J^(-(R+1))),← Real.rpow_add_one hk.ne',show -(R+1)+1 = -R by ring]


theorem square_total (A : Formula) (H : MellinBounds.Inputs) {R : ℝ}
    (hξ : 0 < ξ) (hsmall : ξ ≤ 1/20) (hR : 0 < R) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J →
      ∀ r : ℕ, (J.D.q:ℝ)^2*r ≤ K J →
      ‖Transform.oscillation Dyadic.partition J r -
        exterior J (fun u v => square J u v ξ) r‖ ≤ C * K J^(-R) := by
  obtain ⟨C,K₀,hC,h⟩ := square_truncate A H hξ hsmall (show 0 < R+1 by positivity)
  refine ⟨8*π*C,K₀,by positivity,?_⟩
  intro J hk r hr
  exact summed J J.D.positive hr hC (Transform.waves Dyadic.partition J)
    (fun u v => square J u v ξ) (h J hk)

theorem mixed_total (A : Formula) (H : MellinBounds.Inputs) {R : ℝ}
    (hξ : 0 < ξ) (hsmall : ξ ≤ 1/20) (hR : 0 < R) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ P : Arithmetic.Pair, K₀ ≤ K (TraceError.left P) →
      ∀ r : ℕ, (MixedTrace.Q P:ℝ)^2*r ≤ K (TraceError.left P) →
      ‖MixedTrace.oscillation P Dyadic.partition r -
        exterior (TraceError.left P) (fun u v => mixed P u v ξ) r‖ ≤
        C * K (TraceError.left P)^(-R) := by
  obtain ⟨C,K₀,hC,h⟩ := mixed_truncate A H hξ hsmall (show 0 < R+1 by positivity)
  refine ⟨8*π*C,K₀,by positivity,?_⟩
  intro P hk r hr
  exact summed (TraceError.left P) (qpos (MixedTrace.firstPeriod P)) hr hC
    (MixedTrace.waves P Dyadic.partition) (fun u v => mixed P u v ξ) (h P hk)

/-- With the exterior factors and the main term included, the reduction
retains an arbitrary saving for every inserted index in range. -/
theorem moment (H : SquareTrace.External) {R : ℝ}
    (hξ : 0 < ξ) (hsmall : ξ ≤ 1/20) (hR : 0 < R) (hη : 0 < η) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → sign J.F J.D = 1 →
      ∀ r : ℕ, 0 < r → (J.D.q:ℝ)^2*r ≤ K J^(1-η) →
      ‖SquareTrace.moment J r - SquareTrace.main J r -
        exterior J (fun u v => square J u v ξ) r‖ ≤ C * K J^(-R) := by
  obtain ⟨C,K₁,hC,h⟩ := SquareTrace.uniform hη hR H
  obtain ⟨D,K₂,hD,g⟩ := square_total H.poisson H.first.contour hξ hsmall hR
  refine ⟨C+D,max K₁ K₂,by positivity,?_⟩
  intro J hk hs r hr ht
  have hl : (r:ℝ) ≤ K J^(1-η) := (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (one_le_pow₀ (show 1 ≤ (J.D.q:ℝ) by exact_mod_cast J.D.positive))).trans ht
  have hu := ht.trans ((Real.rpow_le_rpow_of_exponent_le (weight_gt J).le
    (show 1-η ≤ 1 by linarith)).trans_eq (Real.rpow_one _))
  rw [add_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (SquareTrace.nonzero J r) _).trans
  exact add_le_add (h J ((le_max_left _ _).trans hk) hs r hr hl)
    (g J ((le_max_right _ _).trans hk) r hu)



/-- A square containing every frequency pair of height at most R.
The radius includes the gain in the spacing at modulus d. -/
def modes (X d η ξ R : ℝ) :=
  let N := ⌈κ^2 * R / (2*π * d * X^(η-ξ))⌉
  Icc (-N) N ×ˢ Icc (-N) N

theorem index_mode (hx : 0 < X) (hd : 0 < d) {s R : ℝ}
    (hs : d*X^(η-ξ)/κ^2 ≤ s) {a : ℤ} (ha : 2*π*|(a:ℝ)| * s ≤ R) :
    a ∈ Icc (-⌈κ^2 * R / (2*π * d * X^(η-ξ))⌉) ⌈κ^2 * R / (2*π * d * X^(η-ξ))⌉ := by
  have hp := κ_pos
  have hi := (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*π*|(a:ℝ)|)).trans ha
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hi
  have he : |(a:ℝ)| ≤ κ^2 * R / (2*π * d * X^(η-ξ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [mem_Icc]
  exact_mod_cast abs_le.mp (he.trans (Int.le_ceil _))

theorem modes_cover (h : Data (K J) Q v ξ) (hb : b ∈ boxes J Q v ξ k)
    (hs : (Q:ℝ)^2*v ≤ K J^(1-η)) (z : ℤ × ℤ) (R : ℝ)
    (ha : 2*π * |(z.1:ℝ)| * (scale b.1 / ((↑(k+1:ℕ):ℝ)*Q)) ≤ R)
    (hb' : 2*π * |(z.2:ℝ)| * (scale b.2 / ((↑(k+1:ℕ):ℝ)*Q)) ≤ R) :
    z ∈ modes (K J) (↑(k+1:ℕ):ℝ) η ξ R := by
  obtain ⟨_,_,_,_,hp⟩ := geometry h hb hs
  have hx := zero_lt_one.trans_le h.k
  have hd : 0 < (↑(k+1:ℕ):ℝ) := by positivity
  exact mem_product.mpr ⟨index_mode hx hd (hp.trans (min_le_left _ _)) ha,
    index_mode hx hd (hp.trans (min_le_right _ _)) hb'⟩


theorem count_modes {R : ℝ} (hx : 0 < X) (hd : 0 < d) (hr : 0 ≤ R) :
    ((modes X d η ξ R).card:ℝ) ≤ (2 * (κ^2 * R / (2*π * d * X^(η-ξ))) + 3)^2 := by
  let y := κ^2 * R / (2*π * d * X^(η-ξ))
  have hy : 0 ≤ y := by unfold y; positivity
  have hN : 0 ≤ ⌈y⌉ := by exact_mod_cast hy.trans (Int.le_ceil y)
  have h : ((Icc (-⌈y⌉) ⌈y⌉).card:ℝ) ≤ 2*y+3 := by
    rw [Int.card_Icc,show (⌈y⌉ + 1 - -⌈y⌉).toNat = 2*⌈y⌉.toNat+1 by omega]
    push_cast
    rw [show ((⌈y⌉.toNat:ℕ):ℝ) = (⌈y⌉:ℝ) by exact_mod_cast Int.toNat_of_nonneg hN]
    linarith [Int.ceil_lt_add_one y]
  dsimp only [modes]
  rw [card_product,← sq,Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h 2

end QuadraticTwists.DoublePoisson.Window
