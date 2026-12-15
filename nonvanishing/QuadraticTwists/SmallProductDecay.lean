import QuadraticTwists.SmallProductGrowth
import QuadraticTwists.VaryEuler

/-! # Theorem 20.3. Absorbing the cost of the mixed walks -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.SmallProduct
open Filter Topology Real Finset TraceError Joint Joint.ShortGaussian

theorem normalize_budget {D E F H L N M Z X Y c r W V : ℝ} {d : ℕ}
    (hd : 0 < D) (he : 0 < E) (hh : 0 < H)
    (hl : 0 < L) (hn : 0 < N) (hm : 0 < M) (hz : 0 ≤ Z)
    (hx : 0 ≤ X) (hc : 0 ≤ c) (hr : 0 ≤ r) (hw : 0 ≤ W) (hv : 0 ≤ V)
    (h₁ : L/N ≤ D*Z) (h₂ : L/M ≤ E*Z) (h₃ : W*V ≤ F*L)
    (h₄ : X ≤ H*L) (h₅ : Y ≤ H*(r*L)) :
    c * ((4*W) * ((1+6^d) * (2 * (V * √(Y*X))))) / (4*N*M) ≤
      (2*(1+6^d)*D*E*F*H) * (c * (Z^2 * √r)) := by
  have hs : √(Y*X) ≤ H*L*√r := by
    refine (sqrt_le_sqrt (mul_le_mul h₅ h₄ hx (by positivity))).trans_eq ?_
    rw [show H*(r*L)*(H*L) = (H*L)^2*r by ring,sqrt_mul (by positivity),
      sqrt_sq (by positivity)]
  calc
    _ ≤ c * ((4*W) * ((1+6^d) * (2 * (V * (H*L*√r))))) / (4*N*M) := by gcongr
    _ = 2*(1+6^d)*c*H*√r * (L/N) * (L/M) * ((W*V)/L) := by field_simp; ring
    _ ≤ 2*(1+6^d)*c*H*√r * (D*Z) * (E*Z) * F := by
      have h₆ := (div_le_iff₀ hl).mpr h₃
      gcongr
    _ = _ := by ring

theorem poly_decay (J : ℕ → Instance) (P : Finset ℕ)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) (E : PrimeEstimates)
    (hp : ∀ p ∈ P, Nat.Prime p) {T : ℕ → Finset ℕ}
    (hT : ∀ k, T k ⊆ sets J P k) (d : ℕ) :
    Tendsto (fun k => Offset.cost (T k) d ^ d *
      ((1+B (K (J k)))^2 * √(rate (K (J k))))) atTop (𝓝 0) := by
  let t := fun k => B (K (J k)) ^ (1/4:ℝ)
  have ht : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp (B_top.comp hw)
  let C := 768*(2+(d:ℝ))
  have hh := (Gaussian.boundary_decay ht (d+2) (b := 1/2) (by norm_num)).const_mul (C^d)
  rw [mul_zero] at hh
  apply squeeze_zero' (Eventually.of_forall fun _ => by unfold Offset.cost; positivity) _ hh
  filter_upwards [hw.eventually ((reciprocal_limit E P hp).eventually_lt_const
    (by norm_num : (1:ℝ)<2)),hw.eventually (B_top.eventually (eventually_gt_atTop 0))]
    with k hk hb
  have he : (t k)^4 = B (K (J k)) := by
    unfold t
    rw [← rpow_mul_natCast hb.le]
    norm_num
  have hu : Offset.cost (T k) d ≤ C*(1+B (K (J k))) := by
    have hs : (∑ p ∈ T k, 1/(p:ℝ)) ≤ ∑ p ∈ sets J P k, 1/(p:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (hT k) fun _ _ _ => by positivity
    unfold ShortGaussian.sets at hs
    unfold Offset.cost C
    nlinarith [(div_lt_iff₀ hb).mp hk, Nat.cast_nonneg (α := ℝ) d]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold Offset.cost; positivity) hu d)
    (by positivity : 0 ≤ (1+B (K (J k)))^2 * √(rate (K (J k))))).trans_eq ?_
  rw [he,mul_pow,pow_add,rate,Real.sqrt_eq_rpow,← Real.exp_mul]
  unfold t
  ring_nf

def ambient (I : Instance) (P : Finset ℕ) (a : ℝ) (R : Pair) : Box :=
  ⟨I,P,K (first R)^a⟩

theorem ambient_fits (I : Instance) (P : Finset ℕ) (a : ℝ) (R : Pair)
    (hI : I.D.q.primeFactors ⊆ P) :
    Fits R (ambient I P a R) (box (first R) P a) (box (second R) P a) := by
  have hf : forbidden I P = P := by rw [forbidden_eq,union_eq_left.mpr hI]
  refine ⟨?_,?_,rfl,rfl,rfl,rfl⟩ <;>
    simp only [Box.support,box,ambient,hf] <;>
    exact sdiff_subset_sdiff (Subset.refl _) subset_union_left

set_option maxHeartbeats 600000 in
theorem decay (I : Instance) (R : ℕ → Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (E : PrimeEstimates) (sw : SW) {A : ℝ} (hA : 0 < A)
    (hk : Tendsto (fun k => K (first (R k))) atTop atTop)
    (hi : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (first (R k)))) atTop (𝓝 0))
    (hj : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (first (R k)))) atTop (𝓝 0))
    (hq : ∀ᶠ k in atTop, ((analyticPair (R k) P hp).ψ.conductor:ℝ) ≤ (log (K (first (R k))))^A)
    (ho : OrderedAtOne) (he : EulerAtOne) {a : ℝ} (ha : 0 < a)
    (T : ℕ → Finset ℕ) (hT : ∀ k, T k ⊆ ShortGaussian.sets (Joint.left R) P k)
    (d : ℕ) :
    Tendsto (fun n =>
      let L := box (first (R n)) P a
      let G := box (second (R n)) P a
      let V := ambient I P a (R n)
      Offset.cost (T n) d ^ d * (|4*Lproduct (R n)| * budget (R n) V (Y (K L.J)) d) /
        (4*L.normalizer*G.normalizer)) atTop (𝓝 0) := by
  obtain ⟨D,hD,h₁⟩ := log_over_normalizer (Joint.left R) P E hp ha hk hi
  obtain ⟨C,hC,h₂⟩ := log_over_normalizer (Joint.right R) P E hp ha hk hj
  obtain ⟨F,_,h₃⟩ := truncated_uniform R P hp E sw hA hk hi hj hq ho he ha
  obtain ⟨H,hH,h₄⟩ := ambient_mass I P E hp ha hk d
  have ht := (poly_decay (Joint.left R) P hk E hp hT d).const_mul (2*(1+6^d)*D*C*F*H)
  rw [mul_zero] at ht
  apply squeeze_zero' _ _ ht
  · filter_upwards with n
    dsimp only
    have hn := (box (first (R n)) P a).normalizer_pos (valid _ _ ha)
    have hm := (box (second (R n)) P a).normalizer_pos (valid _ _ ha)
    have hb := budget_nonneg (R n) (ambient I P a (R n)) (Y (K (first (R n)))) d
    unfold Offset.cost
    positivity
  filter_upwards [h₁,h₂,h₃,h₄,(B_top.comp hk).eventually (eventually_ge_atTop 0)]
    with n hn hm hd hg hb
  let V := ambient I P a (R n)
  let x := K (first (R n))
  have huv := HarmonicBox.in_support V
  have hw := zero_lt_one.trans (weight_gt (first (R n)))
  have hc := density_ge (R n) huv
  have hds : V.support ⊆ primes (x^a) \ P := sdiff_subset_sdiff (Subset.refl _) subset_union_left
  have hd' := (mul_le_mul_of_nonneg_left (density_mono (R n) hds
    (fun p h => (mem_filter.mp (mem_sdiff.mp h).1).2)) (abs_nonneg _)).trans hd
  have hX : 0 ≤ prefixMass V.support V.X := by
    refine sum_nonneg fun m _ => mul_nonneg (mass_pos huv m) ?_
    unfold Squarefree.cut
    split <;> norm_num
  have hy : log (Y x) = rate x * log x := log_rpow hw _
  have hY : layer V.support V.X (V.X/(Y x)^d) ≤ H * (rate x * log x) := by
    rw [← hy]
    exact hg.2
  change 0 ≤ B x at hb
  dsimp only
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  have hcost (S : Finset ℕ) : 0 ≤ Offset.cost S d ^ d := by
    unfold Offset.cost
    positivity
  exact normalize_budget (d:=d) (c:=Offset.cost (T n) d ^ d) (F:=F)
    (Z:=1+B x) (L:=log x) (r:=rate x) (W:=|Lproduct (R n)|)
    (V:=density (R n) V.support) (X:=prefixMass V.support V.X)
    (Y:=layer V.support V.X (V.X/(Y x)^d))
    hD hC hH (log_pos (weight_gt (first (R n))))
    ((box (first (R n)) P a).normalizer_pos (valid _ _ ha))
    ((box (second (R n)) P a).normalizer_pos (valid _ _ ha))
    (add_nonneg zero_le_one hb) hX (hcost _)
    (show 0 ≤ rate x from (exp_pos _).le) (abs_nonneg _) (zero_le_one.trans hc)
    hn hm hd' hg.1 hY

end QuadraticTwists.Arithmetic.Sieve.SmallProduct
