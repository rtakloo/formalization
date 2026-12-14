import QuadraticTwists.Original

/-! # Uniform truncation before double Poisson summation, §5
We sum over moduli first, which cancels the singular factor 1/√(xy).
The same separable envelope controls the lattice and the full quadrant.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.DyadicTail
open Real Finset Filter Topology MeasureTheory Sieve Petersson Complement
open scoped Classical

def profile (T x : ℝ) := 1 / (1+x/T)^2
def primitive (T x : ℝ) := -T^2/(T+x)
def radial (T : ℝ) := (Set.Ioi (0:ℝ)).indicator (profile T)
def product (T : ℝ) (p : ℝ × ℝ) := radial T p.1 * radial T p.2

variable {T x y : ℝ}
theorem radial_nonneg (T x : ℝ) : 0 ≤ radial T x := by
  apply Set.indicator_nonneg
  intro _ _
  unfold profile
  positivity

theorem primitive_diff (h : 0 < T) (x : ℝ) (hx : x ∈ Set.Ici (0:ℝ)) :
    HasDerivAt (primitive T) (profile T x) x := by
  have ht : 0 < T+x := add_pos_of_pos_of_nonneg h hx
  unfold primitive profile
  convert (hasDerivAt_const x (-(T^2))).div ((hasDerivAt_id' x).const_add T) ht.ne' using 1
  field_simp

theorem primitive_limit (T : ℝ) : Tendsto (primitive T) atTop (𝓝 0) := by
  have hl : Tendsto (fun x : ℝ => T+x) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (b-T)] with x hx
    linarith
  simpa only [zero_mul,mul_zero,primitive,div_eq_mul_inv] using
    hl.inv_tendsto_atTop.const_mul (-(T^2))

theorem profile_nonneg (T x : ℝ) (_ : x ∈ Set.Ioi (0:ℝ)) : 0 ≤ profile T x :=
  by unfold profile; positivity

theorem radial_integrable (ht : 0 < T) : Integrable (radial T) :=
  (integrableOn_Ioi_deriv_of_nonneg' (primitive_diff ht) (profile_nonneg T)
    (primitive_limit T)).integrable_indicator measurableSet_Ioi

theorem radial_integral (ht : 0 < T) : (∫ x, radial T x) = T := by
  rw [radial,integral_indicator measurableSet_Ioi,
    integral_Ioi_of_hasDerivAt_of_nonneg' (primitive_diff ht) (profile_nonneg T)
      (primitive_limit T),primitive,add_zero]
  field_simp
  ring

theorem product_integrable (ht : 0 < T) : Integrable (product T) := by
  rw [Measure.volume_eq_prod]
  exact (radial_integrable ht).mul_prod (radial_integrable ht)

theorem product_integral (ht : 0 < T) : (∫ x, product T x) = T^2 := by
  rw [Measure.volume_eq_prod]
  unfold product
  rw [integral_prod_mul,radial_integral ht,sq]


theorem profile_telescope (ht : 0 < T) (n : ℕ) :
    radial T (↑(n+1:ℕ)) ≤ primitive T (↑(n+1:ℕ)) - primitive T n := by
  rw [radial,Set.indicator_of_mem (show (↑(n+1:ℕ):ℝ) ∈ Set.Ioi 0 by simp; positivity)]
  unfold primitive profile
  push_cast
  have h : 0 < T+n := by positivity
  have h' : 0 < T+(n+1) := by positivity
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg T) (show 0 ≤ T + (n+1) by positivity)]

theorem profile_sum (ht : 0 < T) (N : ℕ) : ∑ m ∈ range N, radial T m ≤ T := by
  cases N with
  | zero => simpa using ht.le
  | succ N =>
    rw [sum_range_succ',Nat.cast_zero,show radial T 0 = 0 by simp [radial],add_zero]
    refine (sum_le_sum (fun n _ => profile_telescope ht n)).trans ?_
    rw [sum_range_sub (fun n : ℕ => primitive T n) N]
    have h : primitive T N ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    rw [Nat.cast_zero,show primitive T 0 = -T by unfold primitive; rw [add_zero]; field_simp; ring]
    linarith

set_option maxHeartbeats 600000 in
theorem product_sum (ht : 0 < T) :
    Summable (fun p : ℕ × ℕ => product T (p.1,p.2)) ∧
    (∑' p : ℕ × ℕ, product T (p.1,p.2)) ≤ T^2 := by
  have hn : 0 ≤ fun n : ℕ => radial T n := fun _ => radial_nonneg _ _
  have hs : Summable (fun n : ℕ => radial T n) :=
    summable_of_sum_range_le (fun n => hn n) (profile_sum ht)
  have hp : Summable (fun p : ℕ × ℕ => product T (p.1,p.2)) :=
    hs.mul_of_nonneg hs hn hn
  refine ⟨hp,?_⟩
  rw [hp.tsum_prod]
  change (∑' m : ℕ, ∑' n : ℕ, radial T m * radial T n) ≤ _
  have hs' : (∑' m : ℕ, ∑' n : ℕ, radial T m * radial T n) =
      ∑' m : ℕ, radial T m * (∑' n : ℕ, radial T n) :=
    tsum_congr fun m => tsum_mul_left
  rw [hs',tsum_mul_right,← sq]
  exact pow_le_pow_left₀ (tsum_nonneg (fun n : ℕ => radial_nonneg T n))
    (hs.tsum_le_of_sum_range_le (profile_sum ht)) 2


def heightR (J : Instance) (v : ℕ) (x y : ℝ) := B * √(v*x*y) / K J

theorem heightR_pos (J : Instance) {v : ℕ} (hv : 0 < v) (hx : 0 < x) (hy : 0 < y) :
    0 < heightR J v x y := by
  have hk := zero_lt_one.trans (weight_gt J)
  have hb := B_pos
  unfold heightR
  positivity

theorem bessel_radial (J : Instance) (hk : 4 ≤ K J) {v : ℕ} (hv : 0 < v)
    (hx : 0 < x) (hy : 0 < y) (k : ℕ) :
    |bessel (order J) (4*π*√(v*x*y)/((k+1:ℕ):ℝ))| ≤
    (heightR J v x y / ((k+1:ℕ):ℝ))^order J := by
  apply (bessel_power _ _ (by positivity)).trans
  apply (power_scale (order_eq J) (by linarith) (by positivity)).trans_eq
  unfold heightR B
  congr 1
  ring


theorem exponential (R : ℝ) : ∀ᶠ k : ℝ in atTop,
    (1/2:ℝ)^(k-3) ≤ k^(-R) := by
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero R (log 2)
    (Real.log_pos (by norm_num : (1:ℝ)<2))).mul_const (exp (log 2 * 3))
  rw [zero_mul] at he
  filter_upwards [he.eventually_lt_const zero_lt_one,eventually_gt_atTop 0] with k hk hk'
  rw [Real.rpow_neg hk'.le,← one_div,le_div_iff₀ (by positivity),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<1/2),one_div,log_inv,
    show -(log 2) * (k-3) = -(log 2)*k + log 2*3 by ring,Real.exp_add]
  linarith

def damping (J : Instance) (h : ℝ) (k : ℕ) :=
  if 2*h ≤ (↑(k+1:ℕ):ℝ) then (1/2:ℝ)^(order J - 2) else 1

theorem radial_modulus (J : Instance) (hk : 4 ≤ K J) {v : ℕ} (hv : 0 < v)
    (hx : 0 < x) (hy : 0 < y) (k : ℕ) :
    |bessel (order J) (4*π*√(v*x*y)/((k+1:ℕ):ℝ))| ≤
      damping J (heightR J v x y) k * Petersson.diff (heightR J v x y) k := by
  have hh := heightR_pos J hv hx hy
  have hh' : 0 < (↑(k+1:ℕ):ℝ) := by positivity
  unfold damping
  split
  next h =>
    apply (bessel_radial J hk hv hx hy k).trans
    have hl : heightR J v x y / ↑(k+1:ℕ) ≤ 1/2 :=
      (div_le_iff₀ hh').mpr (by linarith)
    have he := pow_le_pow_left₀ (by positivity) hl (order J - 2)
    exact (show _ ≤ _ from by
      conv_lhs => rhs; rw [← Nat.sub_add_cancel (order_ge hk)]
      rw [pow_add]
      exact mul_le_mul he (majorize_high hh (by linarith)) (by positivity) (by positivity))
  next =>
    rw [one_mul]
    rcases le_total (↑(k+1:ℕ):ℝ) (heightR J v x y) with h|h
    · exact (bessel_unit _ _).trans (majorize_low hh h)
    apply (bessel_radial J hk hv hx hy k).trans
    exact (pow_le_pow_of_le_one (by positivity) ((div_le_one hh').mpr h) (order_ge hk)).trans
      (majorize_high hh h)


variable {C R ξ : ℝ}

def Decay (J : Instance) (C M : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → |Vr J x| ≤ C * (1+x/(K J*J.D.q))^(-(M+2))

theorem envelope (J : Instance) (hu : 1 ≤ y) (hx : 0 < x)
    (hT : K J*J.D.q ≤ T) (hC : 0 ≤ C) {M : ℝ} (hm : 0 < M) (h : Decay J C M) :
    |Vr J (y*x)| ≤ C * radial T x * (1+x/T)^(-M) := by
  have hk := zero_lt_one.trans (weight_gt J)
  have hq := J.D.positive
  have ht : 0 < K J*J.D.q := by positivity
  have ht' := ht.trans_le hT
  have hu' := zero_lt_one.trans_le hu
  have hx' : x / T ≤ y*x/(K J*J.D.q) := (div_le_div_of_nonneg_left hx.le ht hT).trans
    (div_le_div_of_nonneg_right (le_mul_of_one_le_left hx.le hu) ht.le)
  apply (h _ (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (by positivity : 0 < 1+x/T) (add_le_add_left hx' 1) (by linarith : -(M+2) ≤ 0)) hC).trans_eq
  rw [show -(M+2) = -(2:ℝ) + -M by ring,Real.rpow_add (by positivity),
    Real.rpow_neg (by positivity : 0 ≤ 1+x/T),Real.rpow_two,radial,
    Set.indicator_of_mem (show x ∈ Set.Ioi 0 from hx),profile,one_div,mul_assoc]

def Discard (J : Instance) (v : ℕ) (T ξ x y : ℝ) (k : ℕ) :=
  K J^ξ ≤ 1+x/T ∨ K J^ξ ≤ 1+y/T ∨ 2 * heightR J v x y ≤ (↑(k+1:ℕ):ℝ)


theorem discard_gain (J : Instance) (v : ℕ) (hk : 4 ≤ K J)
    (hx : 0 < x) (hy : 0 < y) (ht : 0 < T) (hR : 0 < R) (hξ : 0 < ξ)
    (hex : (1/2:ℝ)^(K J-3) ≤ K J^(-R)) (k : ℕ) (hd : Discard J v T ξ x y k) :
    (1+x/T)^(-(R/ξ)) * (1+y/T)^(-(R/ξ)) * damping J (heightR J v x y) k ≤ K J^(-R) := by
  have hp : 0 < K J := by linarith
  have hM : 0 < R/ξ := by positivity
  have d₁ : damping J (heightR J v x y) k ≤ 1 := by
    unfold damping
    split
    · exact pow_le_one₀ (by norm_num) (by norm_num)
    · exact le_rfl
  have h1 {x : ℝ} (h : 0 < x) : (1+x/T)^(-(R/ξ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by linarith)
  have h2 {x : ℝ} (h : K J^ξ ≤ 1+x/T) : (1+x/T)^(-(R/ξ)) ≤ K J^(-R) := by
    apply (Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith : -(R/ξ) ≤ 0)).trans_eq
    rw [← Real.rpow_mul hp.le, show ξ * -(R/ξ) = -R by field_simp; ring]
  rcases hd with h|h|h
  · exact (mul_le_of_le_one_right (by positivity) d₁).trans
      ((mul_le_of_le_one_right (by positivity) (h1 hy)).trans (h2 h))
  · exact (mul_le_of_le_one_right (by positivity) d₁).trans
      ((mul_le_of_le_one_left (by positivity) (h1 hx)).trans (h2 h))
  · rw [damping,if_pos h]
    apply (mul_le_of_le_one_left (by positivity) (mul_le_one₀ (h1 hx) (by positivity) (h1 hy))).trans
    have e : (↑(order J - 2):ℝ) = K J-3 := by
      rw [Nat.cast_sub (order_ge hk)]
      push_cast
      linarith [order_eq J]
    rw [← Real.rpow_natCast,e]
    exact hex


structure Data (J L : Instance) (u v : ℕ) (T ξ R C : ℝ) : Prop where
  eq : K L = K J
  k : 4 ≤ K J
  u_pos : 0 < u
  v_pos : 0 < v
  v_le : (v:ℝ) ≤ K J
  xscale : K J * J.D.q ≤ T
  yscale : K L * L.D.q ≤ T
  maxscale : T ≤ K J^2
  cost : 0 < C
  exponent : 0 < ξ
  saving : 0 < R
  power : (1/2:ℝ)^(K J-3) ≤ K J^(-R)
  left : Decay J C (R/ξ)
  right : Decay L C (R/ξ)

variable {J L : Instance} {u v : ℕ}

theorem Data.pos (d : Data J L u v T ξ R C) : 0 < T :=
  lt_of_lt_of_le (mul_pos (zero_lt_one.trans (weight_gt _)) (Nat.cast_pos.mpr J.D.positive)) d.xscale

theorem entry (d : Data J L u v T ξ R C) (hx : 0 < x) (hy : 0 < y)
    (k : ℕ) (hd : Discard J v T ξ x y k) :
    ‖Kernel.F J L u v (k+1) (x,y)‖ ≤
      (C^2 * product T (x,y) * K J^(-R) / √(x*y)) * Petersson.diff (heightR J v x y) k := by
  have hm := div_pos d.saving d.exponent
  have h₁ := envelope J (show 1 ≤ (u:ℝ) by exact_mod_cast d.u_pos) hx d.xscale d.cost.le hm d.left
  have h₂ := envelope L le_rfl hy d.yscale d.cost.le hm d.right
  rw [one_mul] at h₂
  have h₃ := radial_modulus J d.k d.v_pos hx hy k
  rw [Kernel.F,if_pos ⟨hx,hy⟩,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _),abs_mul]
  have hs := Real.sqrt_nonneg (x*y)
  have h₄ := mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
  apply (mul_le_mul (div_le_div_of_nonneg_right h₄ hs) h₃ (abs_nonneg _)
    (div_nonneg ((by positivity : 0 ≤ |Vr J (u*x)| * |Vr L y|).trans h₄) hs)).trans
  have hg := discard_gain J v d.k hx hy d.pos d.saving d.exponent d.power k hd
  have hn : 0 ≤ product T (x,y) := mul_nonneg (radial_nonneg _ _) (radial_nonneg _ _)
  have hn' : 0 ≤ Petersson.diff (heightR J v x y) k := by
    have hh := heightR_pos J d.v_pos hx hy
    rw [Petersson.diff_eq hh]
    positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg (mul_nonneg (sq_nonneg _) hn)) hs) hn')
  simp only [product]
  exact le_of_eq (by ring)


def Guard (J : Instance) (v : ℕ) (T ξ : ℝ) (w : ℕ → ℝ × ℝ → ℂ) : Prop :=
  ∀ k p, ‖w k p‖ ≤ 1 ∧
    (0 < p.1 → 0 < p.2 → w k p ≠ 0 → Discard J v T ξ p.1 p.2 k)

def dropped (J L : Instance) (u v : ℕ) (w : ℕ → ℝ × ℝ → ℂ) (k : ℕ) (p : ℝ × ℝ) : ℝ :=
  ‖w k p * Kernel.F J L u v (k+1) p‖

def budget (J : Instance) (C R : ℝ) := 4 * B * C^2 * K J^(-R)

theorem budget_pos (J : Instance) (C R : ℝ) : 0 ≤ budget J C R := by
  have hk := zero_lt_one.trans (weight_gt J)
  have hb := B_pos
  unfold budget
  positivity

variable {w : ℕ → ℝ × ℝ → ℂ}

theorem section_bound (d : Data J L u v T ξ R C) (hw : Guard J v T ξ w)
    (p : ℝ × ℝ) (N : ℕ) :
    (∑ k ∈ range N, dropped J L u v w k p) ≤ budget J C R * product T p := by
  have hn : 0 ≤ product T p := mul_nonneg (radial_nonneg _ _) (radial_nonneg _ _)
  by_cases h : 0 < p.1 ∧ 0 < p.2
  · let h₀ := heightR J v p.1 p.2
    have hh : 0 < h₀ := heightR_pos J d.v_pos h.1 h.2
    let a := C^2 * product T p * K J^(-R) / √(p.1*p.2)
    have hk := zero_lt_one.trans (weight_gt J)
    have ha : 0 ≤ a := by unfold a; positivity
    calc
      _ ≤ ∑ k ∈ range N, a * Petersson.diff h₀ k := by
        refine sum_le_sum fun k _ => ?_
        by_cases hzero : w k p = 0
        · rw [dropped,hzero,zero_mul,norm_zero,Petersson.diff_eq hh]
          positivity
        rw [dropped,norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hw k p).1).trans
          (entry d h.1 h.2 k ((hw k p).2 h.1 h.2 hzero))
      _ = a * (potential h₀ 0 - potential h₀ N) := by
        rw [← Finset.mul_sum]
        exact congrArg _ (sum_range_sub' (potential h₀) N)
      _ ≤ a * (4*h₀) := by
        rw [show potential h₀ 0 = 4*h₀ by
          simp only [potential,Nat.cast_zero,add_zero]; field_simp; ring]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (by unfold potential; positivity)) ha
      _ = budget J C R * product T p * (√(v:ℝ)/K J) := by
        have hp : 0 < √(p.1*p.2) := Real.sqrt_pos.mpr (mul_pos h.1 h.2)
        unfold a h₀ heightR budget
        rw [mul_assoc (v:ℝ), Real.sqrt_mul (Nat.cast_nonneg _)]
        field_simp
        ring
      _ ≤ _ := by
        have h₁ : √(v:ℝ) ≤ K J :=
          Real.sqrt_le_iff.mpr ⟨hk.le,d.v_le.trans (le_self_pow₀ (weight_gt J).le (by decide))⟩
        exact mul_le_of_le_one_right (mul_nonneg (budget_pos _ _ _) hn) ((div_le_one hk).mpr h₁)
  · simpa [dropped,Kernel.F,h] using mul_nonneg (budget_pos J C R) hn


theorem discarded (d : Data J L u v T ξ R C) (hw : Guard J v T ξ w)
    (p : ℝ × ℝ) : Summable (fun k => dropped J L u v w k p) ∧
    (∑' k, dropped J L u v w k p) ≤ budget J C R * product T p := by
  have h := section_bound d hw p
  have hs := summable_of_sum_range_le (fun k => norm_nonneg _) h
  exact ⟨hs,hs.tsum_le_of_sum_range_le h⟩

theorem array (f : ℕ → (ℕ × ℕ) → ℝ) {B : ℝ} (hB : 0 ≤ B) (ht : 0 < T)
    (hn : ∀ k p, 0 ≤ f k p)
    (h : ∀ p : ℕ × ℕ, Summable (fun k => f k p) ∧
      (∑' k, f k p) ≤ B * product T (p.1,p.2)) :
    Summable (fun z : ℕ × ℕ × ℕ => f z.1 z.2) ∧
    (∑' k : ℕ, ∑' z : ℕ × ℕ, f k z) ≤ B * T^2 := by
  let g := fun z : (ℕ × ℕ) × ℕ => f z.2 z.1
  have hpr := (product_sum ht).1.mul_left B
  have hs : Summable (fun p : ℕ × ℕ => ∑' k, f k p) :=
    Summable.of_nonneg_of_le (fun p => tsum_nonneg fun k => hn k p)
      (fun p => (h p).2) hpr
  have hg : Summable g := (summable_prod_of_nonneg (f := g) (fun z => hn z.2 z.1)).mpr
    ⟨fun p => (h p).1,hs⟩
  have hf : Summable (Function.uncurry f) := hg.prod_symm
  refine ⟨hf,?_⟩
  rw [← hf.tsum_comm]
  apply (hs.tsum_le_tsum (fun p => (h p).2) hpr).trans
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (product_sum ht).2 hB

theorem lattice (d : Data J L u v T ξ R C) (hw : Guard J v T ξ w) :
    Summable (fun z : ℕ × ℕ × ℕ => dropped J L u v w z.1 (z.2.1,z.2.2)) ∧
    (∑' k : ℕ, ∑' z : ℕ × ℕ, dropped J L u v w k (z.1,z.2)) ≤ budget J C R * T^2 := by
  exact array (fun k p => dropped J L u v w k (p.1,p.2)) (budget_pos _ _ _) d.pos
    (fun k p => norm_nonneg _) (fun p => discarded d hw (p.1,p.2))

theorem quadrant (H : MellinBounds.Inputs) (d : Data J L u v T ξ R C)
    (hw : Guard J v T ξ w) (hw' : ∀ k, Measurable (w k)) :
    Summable (fun k => ∫ p, dropped J L u v w k p) ∧
    (∑' k, ∫ p, dropped J L u v w k p) ≤ budget J C R * T^2 := by
  have hi (k : ℕ) : Integrable (dropped J L u v w k) := by
    apply (Kernel.integrable J L d.u_pos d.v_pos (k+1) H).norm.mono'
      (((hw' k).mul (Kernel.measurable J L d.u_pos d.v_pos (k+1))).norm.aestronglyMeasurable)
    refine Eventually.of_forall fun p => ?_
    simp only [dropped,norm_norm,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw k p).1
  have h (N : ℕ) : (∑ k ∈ range N, ∫ p, dropped J L u v w k p) ≤
      budget J C R * T^2 := by
    rw [← integral_finset_sum (range N) (fun k _ => hi k),← product_integral d.pos,
      ← integral_const_mul]
    exact integral_mono (integrable_finset_sum _ (fun k _ => hi k))
      ((product_integrable d.pos).const_mul _) (fun p => section_bound d hw p N)
  have hs := summable_of_sum_range_le (fun k => integral_nonneg (fun _ => norm_nonneg _)) h
  exact ⟨hs,hs.tsum_le_of_sum_range_le h⟩


theorem budget_le (d : Data J L u v T ξ R C) :
    budget J C R * T^2 ≤ (4*B*C^2) * K J ^ (4-R) := by
  have h := d.maxscale
  have hp := d.pos
  have hk := zero_lt_one.trans (weight_gt J)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h 2) (budget_pos J C R)).trans_eq
  rw [budget,mul_assoc (4*B*C^2),← pow_mul,show (2:ℕ)*2 = 4 by decide,← Real.rpow_natCast (K J) 4,
    ← Real.rpow_add hk]
  push_cast
  ring_nf

theorem setup (H : MellinBounds.Inputs) {ξ A : ℝ} (hξ : 0 < ξ) (hA : 0 < A) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J L : Instance, K₀ ≤ K J → K L = K J →
      ∀ u v : ℕ, 0 < u → 0 < v → (v:ℝ) ≤ K J → ∀ T : ℝ,
      K J*J.D.q ≤ T → K L*L.D.q ≤ T → T ≤ K J^2 → Data J L u v T ξ (A+4) C := by
  have hm : 0 < (A+4)/ξ + 2 := by positivity
  obtain ⟨D,K₁,hD,h⟩ := SmoothMellin.estimates 0 _ hm H
  have he (J : Instance) (hk : K₁ ≤ K J) : Decay J D ((A+4)/ξ) := by
    intro x hx
    rw [Kernel.vr_eq J hx]
    exact (h J hk x hx).1
  obtain ⟨K₂,h₂⟩ := eventually_atTop.mp (exponential (A+4))
  refine ⟨D,max K₁ (max K₂ 4),zero_lt_one.trans_le hD,?_⟩
  intro J L hk e u v hu hv hv' T ht₁ ht₂ ht₃
  obtain ⟨ha,hb⟩ := max_le_iff.mp hk
  obtain ⟨hb,hc⟩ := max_le_iff.mp hb
  exact ⟨e,hc,hu,hv,hv',ht₁,ht₂,ht₃,zero_lt_one.trans_le hD,hξ,by positivity,
    h₂ _ hb,he _ ha,he _ (ha.trans_eq e.symm)⟩


/-- Uniform bound on the two discarded contributions together.
The weight may encode any bounded combination of discarded dyadic
windows, characters, phases and local coefficients. The complex
coefficient is inside the absolute value in each term. -/
theorem uniform (H : MellinBounds.Inputs) {ξ A : ℝ} (hξ : 0 < ξ) (hA : 0 < A) :
    ∃ D K₀ : ℝ, 0 < D ∧ ∀ J L : Instance, K₀ ≤ K J → K L = K J →
      ∀ u v : ℕ, 0 < u → 0 < v → (v:ℝ) ≤ K J → ∀ T : ℝ,
      K J*J.D.q ≤ T → K L*L.D.q ≤ T → T ≤ K J^2 →
      ∀ w : ℕ → ℝ × ℝ → ℂ, Guard J v T ξ w → (∀ k, Measurable (w k)) →
      (Summable (fun z : ℕ × ℕ × ℕ => dropped J L u v w z.1 (z.2.1,z.2.2)) ∧
       (∑' k : ℕ, ∑' z : ℕ × ℕ, dropped J L u v w k (z.1,z.2)) ≤ D * K J^(-A)) ∧
      (Summable (fun k => ∫ p, dropped J L u v w k p) ∧
       (∑' k, ∫ p, dropped J L u v w k p) ≤ D * K J^(-A)) := by
  obtain ⟨C,K₀,hC,h⟩ := setup H hξ hA
  have hb := B_pos
  refine ⟨4*B*C^2,K₀,by positivity,?_⟩
  intro J L hk eq u v hu hv hv' T ht₁ ht₂ ht₃ w hw hw'
  have d := h J L hk eq u v hu hv hv' T ht₁ ht₂ ht₃
  have h₁ := lattice d hw
  have h₂ := quadrant H d hw hw'
  have h₃ := budget_le d
  rw [show 4-(A+4) = -A by ring] at h₃
  exact ⟨⟨h₁.1,h₁.2.trans h₃⟩,⟨h₂.1,h₂.2.trans h₃⟩⟩


/-- For dyadic support [M/2,2M] × [N/2,2N], the last condition
is C ≤ πK/B, with B = 4π exp(1). -/
def Removed (J : Instance) (v : ℕ) (T ξ M N : ℝ) (k : ℕ) :=
  T * K J^ξ ≤ M ∨ T * K J^ξ ≤ N ∨
    4 * B * √(v*M*N) ≤ (↑(k+1:ℕ):ℝ) * K J

theorem big_scale (J : Instance) (ht : 0 < T) (ξ : ℝ)
    {M : ℝ} (h : T * K J^ξ ≤ M) (hx : M/2 ≤ x) :
    K J^(ξ/2) ≤ 1+x/T := by
  have hk := zero_lt_one.trans (weight_gt J)
  have he : (K J^(ξ/2))^2 = K J^ξ := by
    rw [← Real.rpow_mul_natCast hk.le]
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hm : (K J^(ξ/2))^2/2 ≤ x/T := by
    rw [he,le_div_iff₀ ht]; linarith
  nlinarith [sq_nonneg (K J^(ξ/2)-1)]

theorem box_discard (J : Instance) (v : ℕ) (ht : 0 < T) {M N : ℝ} (k : ℕ)
    (hx : 0 < x) (hy : 0 < y)
    (xm : M/2 ≤ x) (xn : x ≤ 2*M) (ym : N/2 ≤ y) (yn : y ≤ 2*N)
    (hd : Removed J v T ξ M N k) :
    Discard J v T (ξ/2) x y k := by
  rcases hd with h|h|h
  · exact Or.inl (big_scale J ht ξ h xm)
  · exact Or.inr (Or.inl (big_scale J ht ξ h ym))
  refine Or.inr (Or.inr ?_)
  have hk := zero_lt_one.trans (weight_gt J)
  have hm : 0 < M := by linarith
  have hn : 0 < N := by linarith
  have hb := B_pos
  have he : √(v*x*y) ≤ 2 * √(v*M*N) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (v:ℝ)*M*N)]
    have h₀ := mul_le_mul xn yn hy.le (by positivity)
    linarith [mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℝ) v)]
  rw [heightR,← mul_div_assoc,div_le_iff₀ hk]
  linarith [mul_le_mul_of_nonneg_left he hb.le]


theorem guard_from_boxes (J : Instance) (v : ℕ) (ht : 0 < T)
    (hb : ∀ k p, ‖w k p‖ ≤ 1)
    (hs : ∀ k (p : ℝ × ℝ), 0 < p.1 → 0 < p.2 → w k p ≠ 0 →
      ∃ M N : ℝ, M/2 ≤ p.1 ∧ p.1 ≤ 2*M ∧ N/2 ≤ p.2 ∧ p.2 ≤ 2*N ∧
      Removed J v T ξ M N k) :
    Guard J v T (ξ/2) w := by
  intro k p
  refine ⟨hb k p,?_⟩
  intro hx hy hw
  obtain ⟨M,N,xm,xn,ym,yn,hd⟩ := hs k p hx hy hw
  exact box_discard J v ht k hx hy xm xn ym yn hd

end QuadraticTwists.Arithmetic.DyadicTail
