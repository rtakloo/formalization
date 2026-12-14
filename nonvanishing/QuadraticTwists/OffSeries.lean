import QuadraticTwists.SecondStart

/-! # Absolute convergence and reordering at (5.2) -/
noncomputable section
namespace QuadraticTwists.Arithmetic.OffSeries
open Filter Topology Real Finset Sieve TraceError Functional SecondStart

variable (J : Instance)
def summand (u v c m n : ℕ) : ℂ :=
  ((piece J u m * (alpha J.D n * V J n) : ℝ):ℂ) * Petersson.term J (v*m) n c

def kernel (u v c : ℕ) := ∑' z : ℕ × ℕ, summand J u v c z.1 z.2

def total (r : ℕ) : ℂ := 4 * ∑ u ∈ r.divisors,
  (alpha J.D u : ℂ) * ∑' k : ℕ, kernel J u (r/u) (k+1)

/-- A separable bound suffices here because the argument needs absolute
convergence for a fixed weight. The sharper cutoff bounds are independent. -/
def cap (v : ℕ) : ℝ := 2 * π * Petersson.B^2 * v / K J ^ 2

def scale (u m : ℕ) : ℝ := |piece J u m| * m

theorem nonneg (u : ℕ) : 0 ≤ scale J u := fun _ => by
  simp only [Pi.zero_apply,scale]
  positivity

theorem scales (H : MellinBounds.Inputs) (hk : 6 ≤ K J) {u : ℕ} (hu : 0 < u) :
    Summable (scale J u) := by
  have h₃ : (↑(3:ℕ):ℝ) ≤ MellinBounds.ell J := by
    rw [MellinBounds.twice_ell] at hk
    push_cast
    linarith
  let A := K J*J.D.q
  have ha : 0 ≤ A := mul_nonneg (by linarith) (by positivity)
  have hB : 0 ≤ MellinBounds.upper 3 := mul_nonneg
    (MellinBounds.mass_nonneg _) (by positivity)
  have h := Real.summable_one_div_nat_pow.mpr (show 1 < (2:ℕ) by decide)
  refine Summable.of_nonneg_of_le (nonneg J u) ?_
    (h.mul_left (MellinBounds.upper 3 * A^3))
  intro m
  by_cases hm : m = 0
  · simp [scale,hm]
  have hm' : 0 < m := Nat.pos_of_ne_zero hm
  have hu' : (m:ℝ) ≤ (↑(u*m):ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left m hu
  have hm'' : 0 < (m:ℝ) := by positivity
  have hb := MellinBounds.high_estimate J (Nat.mul_pos hu hm') (by norm_num) h₃ H
  have hl : |piece J u m| ≤ MellinBounds.upper 3 * (A/m)^3 := by
    rw [piece,abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (FirstMoment.character _ _)).trans
    exact hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold A; positivity)
      (div_le_div_of_nonneg_left ha hm'' hu') _) hB)
  exact (mul_le_mul_of_nonneg_right hl hm''.le).trans_eq (by field_simp; ring)


theorem all_moduli (hk : 4 ≤ K J) {v m n c : ℕ}
    (hv : 0 < v) (hm : 0 < m) (hn : 0 < n) (hc : 0 < c) :
    ‖Petersson.term J (v*m) n c‖ ≤ cap J v * (m:ℝ) * n * (1/(c:ℝ)^2) := by
  have hh := Petersson.height_pos (J := J) (Nat.mul_pos hv hm) hn
  have hb : |Petersson.bessel (Petersson.order J) (Petersson.argument (v*m) n c)| ≤
      (Petersson.height J (v*m) n / c)^2 := by
    rcases le_total (Petersson.height J (v*m) n / c) 1 with h|h
    · exact (Petersson.bessel_scale hk (Nat.mul_pos hv hm) hn hc).trans
        (pow_le_pow_of_le_one (by positivity) h (Petersson.order_ge hk))
    exact (Petersson.bessel_unit _ _).trans (one_le_pow₀ h)
  apply (Petersson.term_bound J (v*m) n hc).trans
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*π)).trans_eq
  simp only [Petersson.height,Nat.cast_mul,div_pow,mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ (v:ℝ)*m*n),cap]
  ring

theorem summand_bound (hk : 4 ≤ K J) {u v m n c : ℕ} (hv : 0 < v) (hc : 0 < c) :
    ‖summand J u v c m n‖ ≤
      cap J v * (1/(c:ℝ)^2 * (scale J u m * scale J 1 n)) := by
  by_cases hm : m = 0
  · simp [summand,hm,piece,alpha,scale]
  by_cases hn : n = 0
  · simp [summand,hn,piece,alpha,scale]
  rw [summand,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  apply (mul_le_mul_of_nonneg_left (all_moduli J hk hv (Nat.pos_of_ne_zero hm)
    (Nat.pos_of_ne_zero hn) hc) (by positivity : 0 ≤ |piece J u m| * |alpha J.D n * V J n|)).trans_eq
  simp only [scale,piece,one_mul]
  ring


def full (u v : ℕ) (p : ℕ × ℕ × ℕ) :=
  summand J u v (p.1+1) p.2.1 p.2.2

theorem absolute (H : MellinBounds.Inputs) (hk : 6 ≤ K J) {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) : Summable (full J u v) := by
  have hs := (scales J H hk hu).mul_of_nonneg (scales J H hk one_pos) (nonneg J u) (nonneg J 1)
  have hnn : 0 ≤ fun p : ℕ × ℕ => scale J u p.1 * scale J 1 p.2 :=
    fun p => mul_nonneg (nonneg J u p.1) (nonneg J 1 p.2)
  have hc : Summable (fun k : ℕ => 1 / (↑(k+1:ℕ):ℝ)^2) :=
    (summable_nat_add_iff (f := fun k : ℕ => 1/(k:ℝ)^2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide))
  have hn : 0 ≤ fun k : ℕ => 1 / (↑(k+1:ℕ):ℝ)^2 := fun _ => by
    simp only [Pi.zero_apply]
    positivity
  exact Summable.of_norm_bounded _ ((hc.mul_of_nonneg hs hn hnn).mul_left (cap J v))
    (fun p => summand_bound J (by linarith) hv (Nat.succ_pos p.1))

theorem kernels (H : MellinBounds.Inputs) (hk : 6 ≤ K J) {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) : Summable (fun k : ℕ => kernel J u v (k+1)) :=
  (absolute J H hk hu hv).prod


def tracePiece (u v : ℕ) (p : ℕ × ℕ) : ℂ :=
  ((piece J u p.1 * (alpha J.D p.2 * V J p.2) * off J (v*p.1) p.2 : ℝ) : ℂ)

theorem per_indices (H : FirstMoment.External) (hk : 6 ≤ K J) {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) (p : ℕ × ℕ) :
    (∑' k, full J u v (k,p)) = tracePiece J u v p := by
  obtain ⟨m,n⟩ := p
  by_cases hm : m = 0
  · simp [tracePiece,full,summand,hm,piece,alpha]
  by_cases hn : n = 0
  · simp [tracePiece,full,summand,hn,alpha]
  have hs := (absolute J H.contour hk hu hv).prod_symm.prod_factor (m,n)
  apply tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
  have h := H.petersson.formula J (by linarith) (v*m) n
    (Nat.mul_pos hv (Nat.pos_of_ne_zero hm)) (Nat.pos_of_ne_zero hn)
  simpa only [tracePiece,full,summand,Prod.swap_prod_mk,Complex.ofReal_mul,Finset.mul_sum] using
    h.const_mul ((piece J u m * (alpha J.D n * V J n) : ℝ):ℂ)

theorem rectangle (u : ℕ) :
    Tendsto (fun N : ℕ => SecondStart.support u N ×ˢ range N) atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro i j hij p
    simp only [SecondStart.support,mem_product,mem_filter,mem_range]
    exact fun h => ⟨⟨lt_of_lt_of_le h.1.1 hij,lt_of_lt_of_le h.1.2 hij⟩,lt_of_lt_of_le h.2 hij⟩
  · rintro ⟨m,n⟩
    refine ⟨m+n+u*m+1,?_⟩
    simp only [SecondStart.support,mem_product,mem_filter,mem_range]
    omega


theorem reordered (H : FirstMoment.External) (hk : 6 ≤ K J) {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) :
    HasSum (tracePiece J u v) (∑' k : ℕ, kernel J u v (k+1)) := by
  have hs := absolute J H.contour hk hu hv
  have ht : ∑' p : (ℕ × ℕ) × ℕ, full J u v p.swap = ∑' k : ℕ, kernel J u v (k+1) := by
    rw [← show (∑' p, full J u v p) = ∑' k : ℕ, kernel J u v (k+1) from hs.tsum_prod]
    exact (Equiv.prodComm (ℕ × ℕ) ℕ).tsum_eq (full J u v)
  rw [← ht]
  apply hs.prod_symm.hasSum.prod_fiberwise
  intro p
  rw [← per_indices J H hk hu hv p]
  exact (hs.prod_symm.prod_factor p).hasSum

theorem box_limit (H : FirstMoment.External) (hk : 6 ≤ K J) {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun N : ℕ => ∑ m ∈ SecondStart.support u N, ∑ n ∈ range N, tracePiece J u v (m,n))
      atTop (𝓝 (∑' k : ℕ, kernel J u v (k+1))) := by
  have hs := reordered J H hk hu hv
  unfold HasSum at hs
  simpa only [Function.comp_def,sum_product] using hs.comp (rectangle u)


/-- The off-diagonal in (5.2) as an absolutely convergent sum over the
moduli of the original, pre-Poisson kernel. The rectangular truncation
is precisely um < N, n < N, without a sign restriction. -/
theorem limit (H : FirstMoment.External) (hk : 6 ≤ K J) (r : ℕ) :
    Tendsto (fun N => (SecondStart.offSum J r N : ℂ)) atTop (𝓝 (total J r)) := by
  have h (u : ℕ) (hu : u ∈ r.divisors) : 0 < r/u :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hu).2)
      (Nat.mem_divisors.mp hu).1) (Nat.pos_of_mem_divisors hu)
  have hs := tendsto_finset_sum r.divisors (fun u hu =>
    (box_limit J H hk (Nat.pos_of_mem_divisors hu) (h u hu)).const_mul (alpha J.D u : ℂ))
  simpa only [total,SecondStart.offSum,tracePiece,Complex.ofReal_mul,Complex.ofReal_sum,
    Complex.ofReal_ofNat] using hs.const_mul 4

end QuadraticTwists.Arithmetic.OffSeries
