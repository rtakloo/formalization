import QuadraticTwists.DirichletRatio
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.GeomSum

/-!
# The whole-line majorant (20.3)

For nonexceptional characters the ratio
R(z,w) = L(1,ψ)L(1+(z+w)/U,ψ)/(L(1+z/U,ψ)L(1+w/U,ψ)) satisfies
|R(z,w)| ≤ 2e^{48}(1+|z|+|w|)^{96} on Re z = Re w = 1, eventually in K,
uniformly over all nonexceptional characters of level at most K.

Following the manuscript, each shifted value is compared with the
value at the same real argument through the Euler logarithm (Mathlib's
`DirichletCharacter.LSeries_eulerProduct_exp_log`). The difference is
bounded by 2∑_p p^{-1-δ} min(2,|τ| log p) ≪ 1 + log(1+|τ|/δ). The paper
splits log p at U/(1+|v|) and U and applies Mertens' estimates. Here the
primes are grouped in dyadic blocks [2^k, 2^{k+1}), where ∑ 1/p ≤ 4/k by
Mathlib's `primorial_le_4_pow`, and the weighted harmonic sum
∑ min(1/k,a)e^{-λk} is telescoped. No Mertens premise is used. The
boundedness of R(1,1) is (20.2), via `ratio_all`.
-/

noncomputable section
open Real Filter Topology Finset DirichletCharacter Complex

namespace QuadraticTwists.Exceptions.Ratio

/-! ## Dyadic prime blocks and the weighted harmonic sum -/


/-- Primes in the dyadic pblock [2^k, 2^(k+1)). -/
def pblock (k : ℕ) : Finset ℕ := (Ico (2^k) (2^(k+1))).filter Nat.Prime

/-- Chebyshev-type input from Mathlib's primorial bound: within a dyadic
pblock, the reciprocals of primes sum to at most 4/k. -/
theorem pblock_recip (k : ℕ) (hk : 1 ≤ k) : ∑ p ∈ pblock k, (1/(p:ℝ)) ≤ 4/k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2k : (0:ℝ) < 2^k := by positivity
  -- each wterm
  have hterm : ∀ p ∈ pblock k, 1/(p:ℝ) ≤ Real.log p / (k * Real.log 2 * 2^k) := by
    intro p hp
    simp only [pblock, mem_filter, mem_Ico] at hp
    have hp1 : (2:ℝ)^k ≤ p := by exact_mod_cast hp.1.1
    have hpp : (0:ℝ) < p := lt_of_lt_of_le h2k hp1
    have hlog : (k:ℝ) * Real.log 2 ≤ Real.log p := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hp1
    rw [div_le_div_iff₀ hpp (by positivity), one_mul]
    calc (k:ℝ) * Real.log 2 * 2^k ≤ Real.log p * p := mul_le_mul hlog hp1 h2k.le
          (Real.log_nonneg (le_trans (one_le_pow₀ (by norm_num)) hp1))
      _ = Real.log p * p := rfl
  have hsum : ∑ p ∈ pblock k, Real.log p ≤ Real.log (primorial (2^(k+1))) := by
    rw [primorial, Nat.cast_prod, Real.log_prod]
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [pblock, mem_filter, mem_Ico] at hp
        simp only [mem_filter, mem_range]
        exact ⟨by omega, hp.2⟩
      · intro p hp _
        simp only [mem_filter] at hp
        exact Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
    · intro p hp; simp only [mem_filter] at hp; exact_mod_cast hp.2.ne_zero
  have hprim : Real.log (primorial (2^(k+1))) ≤ 2^(k+1) * Real.log 4 := by
    have h := primorial_le_4_pow (2^(k+1))
    have hpos : (0:ℝ) < primorial (2^(k+1)) := by
      exact_mod_cast Nat.pos_of_ne_zero (by
        have := primorial_pos (2^(k+1)); omega)
    calc Real.log (primorial (2^(k+1))) ≤ Real.log ((4:ℝ)^(2^(k+1))) :=
          Real.log_le_log hpos (by exact_mod_cast h)
      _ = 2^(k+1) * Real.log 4 := by rw [Real.log_pow]; push_cast; ring
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; push_cast; ring
  calc ∑ p ∈ pblock k, (1/(p:ℝ)) ≤ ∑ p ∈ pblock k, Real.log p / (k * Real.log 2 * 2^k) :=
        sum_le_sum hterm
    _ = (∑ p ∈ pblock k, Real.log p) / (k * Real.log 2 * 2^k) := by simp_rw [div_eq_mul_inv]; rw [Finset.sum_mul]
    _ ≤ (2^(k+1) * Real.log 4) / (k * Real.log 2 * 2^k) :=
        div_le_div_of_nonneg_right (hsum.trans hprim) (by positivity)
    _ = 4/k := by rw [hl4, pow_succ]; field_simp; ring

/-- Pointwise telescoping inequality. -/
theorem min_le_log_diff {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    min (1/((k:ℝ)+1)) a ≤ 2 * (Real.log (1 + a*((k:ℝ)+1)) - Real.log (1 + a*k)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : 0 < 1 + a*k := by positivity
  have h2 : 0 < 1 + a*((k:ℝ)+1) := by positivity
  have hq : a/(1 + a*((k:ℝ)+1)) ≤ Real.log (1 + a*((k:ℝ)+1)) - Real.log (1 + a*k) := by
    rw [← Real.log_div h2.ne' h1.ne']
    have := Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
    rw [inv_div] at this
    calc a/(1 + a*((k:ℝ)+1)) = 1 - (1 + a*k)/(1 + a*((k:ℝ)+1)) := by field_simp; ring
      _ ≤ _ := this
  rcases le_or_lt (a*((k:ℝ)+1)) 1 with hak | hak
  · have : a/2 ≤ a/(1 + a*((k:ℝ)+1)) :=
      div_le_div_of_nonneg_left ha (by positivity) (by linarith)
    have := min_le_right (1/((k:ℝ)+1)) a
    linarith
  · have : 1/(2*((k:ℝ)+1)) ≤ a/(1 + a*((k:ℝ)+1)) := by
      rw [div_le_div_iff₀ (by positivity) h2]; nlinarith
    have hm := min_le_left (1/((k:ℝ)+1)) a
    have : 1/((k:ℝ)+1) = 2 * (1/(2*((k:ℝ)+1))) := by field_simp
    linarith

/-- The weighted harmonic sum used for the whole-line majorant:
∑_{k ≥ 1} min(1/k, a) e^{-λk} ≤ 2 log(1 + a/λ) + 1, uniformly in a ≥ 0 and λ > 0. -/
theorem weighted_sum {a lam : ℝ} (ha : 0 ≤ a) (hl : 0 < lam) (n : ℕ) :
    ∑ k ∈ range n, min (1/((k:ℝ)+1)) a * Real.exp (-lam*((k:ℝ)+1)) ≤
      2 * Real.log (1 + a/lam) + 1 := by
  set n0 : ℕ := ⌊1/lam⌋₊
  have hn0 : (n0:ℝ) ≤ 1/lam := Nat.floor_le (by positivity)
  let h : ℕ → ℝ := fun k => Real.log (1 + a * (min k n0 : ℕ))
  have hpt (k : ℕ) : min (1/((k:ℝ)+1)) a * Real.exp (-lam*((k:ℝ)+1)) ≤
      2 * (h (k+1) - h k) + lam * Real.exp (-lam*((k:ℝ)+1)) := by
    have he : 0 < Real.exp (-lam*((k:ℝ)+1)) := Real.exp_pos _
    have he1 : Real.exp (-lam*((k:ℝ)+1)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k; nlinarith)
    rcases le_or_lt (k+1) n0 with hk | hk
    · have e1 : min (k+1) n0 = k+1 := min_eq_left hk
      have e2 : min k n0 = k := min_eq_left (by omega)
      simp only [h, e1, e2]
      push_cast
      have hm := min_le_log_diff ha k
      have hm0 : 0 ≤ min (1/((k:ℝ)+1)) a := le_min (by positivity) ha
      have : min (1/((k:ℝ)+1)) a * Real.exp (-lam*((k:ℝ)+1)) ≤ min (1/((k:ℝ)+1)) a :=
        mul_le_of_le_one_right hm0 he1
      nlinarith
    · have e1 : min (k+1) n0 = n0 := min_eq_right (by omega)
      have e2 : min k n0 = n0 := min_eq_right (by omega)
      simp only [h, e1, e2, sub_self, mul_zero, zero_add]
      have hkl : 1/((k:ℝ)+1) ≤ lam := by
        have : (1:ℝ)/lam < (k:ℝ)+1 := by
          have := Nat.lt_floor_add_one (1/lam)
          have hk' : (n0:ℝ) + 1 ≤ (k:ℝ)+1 := by exact_mod_cast (by omega : n0 + 1 ≤ k + 1)
          linarith
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ hl] at this; linarith
      exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hkl) he.le
  have htel : ∑ k ∈ range n, (h (k+1) - h k) = h n - h 0 := sum_range_sub h n
  have hh0 : h 0 = 0 := by simp [h]
  have hhn : h n ≤ Real.log (1 + a/lam) := by
    simp only [h]
    apply Real.log_le_log (by positivity)
    have : ((min n n0 : ℕ):ℝ) ≤ 1/lam := (Nat.cast_le.mpr (min_le_right _ _)).trans hn0
    have : a * ((min n n0 : ℕ):ℝ) ≤ a * (1/lam) := mul_le_mul_of_nonneg_left this ha
    rw [mul_one_div] at this; linarith
  -- geometric part
  set r := Real.exp (-lam) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : ∑ k ∈ range n, lam * Real.exp (-lam*((k:ℝ)+1)) ≤ 1 := by
    have hpow (k : ℕ) : Real.exp (-lam*((k:ℝ)+1)) = r^(k+1) := by
      rw [hr, ← Real.exp_nat_mul]; push_cast; ring_nf
    simp only [hpow]
    rw [← mul_sum]
    have hs : ∑ k ∈ range n, r^(k+1) = r * ∑ k ∈ range n, r^k := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    have hg := geom_sum_mul r n
    have hS : (∑ k ∈ range n, r^k) * (1 - r) ≤ 1 := by
      have : (∑ k ∈ range n, r^k) * (1 - r) = 1 - r^n := by linarith
      rw [this]; linarith [pow_pos hr0 n]
    have hS' : ∑ k ∈ range n, r^k ≤ 1/(1-r) := by
      rw [le_div_iff₀ (by linarith)]; exact hS
    -- lam * r / (1 - r) ≤ 1  ⟺  lam * r ≤ 1 - r  ⟺  lam ≤ e^lam - 1
    have hkey : lam * r ≤ 1 - r := by
      have := Real.add_one_le_exp lam
      have he : Real.exp lam * r = 1 := by rw [hr, ← Real.exp_add]; simp
      nlinarith
    rw [hs]
    calc lam * (r * ∑ k ∈ range n, r^k) ≤ lam * (r * (1/(1-r))) := by gcongr
      _ = lam * r / (1 - r) := by ring
      _ ≤ 1 := by rw [div_le_one (by linarith)]; exact hkey
  calc ∑ k ∈ range n, min (1/((k:ℝ)+1)) a * Real.exp (-lam*((k:ℝ)+1))
      ≤ ∑ k ∈ range n, (2 * (h (k+1) - h k) + lam * Real.exp (-lam*((k:ℝ)+1))) :=
        sum_le_sum fun k _ => hpt k
    _ = 2 * (h n - h 0) + ∑ k ∈ range n, lam * Real.exp (-lam*((k:ℝ)+1)) := by
        rw [sum_add_distrib, ← mul_sum, htel]
    _ ≤ 2 * Real.log (1 + a/lam) + 1 := by rw [hh0]; linarith


/-- The summand of the whole-line comparison. -/
def wterm (δ τ : ℝ) (n : ℕ) : ℝ := (n:ℝ)^(-(1+δ)) * min 2 (|τ| * Real.log n)

theorem wterm_nonneg (δ τ : ℝ) (n : ℕ) : 0 ≤ wterm δ τ n := by
  unfold wterm
  apply mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rcases n with _ | n
  · simp
  · exact le_min (by norm_num) (mul_nonneg (abs_nonneg _)
      (Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))))

theorem wterm_block {δ τ : ℝ} (hδ : 0 < δ) {k n : ℕ} (hn : n ∈ pblock (k+1)) :
    wterm δ τ n ≤ 1/(n:ℝ) * (2 * min 1 (|τ| * Real.log 2 * ((k:ℝ)+1)) *
      Real.exp (-(δ * Real.log 2) * ((k:ℝ)+1))) := by
  simp only [pblock, mem_filter, mem_Ico] at hn
  have hlo : (2:ℝ)^(k+1) ≤ n := by exact_mod_cast hn.1.1
  have hhi : (n:ℝ) < 2^(k+1+1) := by exact_mod_cast hn.1.2
  have h2 : (0:ℝ) < 2^(k+1) := by positivity
  have hn0 : (0:ℝ) < n := lt_of_lt_of_le h2 hlo
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold wterm
  -- n^{-(1+δ)} = n^{-1} * n^{-δ}
  have hsplit : (n:ℝ)^(-(1+δ)) = 1/(n:ℝ) * (n:ℝ)^(-δ) := by
    rw [neg_add, Real.rpow_add hn0, Real.rpow_neg_one]; ring
  have hpow : (n:ℝ)^(-δ) ≤ Real.exp (-(δ * Real.log 2) * ((k:ℝ)+1)) := by
    calc (n:ℝ)^(-δ) ≤ ((2:ℝ)^(k+1))^(-δ) :=
          Real.rpow_le_rpow_of_nonpos h2 hlo (by linarith)
      _ = Real.exp (-(δ * Real.log 2) * ((k:ℝ)+1)) := by
          rw [Real.rpow_def_of_pos h2, Real.log_pow]; push_cast; ring_nf
  have hlog : Real.log n ≤ 2 * Real.log 2 * ((k:ℝ)+1) := by
    have : Real.log n ≤ Real.log ((2:ℝ)^(k+1+1)) := Real.log_le_log hn0 hhi.le
    rw [Real.log_pow] at this; push_cast at this
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hmin : min 2 (|τ| * Real.log n) ≤ 2 * min 1 (|τ| * Real.log 2 * ((k:ℝ)+1)) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2), mul_one]
    apply min_le_min le_rfl
    have := mul_le_mul_of_nonneg_left hlog (abs_nonneg τ)
    linarith
  rw [hsplit]
  have h1n : (1:ℝ) ≤ n := le_trans (one_le_pow₀ (by norm_num)) hlo
  have hm0 : 0 ≤ min 2 (|τ| * Real.log n) := le_min (by norm_num)
    (mul_nonneg (abs_nonneg _) (Real.log_nonneg h1n))
  have hp0 : 0 ≤ (n:ℝ)^(-δ) := Real.rpow_nonneg hn0.le _
  calc 1/(n:ℝ) * (n:ℝ)^(-δ) * min 2 (|τ| * Real.log n)
      = 1/(n:ℝ) * ((n:ℝ)^(-δ) * min 2 (|τ| * Real.log n)) := by ring
    _ ≤ 1/(n:ℝ) * (Real.exp (-(δ * Real.log 2) * ((k:ℝ)+1)) *
          (2 * min 1 (|τ| * Real.log 2 * ((k:ℝ)+1)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hpow hmin hm0 (Real.exp_pos _).le
    _ = _ := by ring

theorem pblock_sum {δ τ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∑ n ∈ pblock (k+1), wterm δ τ n ≤
      8 * (min (1/((k:ℝ)+1)) (|τ| * Real.log 2) * Real.exp (-(δ * Real.log 2) * ((k:ℝ)+1))) := by
  set c := 2 * min 1 (|τ| * Real.log 2 * ((k:ℝ)+1)) *
    Real.exp (-(δ * Real.log 2) * ((k:ℝ)+1)) with hc
  have hc0 : 0 ≤ c := by
    apply mul_nonneg (mul_nonneg (by norm_num) (le_min (by norm_num) (by positivity)))
      (Real.exp_pos _).le
  have hk1 : (0:ℝ) < (k:ℝ)+1 := by positivity
  calc ∑ n ∈ pblock (k+1), wterm δ τ n ≤ ∑ n ∈ pblock (k+1), 1/(n:ℝ) * c :=
        sum_le_sum fun n hn => wterm_block hδ hn
    _ = (∑ n ∈ pblock (k+1), 1/(n:ℝ)) * c := by rw [Finset.sum_mul]
    _ ≤ (4/((k+1:ℕ):ℝ)) * c := mul_le_mul_of_nonneg_right (pblock_recip (k+1) (by omega)) hc0
    _ = 8 * (min (1/((k:ℝ)+1)) (|τ| * Real.log 2) *
          Real.exp (-(δ * Real.log 2) * ((k:ℝ)+1))) := by
        rw [hc]; push_cast
        have : min 1 (|τ| * Real.log 2 * ((k:ℝ)+1)) =
            ((k:ℝ)+1) * min (1/((k:ℝ)+1)) (|τ| * Real.log 2) := by
          rw [mul_min_of_nonneg _ _ hk1.le]
          congr 1
          · field_simp
          · ring
        rw [this]; field_simp; ring

/-- The prime sum of the whole-line majorant, over any finite set of primes:
∑_p p^{-1-δ} min(2, |τ| log p) ≤ 8(2 log(1+|τ|/δ) + 1). Unconditional:
the only arithmetic input is Mathlib's `primorial_le_4_pow`. -/
theorem prime_sum {δ τ : ℝ} (hδ : 0 < δ) (s : Finset ℕ) (hs : ∀ n ∈ s, n.Prime) :
    ∑ n ∈ s, wterm δ τ n ≤ 8 * (2 * Real.log (1 + |τ|/δ) + 1) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set g : ℕ → ℕ := fun n => Nat.log 2 n - 1
  set M := s.sup g + 1
  have hmap : ∀ n ∈ s, g n ∈ range M := fun n hn =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := g) hn))
  rw [← sum_fiberwise_of_maps_to hmap]
  have hfib (k : ℕ) : ∑ n ∈ s with g n = k, wterm δ τ n ≤ ∑ n ∈ pblock (k+1), wterm δ τ n := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => wterm_nonneg δ τ n)
    intro n hn
    simp only [mem_filter] at hn
    obtain ⟨hns, hg⟩ := hn
    have hp := hs n hns
    have hl : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hp.two_le)
    have hg' : Nat.log 2 n - 1 = k := hg
    have hlk : Nat.log 2 n = k + 1 := by omega
    simp only [pblock, mem_filter, mem_Ico]
    refine ⟨⟨?_, ?_⟩, hp⟩
    · rw [← hlk]; exact Nat.pow_log_le_self 2 hp.ne_zero
    · rw [← hlk]; exact Nat.lt_pow_succ_log_self (by norm_num) n
  calc ∑ k ∈ range M, ∑ n ∈ s with g n = k, wterm δ τ n
      ≤ ∑ k ∈ range M, 8 * (min (1/((k:ℝ)+1)) (|τ| * Real.log 2) *
          Real.exp (-(δ * Real.log 2) * ((k:ℝ)+1))) :=
        sum_le_sum fun k _ => (hfib k).trans (pblock_sum hδ k)
    _ = 8 * ∑ k ∈ range M, min (1/((k:ℝ)+1)) (|τ| * Real.log 2) *
          Real.exp (-(δ * Real.log 2) * ((k:ℝ)+1)) := by rw [mul_sum]
    _ ≤ 8 * (2 * Real.log (1 + (|τ| * Real.log 2)/(δ * Real.log 2)) + 1) :=
        mul_le_mul_of_nonneg_left (weighted_sum (by positivity) (by positivity) M) (by norm_num)
    _ = 8 * (2 * Real.log (1 + |τ|/δ) + 1) := by
        rw [mul_div_mul_right _ _ hl2.ne']


/-! ## Comparison of Euler logarithms -/

theorem log_one_sub_diff {x y : ℂ} (hx : ‖x‖ ≤ 1/2) (hy : ‖y‖ ≤ 1/2) :
    ‖Complex.log (1 - x) - Complex.log (1 - y)‖ ≤ 2 * ‖x - y‖ := by
  set S := Metric.closedBall (0:ℂ) (1/2)
  have hmem {z : ℂ} (h : ‖z‖ ≤ 1/2) : z ∈ S := by simpa [S] using h
  have hre {z : ℂ} (hz : z ∈ S) : 1/2 ≤ (1 - z).re := by
    have : ‖z‖ ≤ 1/2 := by simpa [S] using hz
    have := Complex.re_le_norm z
    simp; linarith
  have hd {z : ℂ} (hz : z ∈ S) :
      HasDerivAt (fun z => Complex.log (1 - z)) ((-1)/(1 - z)) z := by
    have h := ((hasDerivAt_id z).const_sub 1).clog
      (Or.inl (by simp only [id]; linarith [hre hz]))
    simpa using h
  have hb {z : ℂ} (hz : z ∈ S) : ‖deriv (fun z => Complex.log (1 - z)) z‖ ≤ 2 := by
    rw [(hd hz).deriv, norm_div, norm_neg, norm_one, div_le_iff₀]
    · have := Complex.abs_re_le_norm (1 - z); have := hre hz
      rw [abs_of_pos (by linarith)] at *; linarith
    · have := Complex.abs_re_le_norm (1 - z); have := hre hz
      have : 0 < |(1 - z).re| := by rw [abs_of_pos (by linarith)]; linarith
      linarith
  have := (convex_closedBall (0:ℂ) (1/2)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hd hz).differentiableAt) (fun z hz => hb hz) (hmem hy) (hmem hx)
  simpa using this

theorem exp_I_sub_one (θ : ℝ) : ‖Complex.exp (θ * I) - 1‖ ≤ |θ| := by
  have hconv : Convex ℝ {c : ℂ | c.re ≤ 0} := convex_halfSpace_re_le 0
  have h := hconv.norm_image_sub_le_of_norm_deriv_le (f := Complex.exp) (C := 1)
    (fun z _ => differentiableAt_exp) (fun z hz => by
      rw [Complex.deriv_exp, Complex.norm_exp]
      exact Real.exp_le_one_iff.mpr hz)
    (x := 0) (y := θ * I) (by simp) (by simp)
  simpa using h

theorem cpow_diff {p : ℕ} (hp : 2 ≤ p) (δ τ : ℝ) :
    ‖(p:ℂ)^(-(((1+δ:ℝ):ℂ) + τ*I)) - (p:ℂ)^(-((1+δ:ℝ):ℂ))‖ ≤ wterm δ τ p := by
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hpos : 0 < p := by omega
  have hsplit : (p:ℂ)^(-(((1+δ:ℝ):ℂ) + τ*I)) =
      (p:ℂ)^(-((1+δ:ℝ):ℂ)) * (p:ℂ)^((-τ:ℝ)*I) := by
    rw [← cpow_add _ _ hp0]; congr 1; push_cast; ring
  have hnorm : ‖(p:ℂ)^(-((1+δ:ℝ):ℂ))‖ = (p:ℝ)^(-(1+δ)) := by
    rw [norm_natCast_cpow_of_pos hpos]; simp
  have hexp : (p:ℂ)^((-τ:ℝ)*I) = Complex.exp (((-τ * Real.log p : ℝ)) * I) := by
    rw [cpow_def_of_ne_zero hp0]; congr 1
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p)]; push_cast; ring
  have hunit : ‖(p:ℂ)^((-τ:ℝ)*I)‖ = 1 := by
    rw [norm_natCast_cpow_of_pos hpos]; simp
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hm : ‖(p:ℂ)^((-τ:ℝ)*I) - 1‖ ≤ min 2 (|τ| * Real.log p) := by
    refine le_min ?_ ?_
    · calc ‖(p:ℂ)^((-τ:ℝ)*I) - 1‖ ≤ ‖(p:ℂ)^((-τ:ℝ)*I)‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [hunit]; norm_num
    · rw [hexp]
      refine (exp_I_sub_one _).trans (le_of_eq ?_)
      rw [abs_mul, abs_neg, abs_of_nonneg hl]
  rw [hsplit, ← mul_sub_one, norm_mul, hnorm, wterm]
  exact mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The Euler logarithm of a Dirichlet L-function on Re s > 1. -/
def elog {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, -Complex.log (1 - χ p * (p:ℂ)^(-s))

theorem summable_elog {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    Summable fun p : Nat.Primes => Complex.log (1 - χ p * (p:ℂ)^(-s)) := by
  apply Summable.clog_one_sub
  have hz : Summable fun n : ℕ => (n:ℝ)^(-s.re) := Real.summable_nat_rpow.mpr (by linarith)
  have hz' : Summable fun p : Nat.Primes => ((p:ℕ):ℝ)^(-s.re) :=
    hz.comp_injective Subtype.val_injective
  refine Summable.of_norm_bounded _ hz' fun p => ?_
  rw [norm_mul, norm_natCast_cpow_of_pos p.prop.pos]
  simp only [neg_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (norm_le_one χ _)

theorem LFunction_eq_exp {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : LFunction χ s = Complex.exp (elog χ s) := by
  rw [LFunction_eq_LSeries χ hs, ← LSeries_eulerProduct_exp_log χ hs, elog]

theorem small_term {N : ℕ} (χ : DirichletCharacter ℂ N) (p : Nat.Primes) {s : ℂ}
    (hs : 1 ≤ s.re) : ‖χ p * (p:ℂ)^(-s)‖ ≤ 1/2 := by
  rw [norm_mul, norm_natCast_cpow_of_pos p.prop.pos]
  have h2 : (2:ℝ) ≤ (p:ℕ) := by exact_mod_cast p.prop.two_le
  have : ((p:ℕ):ℝ)^((-s).re) ≤ 1/2 := by
    calc ((p:ℕ):ℝ)^((-s).re) ≤ ((p:ℕ):ℝ)^(-1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp; linarith)
      _ = 1/((p:ℕ):ℝ) := by rw [Real.rpow_neg_one]; simp
      _ ≤ 1/2 := by gcongr
  calc ‖χ p‖ * ((p:ℕ):ℝ)^((-s).re) ≤ 1 * (1/2) :=
        mul_le_mul (norm_le_one χ _) this (by positivity) zero_le_one
    _ = 1/2 := by ring

/-- The two Euler logarithms at σ + iτ and σ = 1+δ differ by at most
16(2 log(1+|τ|/δ) + 1), for every Dirichlet character. -/
theorem elog_diff {N : ℕ} (χ : DirichletCharacter ℂ N) {δ τ : ℝ} (hδ : 0 < δ) :
    ‖elog χ (((1+δ:ℝ):ℂ) + τ*I) - elog χ ((1+δ:ℝ):ℂ)‖ ≤
      16 * (2 * Real.log (1 + |τ|/δ) + 1) := by
  set s1 : ℂ := ((1+δ:ℝ):ℂ) + τ*I
  set s2 : ℂ := ((1+δ:ℝ):ℂ)
  have h1 : 1 < s1.re := by simp [s1]; linarith
  have h2 : 1 < s2.re := by simp [s2]; linarith
  set d : Nat.Primes → ℂ := fun p =>
    Complex.log (1 - χ p * (p:ℂ)^(-s2)) - Complex.log (1 - χ p * (p:ℂ)^(-s1))
  have hdiff : elog χ s1 - elog χ s2 = ∑' p, d p := by
    have := (summable_elog χ h2).tsum_sub (summable_elog χ h1)
    simp only [elog, tsum_neg, d]
    rw [this]; ring
  have hd (p : Nat.Primes) : ‖d p‖ ≤ 2 * wterm δ τ p := by
    have hx := small_term χ p h2.le
    have hy := small_term χ p h1.le
    refine (log_one_sub_diff hx hy).trans ?_
    rw [← mul_sub, norm_mul]
    have := cpow_diff p.prop.two_le δ τ
    rw [norm_sub_rev] at this
    have hc := norm_le_one χ p
    nlinarith [norm_nonneg (χ p), norm_nonneg ((p:ℂ)^(-s2) - (p:ℂ)^(-s1))]
  have hB : 0 ≤ 16 * (2 * Real.log (1 + |τ|/δ) + 1) := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 1 + |τ|/δ by
      have : 0 ≤ |τ|/δ := by positivity
      linarith)
    linarith
  have hfin (s : Finset Nat.Primes) : ∑ p ∈ s, ‖d p‖ ≤ 16 * (2 * Real.log (1 + |τ|/δ) + 1) := by
    calc ∑ p ∈ s, ‖d p‖ ≤ ∑ p ∈ s, 2 * wterm δ τ p := sum_le_sum fun p _ => hd p
      _ = 2 * ∑ n ∈ s.map ⟨Subtype.val, Subtype.val_injective⟩, wterm δ τ n := by
          rw [mul_sum, sum_map]; rfl
      _ ≤ 2 * (8 * (2 * Real.log (1 + |τ|/δ) + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply prime_sum hδ
          intro n hn
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hn
          obtain ⟨p, _, rfl⟩ := hn
          exact p.prop
      _ = 16 * (2 * Real.log (1 + |τ|/δ) + 1) := by ring
  have hsum : Summable fun p => ‖d p‖ := summable_of_sum_le (fun p => norm_nonneg _) hfin
  rw [hdiff]
  exact (norm_tsum_le_tsum_norm hsum).trans (tsum_le_of_sum_le' hB hfin)

/-- Comparison of |L| at σ + iτ and at σ = 1+δ, in both directions. -/
theorem euler_compare {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {δ τ : ℝ}
    (hδ : 0 < δ) :
    ‖LFunction χ (((1+δ:ℝ):ℂ) + τ*I)‖ ≤
        ‖LFunction χ ((1+δ:ℝ):ℂ)‖ * Real.exp (16 * (2 * Real.log (1 + |τ|/δ) + 1)) ∧
    ‖LFunction χ ((1+δ:ℝ):ℂ)‖ ≤
        ‖LFunction χ (((1+δ:ℝ):ℂ) + τ*I)‖ * Real.exp (16 * (2 * Real.log (1 + |τ|/δ) + 1)) ∧
    LFunction χ ((1+δ:ℝ):ℂ) ≠ 0 ∧ LFunction χ (((1+δ:ℝ):ℂ) + τ*I) ≠ 0 := by
  set s1 : ℂ := ((1+δ:ℝ):ℂ) + τ*I
  set s2 : ℂ := ((1+δ:ℝ):ℂ)
  have h1 : 1 < s1.re := by simp [s1]; linarith
  have h2 : 1 < s2.re := by simp [s2]; linarith
  have hD := elog_diff χ (τ := τ) hδ
  set D := 16 * (2 * Real.log (1 + |τ|/δ) + 1)
  have e1 : LFunction χ s1 = LFunction χ s2 * Complex.exp (elog χ s1 - elog χ s2) := by
    rw [LFunction_eq_exp χ h1, LFunction_eq_exp χ h2, ← Complex.exp_add]; ring_nf
  have e2 : LFunction χ s2 = LFunction χ s1 * Complex.exp (-(elog χ s1 - elog χ s2)) := by
    rw [LFunction_eq_exp χ h1, LFunction_eq_exp χ h2, ← Complex.exp_add]; ring_nf
  have hb (x : ℂ) (hx : ‖x‖ ≤ D) : ‖Complex.exp x‖ ≤ Real.exp D := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm x).trans hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _ hD) (norm_nonneg _)
  · rw [e2, norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _ (by rwa [norm_neg])) (norm_nonneg _)
  · rw [LFunction_eq_exp χ h2]; exact Complex.exp_ne_zero _
  · rw [LFunction_eq_exp χ h1]; exact Complex.exp_ne_zero _

theorem exp_bound (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (16 * (2 * Real.log (1 + x) + 1)) = Real.exp 16 * (1 + x)^32 := by
  rw [show 16 * (2 * Real.log (1 + x) + 1) = 16 + ((32:ℕ):ℝ) * Real.log (1 + x) by push_cast; ring,
    Real.exp_add, Real.exp_nat_mul, Real.exp_log (by linarith)]

theorem shift_point {U x : ℝ} (_hU : 0 < U) {z : ℂ} (hz : z.re = x) :
    1 + z/((U:ℝ):ℂ) = (((1 + x/U : ℝ)) : ℂ) + ((z.im/U : ℝ) : ℂ) * I := by
  apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im, hz]

/-- Equation (20.3). Eventually in k, for every nonexceptional nontrivial
character of level at most K and all z, w on the line Re z = Re w = 1,
|R(z,w)| ≤ 2e^{48}(1+|z|+|w|)^{96}. The exponent and the constant are
absolute. The manuscript has an absolute exponent C and an implied
constant depending on θ. -/
theorem ratio_majorant {C : ℝ} (hH : Hadamard C) {θ : ℝ} (hθ : 0 < θ)
    {K t : ℕ → ℝ} (hK : Tendsto K atTop atTop)
    (ht : Tendsto t atTop atTop) (htK : ∀ᶠ k in atTop, t k ≤ K k) :
    ∀ᶠ k in atTop, ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      (N : ℝ) ≤ K k →
      (∀ s : ℂ, ‖s - 1‖ ≤ radius θ (K k) (t k) → LFunction χ.primitiveCharacter s ≠ 0) →
      ∀ z w : ℂ, z.re = 1 → w.re = 1 →
      ‖LFunction χ 1 * LFunction χ (1 + (z+w)/((θ*Real.log (K k) : ℝ) : ℂ)) /
        (LFunction χ (1 + z/((θ*Real.log (K k) : ℝ) : ℂ)) *
          LFunction χ (1 + w/((θ*Real.log (K k) : ℝ) : ℂ)))‖ ≤
        2 * Real.exp 48 * (1 + ‖z‖ + ‖w‖)^96 := by
  have hU : Tendsto (fun k => θ*Real.log (K k)) atTop atTop :=
    (Real.tendsto_log_atTop.comp hK).const_mul_atTop hθ
  filter_upwards [ratio_all hH hθ hK ht htK 2 (ε := 1) one_pos,
    hU.eventually (eventually_gt_atTop 0)] with k hR hU0
  intro N _ χ h1 hn hf z w hz hw
  set U := θ*Real.log (K k)
  have hzw : (z+w).re = 2 := by simp [hz, hw]; norm_num
  have p1 : (1:ℂ) + 1/((U:ℝ):ℂ) = (((1 + 1/U : ℝ)) : ℂ) := by
    push_cast; ring
  have p2 : (1:ℂ) + (1+1)/((U:ℝ):ℂ) = (((1 + 2/U : ℝ)) : ℂ) := by
    have := shift_point hU0 (z := 1+1) (x := 2) (by norm_num); simpa using this
  -- R(1,1)
  have hR11 := hR N χ h1 hn hf 1 1 (by simp) (by simp) (by simp) (by simp)
  rw [p1, p2] at hR11
  set L1 := LFunction χ 1
  set A := LFunction χ (((1 + 2/U : ℝ)) : ℂ)
  set B := LFunction χ (((1 + 1/U : ℝ)) : ℂ)
  have hR11' : ‖L1 * A / (B * B)‖ ≤ 2 := by
    have h := norm_add_le (L1 * A / (B * B) - 1) 1
    rw [sub_add_cancel, norm_one] at h; linarith
  -- comparisons
  have hd1 : 0 < 1/U := by positivity
  have hd2 : 0 < 2/U := by positivity
  obtain ⟨cX, -, hA0, -⟩ := euler_compare χ (δ := 2/U) (τ := (z.im+w.im)/U) hd2
  obtain ⟨-, cY, hB0, hY0⟩ := euler_compare χ (δ := 1/U) (τ := z.im/U) hd1
  obtain ⟨-, cZ, -, hZ0⟩ := euler_compare χ (δ := 1/U) (τ := w.im/U) hd1
  rw [shift_point hU0 hzw, shift_point hU0 hz, shift_point hU0 hw]
  have hzwim : (z+w).im = z.im + w.im := by simp
  rw [hzwim]
  have q1 : |(z.im+w.im)/U| / (2/U) ≤ ‖z‖ + ‖w‖ := by
    rw [abs_div, abs_of_pos hU0, div_div_div_cancel_right₀ hU0.ne']
    have := abs_add z.im w.im
    have := Complex.abs_im_le_norm z; have := Complex.abs_im_le_norm w
    have : |z.im+w.im|/2 ≤ |z.im+w.im| := by linarith [abs_nonneg (z.im+w.im)]
    linarith
  have q2 : |z.im/U| / (1/U) ≤ ‖z‖ + ‖w‖ := by
    rw [abs_div, abs_of_pos hU0, div_div_div_cancel_right₀ hU0.ne', div_one]
    linarith [Complex.abs_im_le_norm z, norm_nonneg w]
  have q3 : |w.im/U| / (1/U) ≤ ‖z‖ + ‖w‖ := by
    rw [abs_div, abs_of_pos hU0, div_div_div_cancel_right₀ hU0.ne', div_one]
    linarith [Complex.abs_im_le_norm w, norm_nonneg z]
  set E := Real.exp 16 * (1 + (‖z‖ + ‖w‖))^32 with hE
  have hEpos : 0 < E := by positivity
  have hEb {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ ‖z‖ + ‖w‖) :
      Real.exp (16 * (2 * Real.log (1 + x) + 1)) ≤ E := by
    rw [exp_bound x hx0, hE]
    gcongr
  have e1 := hEb (by positivity) q1
  have e2 := hEb (by positivity) q2
  have e3 := hEb (by positivity) q3
  clear_value E
  set X := LFunction χ ((((1 + 2/U : ℝ)) : ℂ) + (((z.im+w.im)/U : ℝ) : ℂ) * I) with hX
  set Y := LFunction χ ((((1 + 1/U : ℝ)) : ℂ) + ((z.im/U : ℝ) : ℂ) * I) with hY
  set Z := LFunction χ ((((1 + 1/U : ℝ)) : ℂ) + ((w.im/U : ℝ) : ℂ) * I) with hZ
  have hX' : ‖X‖ ≤ ‖A‖ * E := cX.trans (mul_le_mul_of_nonneg_left e1 (norm_nonneg _))
  have hY' : ‖B‖ ≤ ‖Y‖ * E := cY.trans (mul_le_mul_of_nonneg_left e2 (norm_nonneg _))
  have hZ' : ‖B‖ ≤ ‖Z‖ * E := cZ.trans (mul_le_mul_of_nonneg_left e3 (norm_nonneg _))
  have hYp : 0 < ‖Y‖ := norm_pos_iff.mpr hY0
  have hZp : 0 < ‖Z‖ := norm_pos_iff.mpr hZ0
  have hBp : 0 < ‖B‖ := norm_pos_iff.mpr hB0
  have hmain : ‖L1 * X / (Y * Z)‖ ≤ ‖L1 * A / (B * B)‖ * (E * E * E) := by
    rw [norm_div, norm_mul, norm_mul, norm_div, norm_mul, norm_mul,
      div_le_iff₀ (by positivity)]
    have hYZ : ‖B‖ * ‖B‖ ≤ (‖Y‖ * E) * (‖Z‖ * E) :=
      mul_le_mul hY' hZ' hBp.le (by positivity)
    have key : ‖L1‖ * ‖X‖ * (‖B‖ * ‖B‖) ≤ ‖L1‖ * (‖A‖ * E) * ((‖Y‖ * E) * (‖Z‖ * E)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hX' (norm_nonneg _)) hYZ (by positivity)
        (by positivity)
    have hBB : 0 < ‖B‖ * ‖B‖ := by positivity
    calc ‖L1‖ * ‖X‖ = ‖L1‖ * ‖X‖ * (‖B‖ * ‖B‖) / (‖B‖ * ‖B‖) := by field_simp
      _ ≤ ‖L1‖ * (‖A‖ * E) * ((‖Y‖ * E) * (‖Z‖ * E)) / (‖B‖ * ‖B‖) :=
          div_le_div_of_nonneg_right key hBB.le
      _ = ‖L1‖ * ‖A‖ / (‖B‖ * ‖B‖) * (E * E * E) * (‖Y‖ * ‖Z‖) := by field_simp; ring
  calc ‖L1 * X / (Y * Z)‖ ≤ ‖L1 * A / (B * B)‖ * (E * E * E) := hmain
    _ ≤ 2 * (E * E * E) := mul_le_mul_of_nonneg_right hR11' (by positivity)
    _ = 2 * Real.exp 48 * (1 + ‖z‖ + ‖w‖)^96 := by
        rw [hE, show (48:ℝ) = 16 + 16 + 16 by norm_num, Real.exp_add, Real.exp_add,
          show 1 + (‖z‖ + ‖w‖) = 1 + ‖z‖ + ‖w‖ by ring]
        generalize 1 + ‖z‖ + ‖w‖ = q
        ring

end QuadraticTwists.Exceptions.Ratio
