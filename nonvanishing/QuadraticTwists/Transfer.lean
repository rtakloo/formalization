import QuadraticTwists.Projected
import QuadraticTwists.TraceError
import Mathlib.Analysis.PSeries

/-!
# Removing harmonic weights with finite square-index tests

An alternative to Euler truncation in §11 of R. Takloo-Bighash. Use
the orthogonal finite expansion ∑_{1 ≤ n ≤ N} λ_f(n²)/n. Taking its
positive part preserves or improves the approximation to the positive
harmonic-to-natural density. This avoids all infinite expansions of
local tests for the unconditioned counting problem.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Transfer
open TraceError Sieve Real Filter Topology Finset

def index (F : Population) (m : ℕ) (i : Fin F.d) := eigen F i ((m+1)^2)
def u (m : ℕ) : ℝ := 1 / ((m:ℝ)+1)
def Z := ∑' m : ℕ, u m ^ 2
def partialZ (N : ℕ) := ∑ m ∈ range N, u m ^ 2
def observable (F : Population) (N : ℕ) (i : Fin F.d) :=
  ∑ m ∈ range N, u m * index F m i

def height (F : Population) := 2*(F.halfWeight:ℝ)-1
def c (F : Population) := 12 / height F
def W (F : Population) (i : Fin F.d) := c F / weight F i

theorem height_pos (F : Population) : 0 < height F := by
  have h : 1 ≤ (F.halfWeight:ℝ) := by exact_mod_cast F.weight_pos
  unfold height
  linarith

theorem Z_limit : Tendsto partialZ atTop (𝓝 Z) := by
  have h := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n:ℝ)^2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide))
  have ht : Summable (fun m => u m ^ 2) := by simpa [u,one_div] using h
  exact ht.hasSum.tendsto_sum_nat

theorem index_zero (F : Population) (i : Fin F.d) : index F 0 i = 1 := by
  simp [index,eigen,(F.normalized i).1]

variable {X : ℕ → Population}

/-- The square-index form of fixed-index Eichler–Selberg. -/
def TraceBound (X : ℕ → Population) : Prop :=
  ∀ m : ℕ, ∃ B : ℝ, ∀ᶠ k in atTop,
    |(∑ i, index (X k) m i) - height (X k) / 12 * u m| ≤ B

/-- Explicit analytic inputs in this normalization. The Petersson
limits only concern *fixed* indices. The Lau–Wu input uses the reciprocal
Petersson density c/ω after the norm identity. -/
structure Inputs (X : ℕ → Population) : Prop where
  grow : Tendsto (fun k => height (X k)) atTop atTop
  pos : ∀ k i, 0 < weight (X k) i
  gram : ∀ m l : ℕ, Tendsto (fun k =>
    mean (X k) (fun i => index (X k) m i * index (X k) l i)) atTop
      (𝓝 (if m = l then 1 else 0))
  trace : TraceBound X
  square : Tendsto (fun k => mean (X k) (fun i => W (X k) i ^ 2)) atTop (𝓝 Z)

theorem harmonic_mass (h : Inputs X) :
    Tendsto (fun k => ∑ i, weight (X k) i) atTop (𝓝 1) := by
  simpa only [index_zero,mean,mul_one,if_pos rfl] using h.gram 0 0

theorem wm (F : Population) (h : ∀ i, 0 < weight F i) (i : Fin F.d) :
    weight F i * W F i = c F := by
  unfold W
  exact mul_div_cancel₀ _ (h i).ne'

theorem mixed_limit (h : Inputs X) (m : ℕ) :
    Tendsto (fun k => mean (X k) (fun i => W (X k) i * index (X k) m i)) atTop
      (𝓝 (u m)) := by
  obtain ⟨B,hb⟩ := h.trace m
  have hc : Tendsto (fun k => c (X k)) atTop (𝓝 0) := by
    simpa only [c,div_eq_mul_inv,mul_zero] using h.grow.inv_tendsto_atTop.const_mul 12
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  have ht : Tendsto (fun k => c (X k)*B) atTop (𝓝 0) := by
    simpa using hc.mul_const B
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [hb] with k hk
  have hp := height_pos (X k)
  have he : mean (X k) (fun i => W (X k) i * index (X k) m i) - u m =
      c (X k) * ((∑ i, index (X k) m i) - height (X k) / 12 * u m) := by
    unfold mean
    simp only [← mul_assoc, wm _ (h.pos k), ← Finset.mul_sum, mul_sub]
    unfold c
    field_simp
  have hn : 0 ≤ c (X k) := by unfold c; positivity
  rw [he,abs_mul,abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left hk hn

theorem dimension (h : Inputs X) :
    Tendsto (fun k => c (X k) * (X k).d) atTop (𝓝 1) := by
  have ht := mixed_limit h 0
  simpa [mean,index_zero,wm _ (h.pos _),u,mul_comm] using ht

theorem observable_mixed (F : Population) (N : ℕ) :
    mean F (fun i => W F i * observable F N i) =
      ∑ m ∈ range N, u m * mean F (fun i => W F i * index F m i) := by
  unfold mean observable
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun m _ => sum_congr rfl fun i _ => by ring

theorem observable_second (F : Population) (N : ℕ) :
    mean F (fun i => observable F N i ^ 2) =
      ∑ m ∈ range N, ∑ l ∈ range N,
        u m * u l * mean F (fun i => index F m i * index F l i) := by
  unfold mean observable
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring

theorem observable_square_limit (h : Inputs X) (N : ℕ) :
    Tendsto (fun k => mean (X k) (fun i => observable (X k) N i ^ 2))
      atTop (𝓝 (partialZ N)) := by
  simp_rw [observable_second]
  unfold partialZ
  refine tendsto_finset_sum _ fun m hm => ?_
  have hl := tendsto_finset_sum (range N) (fun l _ => (h.gram m l).const_mul (u m * u l))
  simpa [mul_ite,hm,sq] using hl

theorem observable_mixed_limit (h : Inputs X) (N : ℕ) :
    Tendsto (fun k => mean (X k) (fun i => W (X k) i * observable (X k) N i))
      atTop (𝓝 (partialZ N)) := by
  simp_rw [observable_mixed]
  unfold partialZ
  exact tendsto_finset_sum _ fun m _ => by simpa [sq] using (mixed_limit h m).const_mul (u m)

def variance (F : Population) (N : ℕ) :=
  mean F (fun i => (observable F N i - W F i)^2)

/-- Finite orthogonal projection analogue of Lemma 11.1. -/
theorem mean_square (h : Inputs X) (N : ℕ) :
    Tendsto (fun k => variance (X k) N) atTop (𝓝 (Z - partialZ N)) := by
  have ht := (h.square.add (observable_square_limit h N)).sub
    ((observable_mixed_limit h N).const_mul 2)
  rw [show Z + partialZ N - 2*partialZ N = Z - partialZ N by ring] at ht
  apply ht.congr
  intro k
  unfold variance mean
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring


/-- A fixed nonnegative test in finitely many Hecke coordinates, always
independent of the event to be estimated. -/
def raw (F : Population) (N : ℕ) (i : Fin F.d) :=
  weight F i * max (observable F N i) 0

def total (F : Population) (N : ℕ) := ∑ i, raw F N i

variable (F : Population) (N : ℕ) (h : ∀ i, 0 < weight F i)

def uniform (F : Population) : Law F.d where
  w _ := 1 / F.d
  nonneg _ := by positivity
  total := by
    have hd : (0:ℝ) < F.d := by exact_mod_cast F.positive
    simp [hd.ne']

include h in
theorem raw_nonneg (i : Fin F.d) : 0 ≤ raw F N i :=
  mul_nonneg (h i).le (le_max_right _ _)

/-- When the fixed test has zero mass, the choice of law can be arbitrary. -/
def tilted (h : ∀ i, 0 < weight F i) : Law F.d :=
  if ht : 0 < total F N then
    { w := fun i => raw F N i / total F N
      nonneg := fun i => div_nonneg (raw_nonneg F N h i) ht.le
      total := by rw [← sum_div]; exact div_self ht.ne' }
  else uniform F

theorem scaled (i : Fin F.d) : total F N * (tilted F N h).w i = raw F N i := by
  unfold tilted
  split
  · exact mul_div_cancel₀ _ (by assumption : 0 < total F N).ne'
  · rename_i ht
    have hn : 0 ≤ total F N := sum_nonneg fun j _ => raw_nonneg F N h j
    have hz := le_antisymm (le_of_not_gt ht) hn
    have hu : raw F N i ≤ total F N :=
      single_le_sum (fun j _ => raw_nonneg F N h j) (mem_univ i)
    rw [hz,zero_mul]
    exact le_antisymm (raw_nonneg F N h i) (hu.trans hz.le)

def delta (F : Population) (N : ℕ) :=
  √((∑ i, weight F i) * variance F N)

include h in
theorem raw_L1 : ∑ i, |raw F N i - c F| ≤ delta F N := by
  have hv : 0 < c F := div_pos (by norm_num) (height_pos _)
  have hb (i : Fin F.d) : |raw F N i - c F| ≤ weight F i * |observable F N i - W F i| := by
    have hw : 0 < W F i := div_pos hv (h i)
    have ht : |max (observable F N i) 0 - W F i| ≤ |observable F N i - W F i| := by
      rcases le_total 0 (observable F N i) with hp|hp
      · rw [max_eq_left hp]
      · rw [max_eq_right hp,abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
        linarith
    unfold raw
    rw [← wm F h i,← mul_sub,abs_mul,abs_of_pos (h i)]
    exact mul_le_mul_of_nonneg_left ht (h i).le
  refine (sum_le_sum (fun i _ => hb i)).trans (Real.le_sqrt_of_sq_le ?_)
  unfold variance mean
  apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · exact fun i _ => (h i).le
  · exact fun i _ => mul_nonneg (h i).le (sq_nonneg _)
  · intro i _
    rw [mul_pow,sq_abs]
    ring

theorem tilted_L1 :
    ∑ i, |(tilted F N h).w i - (uniform F).w i| ≤
      2*(delta F N + |c F*F.d - 1|) := by
  let ν := tilted F N h
  let μ := uniform F
  let D := delta F N + |c F*F.d - 1|
  have hμ (i : Fin F.d) : c F = (c F * F.d) * μ.w i := by
    have hd : (0:ℝ) < F.d := by exact_mod_cast F.positive
    change c F = (c F * F.d) * (1/F.d)
    field_simp
  have h₁ : ∑ i, |raw F N i - μ.w i| ≤ D := by
    have hb (i : Fin F.d) :
        |raw F N i - μ.w i| ≤ |raw F N i - c F| + |c F*F.d-1| * μ.w i := by
      have hc : |c F - μ.w i| = |c F*F.d-1| * μ.w i := by
        conv_lhs => rw [hμ i,← sub_one_mul]
        rw [abs_mul,abs_of_nonneg (μ.nonneg i)]
      rw [← hc]
      exact abs_sub_le _ _ _
    refine (sum_le_sum (fun i _ => hb i)).trans ?_
    rw [sum_add_distrib,← mul_sum,μ.total,mul_one]
    exact add_le_add_right (raw_L1 F N h) _
  have ht : |1-total F N| ≤ D := by
    rw [abs_sub_comm,← μ.total,show total F N = ∑ i, raw F N i by rfl,← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans h₁
  have hu (i : Fin F.d) :
      |ν.w i - μ.w i| ≤ |1-total F N| * ν.w i + |raw F N i - μ.w i| := by
    have he : |ν.w i - raw F N i| = |1-total F N| * ν.w i := by
      rw [← scaled F N h i]
      change |ν.w i - total F N * ν.w i| = _
      rw [← one_sub_mul,abs_mul,abs_of_nonneg (ν.nonneg i)]
    rw [← he]
    exact abs_sub_le _ _ _
  refine (sum_le_sum (fun i _ => hu i)).trans ?_
  rw [sum_add_distrib,← mul_sum,ν.total,mul_one,two_mul]
  exact add_le_add ht h₁


theorem uniform_mass (s : Finset (Fin F.d)) :
    (uniform F).mass s = (s.card:ℝ)/F.d := by
  simp [Law.mass,uniform,div_eq_mul_inv]

theorem deviation (s : Finset (Fin F.d)) :
    |(tilted F N h).mass s - (s.card:ℝ)/F.d| ≤
      2*(delta F N + |c F*F.d - 1|) := by
  rw [← uniform_mass]
  unfold Law.mass
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg
    (subset_univ s) (fun _ _ _ => abs_nonneg _)).trans (tilted_L1 F N h))

/-- Simultaneous control of all bounded tests and all varying subsets. -/
theorem bounded_test (s : Finset (Fin F.d)) (f : Fin F.d → ℝ)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ i, |f i| ≤ C) :
    |(∑ i ∈ s, (tilted F N h).w i * f i) - (∑ i ∈ s, f i) / F.d| ≤
      2*(delta F N + |c F*F.d-1|) * C := by
  rw [sum_div,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (tilted_L1 F N h) hc)
  rw [sum_mul]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun _ _ _ => mul_nonneg (abs_nonneg _) hc))
  intro i _
  rw [show f i / F.d = (uniform F).w i * f i by simp [uniform,div_eq_mul_inv,mul_comm],
    ← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)

def error (N : ℕ) := 2*√(Z-partialZ N) + u N

theorem error_limit : Tendsto error atTop (𝓝 0) := by
  have ht : Tendsto u atTop (𝓝 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hs : Tendsto (fun N => 2*√(Z-partialZ N)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := Z) |>.sub Z_limit).sqrt.const_mul 2)
  simpa [error] using hs.add ht

theorem eventual_error (H : Inputs X) (j : ℕ) :
    ∀ᶠ k in atTop, 2*(delta (X k) j + |c (X k)*(X k).d - 1|) ≤ error j := by
  have ht := (((harmonic_mass H).mul (mean_square H j)).sqrt.add
    ((dimension H).sub_const 1).abs).const_mul 2
  simp only [one_mul,sub_self,abs_zero,add_zero] at ht
  exact (ht.eventually_lt_const (show 2*√(Z-partialZ j) < error j from
    lt_add_of_pos_right _ (by unfold u; positivity))).mono (fun _ hk => hk.le)

theorem transfer (H : Inputs X) (j : ℕ) :
    ∀ᶠ k in atTop, ∀ s : Finset (Fin (X k).d),
      |(tilted (X k) j (H.pos k)).mass s - (s.card:ℝ)/(X k).d| ≤ error j := by
  filter_upwards [eventual_error H j] with k hk
  exact fun s => (deviation _ _ _ s).trans hk

/-- End-to-end removal of harmonic weights for the pair, with the
separate mollified and projection estimates of §§12 and 14 supplied for
the explicit tilted laws. The local sets P may depend on the truncation. -/
theorem ordinary (R : ℕ → Pair) (H : Inputs (fun k => (R k).F))
    (hpair : ∀ j : ℕ, 0 < j → ∃ P : Finset ℕ,
      Joint.Obligations R (fun k => tilted (R k).F j (H.pos k)) P) :
    1 / 10^16 ≤ liminf (fun k => ((R k).simultaneous.card : ℝ) / (R k).F.d) atTop := by
  have hs : Tendsto (fun j : ℕ => j+1) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_succ k) tendsto_id
  refine Pair.ordinary (μ := fun j k => tilted (R k).F (j+1) (H.pos k)) ?_
    (error_limit.comp hs) ?_
  · intro j
    obtain ⟨P,hP⟩ := hpair (j+1) (Nat.succ_pos _)
    exact Joint.hasMoments R _ P hP
  · intro j
    filter_upwards [transfer H (j+1)] with k hk
    intro s
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (hk s))

end QuadraticTwists.Arithmetic.Transfer

namespace QuadraticTwists.Arithmetic.Transfer
open TraceError Sieve Real Filter Topology Finset

/-! ## Specializing the external trace and second-moment estimates -/

def inside (m : ℕ) := Finset.Ioo (-2*((m:ℤ)+1)) (2*((m:ℤ)+1))
def angle (m : ℕ) (t : ℤ) := Real.arccos ((t:ℝ) / (2*((m:ℝ)+1)))
def elliptic (H : ℤ → ℝ) (m : ℕ) (t : ℤ) :=
  H (4*((m:ℤ)+1)^2 - t^2) / (((m:ℝ)+1)*Real.sin (angle m t))
def divisorSum (m : ℕ) := ((m+1)^2).divisors
def ratio (F : Population) (m d : ℕ) := ((d:ℝ)/((m:ℝ)+1))^(2*F.halfWeight-1)
def signDiv (m d : ℕ) : ℝ := if m+1 < d then 1 else if d < m+1 then -1 else 0

/-- A normalized square-index Eichler–Selberg formula, with the divisor
and hyperbolic terms kept separate. For the Popa–Zagier form this uses
the conjugate root formula in the elliptic range, and the pairing
t = ±(d+d') with dd' = (m+1)^2 in the exterior range. These
identifications are included in the input. -/
def EichlerSelberg (X : ℕ → Population) (H : ℤ → ℝ) : Prop :=
  ∀ m : ℕ, ∀ᶠ k in atTop,
    2 * (∑ i, index (X k) m i) + (∑ d ∈ divisorSum m, ratio (X k) m d) =
    height (X k)/6 * u m -
      (∑ t ∈ inside m, elliptic H m t * Real.sin (height (X k) * angle m t)) +
      ∑ d ∈ divisorSum m, signDiv m d * ratio (X k) m d

theorem cancel_large (F : Population) (m d : ℕ) :
    |signDiv m d * ratio F m d - ratio F m d| ≤ 2 := by
  by_cases h : m+1 < d
  · simp [signDiv,h]
  have hd : (d:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast le_of_not_gt h
  have hn : 0 ≤ ratio F m d := by unfold ratio; positivity
  have ht : ratio F m d ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr hd)
  simp only [signDiv, if_neg h]
  split <;> rw [abs_le] <;> constructor <;> linarith

theorem eichler_bound {X : ℕ → Population} {H : ℤ → ℝ}
    (h : EichlerSelberg X H) : TraceBound X := by
  intro m
  let S := ∑ t ∈ inside m, |elliptic H m t|
  let U := ∑ _ ∈ divisorSum m, (2:ℝ)
  refine ⟨(U+S)/2,?_⟩
  filter_upwards [h m] with k hk
  have hs : |∑ t ∈ inside m, elliptic H m t * Real.sin (height (X k) * angle m t)| ≤ S := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hu : |(∑ d ∈ divisorSum m, signDiv m d * ratio (X k) m d) -
      (∑ d ∈ divisorSum m, ratio (X k) m d)| ≤ U := by
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => cancel_large (X k) m d)
  rw [abs_le] at hu hs ⊢
  constructor <;> linarith only [hu.1,hu.2,hs.1,hs.2,hk]

theorem Z_pos : 0 < Z := by
  have hl : 1 ≤ Z := by
    apply ge_of_tendsto Z_limit
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hh : (u 0)^2 ≤ partialZ n := single_le_sum (f := fun m => u m ^ 2)
      (fun m _ => sq_nonneg _) (mem_range.mpr hn)
    simpa [u] using hh
  linarith

/-- The normalization formula and the positive second moment in
Lau–Wu, Proposition 6.1 (m = z = 2) with its Euler product evaluated.
The supplied L carries the symmetric-square L-values at one. -/
structure SymmetricSquare (X : ℕ → Population)
    (L : ∀ k, Fin (X k).d → ℝ) : Prop where
  norm : ∀ k i, weight (X k) i * L k i = c (X k)*Z
  moment : Tendsto (fun k => mean (X k) (fun i => L k i ^ 2)) atTop (𝓝 (Z^3))

theorem scaled_square {X : ℕ → Population} {L : ∀ k, Fin (X k).d → ℝ}
    (hp : ∀ k i, 0 < weight (X k) i) (h : SymmetricSquare X L) :
    Tendsto (fun k => mean (X k) (fun i => W (X k) i ^ 2)) atTop (𝓝 Z) := by
  have hz := Z_pos
  have ht := h.moment.div_const (Z^2)
  rw [show Z^3 / Z^2 = Z by field_simp; ring] at ht
  apply ht.congr
  intro k
  unfold mean
  rw [Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  have he : W (X k) i = L k i / Z := by
    unfold W
    rw [div_eq_div_iff (hp k i).ne' hz.ne',mul_comm (L k i),h.norm]
  dsimp only
  rw [he,div_pow,mul_div_assoc]

theorem inputs {X : ℕ → Population} {L : ∀ k, Fin (X k).d → ℝ} {H : ℤ → ℝ}
    (grow : Tendsto (fun k => height (X k)) atTop atTop)
    (hp : ∀ k i, 0 < weight (X k) i)
    (petersson : ∀ m l : ℕ, Tendsto (fun k =>
      mean (X k) (fun i => index (X k) m i * index (X k) l i)) atTop
      (𝓝 (if m = l then 1 else 0)))
    (trace : EichlerSelberg X H) (sym : SymmetricSquare X L) :
    Inputs X := ⟨grow,hp,petersson,eichler_bound trace,scaled_square hp sym⟩

end QuadraticTwists.Arithmetic.Transfer

namespace QuadraticTwists.Arithmetic.Transfer
open TraceError Sieve Real Filter Topology Finset

theorem total_adequate {X : ℕ → Population} (H : Inputs X) {N : ℕ} (hN : 0 < N) :
    ∀ᶠ k in atTop, 1/2 < total (X k) N := by
  have hl : Tendsto (fun k => mean (X k) (observable (X k) N)) atTop (𝓝 1) := by
    have ht := tendsto_finset_sum (range N) fun m _ => (H.gram 0 m).const_mul (u m)
    simp only [index_zero,one_mul,mul_ite,mul_zero,mul_one] at ht
    simp only [Finset.sum_ite_eq,if_pos (mem_range.mpr hN),show u 0 = 1 by simp [u]] at ht
    apply ht.congr
    intro k
    unfold mean observable
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  filter_upwards [hl.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with k hk
  exact hk.trans_le (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (le_max_left _ _) (H.pos k i).le)

end QuadraticTwists.Arithmetic.Transfer

namespace QuadraticTwists.Arithmetic.Transfer
open TraceError Sieve Real Filter Topology Finset

def localW (F : Population) (P : Finset ℕ) (i : Fin F.d) :=
  ∏ p ∈ P, (1+1/(p:ℝ)) / ((1+1/(p:ℝ))^2 - eigen F i p ^ 2 / p)

def localZ (P : Finset ℕ) := ∏ p ∈ P, (1-1/(p:ℝ)^2)⁻¹

def part (F : Population) (s : Finset ℕ) (i : Fin F.d) :=
  ∑ m ∈ s, u m * index F m i

def ms (F : Population) (U : Fin F.d → ℝ) :=
  mean F fun i => (U i-W F i)^2

variable {X : ℕ → Population}

/-- Analogue for arbitrary finite sets of square indices, e.g. the
truncations of the expansion over integers supported at P. -/
theorem finite_ms (h : Inputs X) (s : Finset ℕ) :
    Tendsto (fun k => ms (X k) (part (X k) s)) atTop (𝓝 (Z - ∑ m ∈ s, u m ^ 2)) := by
  have hu : Tendsto (fun k => mean (X k) (fun i => W (X k) i * part (X k) s i))
      atTop (𝓝 (∑ m ∈ s, u m ^ 2)) := by
    have ht := tendsto_finset_sum s (fun m _ => (mixed_limit h m).const_mul (u m))
    simp only [sq]
    apply ht.congr
    intro k
    unfold mean part
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun m _ => sum_congr rfl fun i _ => by ring
  have hv : Tendsto (fun k => mean (X k) (fun i => part (X k) s i ^ 2))
      atTop (𝓝 (∑ m ∈ s, u m ^ 2)) := by
    have he (k : ℕ) : mean (X k) (fun i => part (X k) s i ^ 2) =
        ∑ m ∈ s, ∑ l ∈ s,
          u m * u l * mean (X k) (fun i => index (X k) m i * index (X k) l i) := by
      unfold mean part
      simp only [sq,sum_mul,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring
    simp_rw [he]
    refine tendsto_finset_sum _ fun m hm => ?_
    have hl := tendsto_finset_sum s (fun l _ => (h.gram m l).const_mul (u m * u l))
    simpa [mul_ite,hm,sq] using hl
  have ht := (h.square.add hv).sub (hu.const_mul 2)
  rw [show ∀ r : ℝ, Z + r - 2*r = Z-r by intro r; ring] at ht
  apply ht.congr
  intro k
  unfold ms mean
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem comparison (F : Population) (hp : ∀ i, 0 < weight F i) (U V : Fin F.d → ℝ)
    {C e : ℝ} (he : 0 ≤ e) (hu : ∀ i, |U i| ≤ C) (hv : ∀ i, |V i| ≤ C)
    (h : ∀ i, |U i - V i| ≤ e) :
    |ms F U - ms F V| ≤ e * (2*C*(∑ i,weight F i) + 2*(c F*F.d)) := by
  have hn (i) : 0 ≤ W F i :=
    div_nonneg (div_nonneg (by norm_num) (height_pos F).le) (hp i).le
  have hb (i) : |weight F i*(U i-W F i)^2 - weight F i*(V i-W F i)^2| ≤
      e*(2*C*weight F i + 2*c F) := by
    rw [← mul_sub,show (U i-W F i)^2 - (V i-W F i)^2 =
      (U i-V i)*(U i+V i-2*W F i) by ring,abs_mul, abs_of_pos (hp i),abs_mul]
    have hi : |U i+V i-2*W F i| ≤ 2*C + 2*W F i := by
      obtain ⟨u₁,u₂⟩ := abs_le.mp (hu i)
      obtain ⟨v₁,v₂⟩ := abs_le.mp (hv i)
      rw [abs_le]
      constructor <;> linarith [hn i]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul (h i) hi (abs_nonneg _) he) (hp i).le).trans
    rw [← wm F hp i]
    exact le_of_eq (by ring)
  unfold ms mean
  rw [← sum_sub_distrib]
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hb i)).trans ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)


/-- The remaining local Euler-series obligation. Both assertions involve
only individual eigenforms and scalar finite sums, with no harmonic
averages or arithmetic success events. -/
structure EulerExpansion (X : ℕ → Population) (P : Finset ℕ) where
  trunc : ℕ → Finset ℕ
  C : ℝ
  nonneg : 0 ≤ C
  bounded : ∀ k i, |localW (X k) P i| ≤ C
  boundedTrunc : ∀ j k i, |part (X k) (trunc j) i| ≤ C
  err : ℕ → ℝ
  pos : ∀ j, 0 ≤ err j
  limit : Tendsto err atTop (𝓝 0)
  approx : ∀ j k i, |localW (X k) P i - part (X k) (trunc j) i| ≤ err j
  geometric : Tendsto (fun j => ∑ m ∈ trunc j, u m ^ 2) atTop (𝓝 (localZ P))

/-- The exact Euler-product version of Lemma 11.1, once the local
Chebyshev expansions have been instantiated. -/
theorem lemma11_1 (h : Inputs X) (P : Finset ℕ) (E : EulerExpansion X P) :
    Tendsto (fun k => ms (X k) (localW (X k) P)) atTop (𝓝 (Z-localZ P)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun j => E.err j * (4*E.C+4)) atTop (𝓝 0) := by
    simpa using E.limit.mul_const (4*E.C+4)
  have hp : 0 < ε/3 := by positivity
  obtain ⟨j,hj,hj'⟩ := ((ht.eventually_lt_const hp).and
    ((Metric.tendsto_nhds.mp E.geometric) _ hp)).exists
  have hfin := Metric.tendsto_nhds.mp (finite_ms h (E.trunc j)) _ hp
  filter_upwards [hfin,(harmonic_mass h).eventually_lt_const (by norm_num : (1:ℝ)<2),
      (dimension h).eventually_lt_const (by norm_num : (1:ℝ)<2)] with k hk hw hd
  have hc := comparison (X k) (h.pos k) _ _ (E.pos j)
    (E.bounded k) (E.boundedTrunc j k) (E.approx j k)
  have hb : 2*E.C*(∑ i,weight (X k) i) + 2*(c (X k)*(X k).d) ≤ 4*E.C+4 := by
    linarith only [hd,mul_le_mul_of_nonneg_left hw.le E.nonneg]
  have hr := (hc.trans (mul_le_mul_of_nonneg_left hb (E.pos j))).trans_lt hj
  rw [Real.dist_eq] at hj' hk ⊢
  rw [abs_lt] at hj' hk hr ⊢
  constructor <;> linarith

end QuadraticTwists.Arithmetic.Transfer

namespace QuadraticTwists.Arithmetic.Transfer
open TraceError Sieve Real Filter Topology Finset

theorem transfer_event {X : ℕ → Population} (H : Inputs X)
    (s : ∀ k, Finset (Fin (X k).d)) (b : ℝ)
    (ht : ∀ N : ℕ, 0 < N → b ≤ liminf (fun k =>
      (tilted (X k) N (H.pos k)).mass (s k)) atTop) :
    b ≤ liminf (fun k => ((s k).card : ℝ)/(X k).d) atTop := by
  have hn (k : ℕ) : (0:ℝ) ≤ ((s k).card:ℝ)/(X k).d := by positivity
  have hu (k : ℕ) : ((s k).card:ℝ)/(X k).d ≤ 1 := by
    rw [← uniform_mass]
    exact Law.mass_le_one _ _
  apply (le_liminf_iff (isCoboundedUnder_ge_of_eventually_le _ (Eventually.of_forall hu))
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall hn))).mpr
  intro p hp
  obtain ⟨N,hN,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (error_limit.eventually_lt_const (sub_pos.mpr hp))).exists
  let ν := fun k => tilted (X k) N (H.pos k)
  have he' : ∀ᶠ k in atTop, p + error N < (ν k).mass (s k) :=
    (le_liminf_iff (isCoboundedUnder_ge_of_eventually_le _
      (Eventually.of_forall fun k => (ν k).mass_le_one (s k)))
      (isBoundedUnder_of_eventually_ge
        (Eventually.of_forall fun k => (ν k).mass_nonneg (s k)))).mp
        (ht N hN) _ (by linarith)
  filter_upwards [he',transfer H N] with k hk hk'
  have hv : (ν k).mass (s k) - ((s k).card : ℝ)/(X k).d ≤ error N :=
    (le_abs_self _).trans (hk' (s k))
  linarith

theorem single (J : ℕ → Instance) (H : Inputs (fun k => (J k).F))
    {δ M : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q : ℝ) ≤ M * K (J k) ^ δ)
    (hraw : ∀ N : ℕ, 0 < N → ∃ P : Finset ℕ, ∀ a : ℝ, 0 < a → a < (1-2*δ)/3 →
      RawEstimates J (fun k => tilted (J k).F N (H.pos k)) P a) :
    (1-2*δ)/(4+δ) ≤ liminf (fun k =>
      ((univ.filter (fun i => (J k).X.central i ≠ 0)).card : ℝ)/(J k).F.d) atTop := by
  apply transfer_event H (fun k => univ.filter (fun i => (J k).X.central i ≠ 0)) _
  intro N hN
  obtain ⟨P,hP⟩ := hraw N hN
  have hn := Sieve.nonvanishing J (fun k => tilted (J k).F N (H.pos k)) P hd hd' hm hw hq hP
  unfold Moments.Family.mass Moments.Family.mean at hn
  simpa [Law.mass,Finset.sum_filter,Sieve.nonzero,Instance.family,mul_ite] using hn

end QuadraticTwists.Arithmetic.Transfer
