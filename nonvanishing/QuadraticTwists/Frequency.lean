import QuadraticTwists.FiniteWindow
import QuadraticTwists.Saddle
import Mathlib.Analysis.PSeries

/-! # The retained scales and nonstationary frequencies in §5 -/
noncomputable section
namespace QuadraticTwists.Frequency
open Real Finset Filter Topology MeasureTheory
open Arithmetic (Instance)
open Arithmetic.Petersson (B B_pos)
open Arithmetic.Sieve (K)
open Arithmetic.DyadicTail (Removed)
open scoped Classical

def angular (v M N c : ℝ) := 4*π*√(v*M*N)/c
def step (M c q : ℝ) := 2*π*(M/(c*q))
def cost : ℝ := (4*B)^2
theorem cost_pos : 0 < cost := by have := B_pos; unfold cost; positivity

structure Scales (k q v M N c η ξ : ℝ) : Prop where
  hk : 1 ≤ k
  hq : 1 ≤ q
  hv : 0 < v
  hm : 0 < M
  hn : 0 < N
  hc : 1 ≤ c
  gap : 2*ξ < η
  conductor : q^2*v ≤ k^(1-η)
  upper₁ : M ≤ k*q*k^ξ
  upper₂ : N ≤ k*q*k^ξ
  keep : c*k ≤ 4*B*√(v*M*N)

variable {k q v M N c η ξ : ℝ}

theorem of_retained (J : Instance) {Q r : ℕ} (hQ : 0 < Q) (hr : 0 < r)
    (hm : 0 < M) (hn : 0 < N) (hξ : 2*ξ < η)
    (hq : (Q:ℝ)^2*r ≤ K J^(1-η)) (j : ℕ)
    (h : ¬ Removed J r (K J * Q) ξ M N j) :
    Scales (K J) Q r M N (↑(j+1:ℕ)) η ξ := by
  unfold Removed at h
  push_neg at h
  exact ⟨(Arithmetic.Sieve.weight_gt J).le,by exact_mod_cast hQ,by exact_mod_cast hr,
    hm,hn,by exact_mod_cast Nat.succ_pos j,hξ,hq,h.1.le,h.2.1.le,h.2.2.le⟩

theorem swap (h : Scales k q v M N c η ξ) : Scales k q v N M c η ξ := by
  refine ⟨h.hk,h.hq,h.hv,h.hn,h.hm,h.hc,h.gap,h.conductor,h.upper₂,h.upper₁,?_⟩
  rw [mul_right_comm v]
  exact h.keep

theorem angle_bounds (h : Scales k q v M N c η ξ) :
    π*k/B ≤ angular v M N c ∧
    angular v M N c ≤ 4*π*(k^(1+ξ)*√(q^2*v)) ∧
    k^(1+ξ)*√(q^2*v) ≤ k^(3/2:ℝ) := by
  have hk := zero_lt_one.trans_le h.hk
  have hc := zero_lt_one.trans_le h.hc
  have hq := zero_lt_one.trans_le h.hq
  have hv := h.hv
  have hb := B_pos
  refine ⟨?_,?_,?_⟩
  · rw [angular,div_le_div_iff₀ hb hc]
    linarith [mul_le_mul_of_nonneg_left h.keep Real.pi_pos.le]
  · unfold angular
    refine (div_le_self (by have := h.hm; have := h.hn; positivity) h.hc).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ q^2*v),Real.rpow_add hk,Real.rpow_one]
    have hh := mul_le_mul h.upper₁ h.upper₂ h.hn.le (by positivity)
    linarith [mul_le_mul_of_nonneg_left hh hv.le]
  · rw [Real.sqrt_eq_rpow]
    have hz := Real.rpow_le_rpow (by positivity : 0 ≤ q^2*v) h.conductor
      (show (0:ℝ) ≤ 1/2 by norm_num)
    apply (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ k^(1+ξ))).trans
    rw [← Real.rpow_mul hk.le,← Real.rpow_add hk]
    exact Real.rpow_le_rpow_of_exponent_le h.hk (by linarith [h.gap])

theorem spacing (h : Scales k q v M N c η ξ) :
    k^(η-ξ)*c ≤ cost * (M/(c*q)) := by
  have hk := zero_lt_one.trans_le h.hk
  have hc := zero_lt_one.trans_le h.hc
  have hq := zero_lt_one.trans_le h.hq
  have hv := h.hv
  have hm := h.hm
  have hn := h.hn
  have e := pow_le_pow_left₀ (by positivity) h.keep 2
  rw [mul_pow (4*B),Real.sq_sqrt (by positivity : 0 ≤ v*M*N)] at e
  have hs : (k*c)^2 ≤ cost * v * M * (k*q*k^ξ) := by
    calc
      _ = (c*k)^2 := by ring
      _ ≤ _ := e
      _ = cost * v * M * N := by unfold cost; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h.upper₂
        (mul_nonneg (mul_nonneg cost_pos.le hv.le) hm.le)
  have he : k^(η-ξ)*k^(1-η)*k*k^ξ = k^2 := by
    rw [← Real.rpow_add hk,← Real.rpow_add_one hk.ne',← Real.rpow_add hk,
      show η-ξ+(1-η)+1+ξ = 2 by ring,Real.rpow_two]
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < v*q*k*k^ξ by positivity)
  calc
    _ = k^(η-ξ)*(q^2*v)*k*k^ξ*c^2 := by ring
    _ ≤ k^(η-ξ)*k^(1-η)*k*k^ξ*c^2 := by gcongr; exact h.conductor
    _ = (k*c)^2 := by rw [he,mul_pow]
    _ ≤ _ := hs
    _ = _ := by ring


theorem step_bound (h : Scales k q v M N c η ξ) :
    k^(η-ξ) ≤ cost * step M c q := by
  have hc := zero_lt_one.trans_le h.hc
  have hq := zero_lt_one.trans_le h.hq
  have hm := h.hm
  have hk := zero_lt_one.trans_le h.hk
  apply (le_mul_of_one_le_right (by positivity) h.hc).trans
  apply (spacing h).trans
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity)
    (show 1 ≤ 2 * π by linarith [Real.two_le_pi])) cost_pos.le

theorem unit_spacing (hg : ξ < η) : ∀ᶠ k : ℝ in atTop,
    ∀ q v M N c, Scales k q v M N c η ξ → 1 ≤ step M c q ∧ 1 ≤ step N c q := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hg)).eventually
    (eventually_ge_atTop cost)] with k hk
  intro q v M N c h
  constructor
  · apply le_of_mul_le_mul_left _ cost_pos
    rw [mul_one]
    exact hk.trans (step_bound h)
  · apply le_of_mul_le_mul_left _ cost_pos
    rw [mul_one]
    exact hk.trans (step_bound (swap h))

def radius (A B : ℝ) := max |A| |B|
def bad (C A B : ℝ) : Prop :=
  8*C ≤ radius A B ∨ A*B ≤ 0 ∨ 8*|A| ≤ |B| ∨ 8*|B| ≤ |A|

def band (p : ℝ × ℝ) : Prop := (1/2:ℝ) ≤ exp p.1 ∧ exp p.1 ≤ 2 ∧
    (1/2:ℝ) ≤ exp p.2 ∧ exp p.2 ≤ 2

def vector (d : ℝ × ℝ) := d = (1,0) ∨ d = (0,1) ∨ d = (1,-1)
def center (p : ℝ × ℝ) := (p.1+p.2)/2
def phase (C A B t ν : ℝ) (p : ℝ × ℝ) :=
    C*sin t * exp (center p) - A*exp p.1 - B*exp p.2 - ν*t
def terms (C A B t : ℝ) (d p : ℝ × ℝ) (n : ℕ) :=
    C*sin t * center d ^ n * exp (center p) -
      A * d.1^n * exp p.1 - B * d.2^n * exp p.2

def slice (p d : ℝ × ℝ) (s : ℝ) : ℝ × ℝ := (p.1+s*d.1,p.2+s*d.2)
theorem exponential_term (a b h : ℝ) (n : ℕ) :
    HasDerivAt (fun s : ℝ => a*h^n * exp (b+s*h)) (a*h^(n+1)*exp b) 0 := by
  convert ((((hasDerivAt_id' (0:ℝ)).mul_const h).const_add b).exp.const_mul (a*h^n)) using 1
  rw [zero_mul,add_zero]
  ring

theorem dphase (C A B t ν : ℝ) (p d : ℝ × ℝ) :
    HasDerivAt (fun s : ℝ => phase C A B t ν (slice p d s))
      (terms C A B t d p 1) 0 := by
  have e (s : ℝ) : center (slice p d s) = center p + s*center d := by
    simp only [center,slice]; ring
  simp only [phase,e]
  simpa only [terms,zero_add,pow_zero,mul_one,slice] using
    ((((exponential_term (C*sin t) (center p) (center d) 0).sub
       (exponential_term A p.1 d.1 0)).sub
       (exponential_term B p.2 d.2 0)).sub_const (ν*t))

theorem dterms (C A B t : ℝ) (p d : ℝ × ℝ) (n : ℕ) :
    HasDerivAt (fun s : ℝ => terms C A B t d (slice p d s) n)
      (terms C A B t d p (n+1)) 0 := by
  have e (s : ℝ) : center (slice p d s) = center p + s*center d := by
    simp only [center,slice]; ring
  simp only [terms,e]
  simpa only [terms,slice] using
    (((exponential_term (C*sin t) (center p) (center d) n).sub
       (exponential_term A p.1 d.1 n)).sub
       (exponential_term B p.2 d.2 n))




theorem center_le {p : ℝ × ℝ} (hp : band p) : exp (center p) ≤ 2 := by
  have h : center p ≤ max p.1 p.2 := by
    unfold center
    linarith [le_max_left p.1 p.2,le_max_right p.1 p.2]
  exact (Real.exp_le_exp.mpr h).trans (by rw [max_def]; split; exact hp.2.2.2; exact hp.2.1)

variable {C A B : ℝ}

theorem term_bound {R U z t : ℝ} (ha : |U| ≤ R) (hz : |z| ≤ 1)
    (ht : exp t ≤ 2) (n : ℕ) : |U * z^n * exp t| ≤ 2*R := by
  rw [abs_mul,abs_mul,abs_pow,abs_of_pos (Real.exp_pos _),mul_comm (2:ℝ)]
  exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg U)
    (pow_le_one₀ (abs_nonneg _) hz)).trans ha) ht (Real.exp_pos _).le ((abs_nonneg _).trans ha)

def Regular (C A B : ℝ) (d : ℝ × ℝ) :=
  vector d ∧ ∀ t p, band p →
    radius A B / 4 ≤ |terms C A B t d p 1| ∧
    ∀ n : ℕ, |terms C A B t d p (n+1)| ≤ 6*radius A B

theorem small_z {x y : ℝ} (hx : 1/2 ≤ x) (hx' : x ≤ 2)
    (hy : 1/2 ≤ y) (hy' : y ≤ 2)
    (h : A*B ≤ 0 ∨ 8*|A| ≤ |B| ∨ 8*|B| ≤ |A|) :
    radius A B/4 ≤ |A*x-B*y| := by
  have ax := le_abs_self A
  have ax' := neg_le_abs A
  have bx := le_abs_self B
  have bx' := neg_le_abs B
  have h₁ : |A| / 2 ≤ |A*x| := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ x by linarith)]
    nlinarith [abs_nonneg A]
  have h₂ : |B| / 2 ≤ |B*y| := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ y by linarith)]
    nlinarith [abs_nonneg B]
  have h₃ : |A*x| ≤ 2*|A| := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ x by linarith)]
    nlinarith [abs_nonneg A]
  have h₄ : |B*y| ≤ 2*|B| := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ y by linarith)]
    nlinarith [abs_nonneg B]
  have h₅ := abs_sub_abs_le_abs_sub (A*x) (B*y)
  have h₆ := abs_sub_abs_le_abs_sub (B*y) (A*x)
  rw [abs_sub_comm (B*y)] at h₆
  rcases h with h|h|h
  · have h₇ : |A*x| + |B*y| ≤ |A*x-B*y| := by
      have he : (A*x)*(B*y) ≤ 0 := by
        rw [mul_mul_mul_comm]
        exact mul_nonpos_of_nonpos_of_nonneg h (mul_nonneg (by linarith) (by linarith))
      rcases mul_nonpos_iff.mp he with h|h
      · rw [abs_of_nonneg h.1,abs_of_nonpos h.2,abs_of_nonneg (by linarith [h.1,h.2])]
        linarith
      · rw [abs_of_nonpos h.1,abs_of_nonneg h.2,abs_of_nonpos (by linarith [h.1,h.2])]
        linarith
    unfold radius; rw [max_def]; split <;> linarith
  · unfold radius; rw [max_def]; split <;> linarith
  · unfold radius; rw [max_def]; split <;> linarith


theorem direction (hC : 0 ≤ C) (h : bad C A B) : ∃ d, Regular C A B d := by
  have ha : |A| ≤ radius A B := le_max_left |A| |B|
  have hb : |B| ≤ radius A B := le_max_right |A| |B|
  let R := radius A B
  have hr : 0 ≤ R := (abs_nonneg A).trans ha
  have ht {U z x s : ℝ} (hu : |U| = R) (hx : 1/2 ≤ x)
      (hz : |z| ≤ 2*R/8) (hs : s = z - U*x) : R/4 ≤ |s| := by
    rw [hs,abs_sub_comm]
    have he := abs_sub_abs_le_abs_sub (U*x) z
    rw [abs_mul,hu,abs_of_nonneg (show 0 ≤ x by linarith)] at he
    nlinarith
  have up {t : ℝ} {p d : ℝ × ℝ} {n : ℕ} (hp : band p) (hd : vector d)
      (h₀ : |C*sin t * center d^(n+1) * exp (center p)| ≤ 2*R) :
      |terms C A B t d p (n+1)| ≤ 6*R := by
    have hx : |d.1| ≤ 1 := by rcases hd with rfl|rfl|rfl <;> norm_num
    have hy : |d.2| ≤ 1 := by rcases hd with rfl|rfl|rfl <;> norm_num
    unfold terms
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_sub _ _) (term_bound hb hy hp.2.2.2 _)).trans
    linarith [term_bound (show |A| ≤ R from ha) hx hp.2.1 (n+1)]
  rcases h with h|h
  · have hrad (t : ℝ) (p d : ℝ × ℝ) (hp : band p) (hd : vector d) (n : ℕ) :
        |C*sin t * center d^n * exp (center p)| ≤ 2*(R/8) := by
      have h₀ : |C*sin t| ≤ R/8 := by
        rw [abs_mul,abs_of_nonneg hC]
        exact (mul_le_of_le_one_right hC (abs_sin_le_one _)).trans (by unfold R; linarith)
      exact term_bound h₀ (by rcases hd with rfl|rfl|rfl <;> norm_num [center,abs_div]) (center_le hp) _
    rcases le_total |A| |B| with hh|hh
    · have hd : vector (0,1) := Or.inr (Or.inl rfl)
      refine ⟨_,hd,fun t p hp => ⟨?_,fun n => up hp hd (by linarith [hrad t p _ hp hd (n+1)])⟩⟩
      have e := hrad t p _ hp hd 1
      apply ht (z := C*sin t * center (0,1)^1 * exp (center p))
        (show |B| = R by exact (max_eq_right hh).symm) hp.2.2.1 (by linarith)
      simp [terms]
    · have hd : vector (1,0) := Or.inl rfl
      refine ⟨_,hd,fun t p hp => ⟨?_,fun n => up hp hd (by linarith [hrad t p _ hp hd (n+1)])⟩⟩
      have e := hrad t p _ hp hd 1
      apply ht (z := C*sin t * center (1,0)^1 * exp (center p))
        (show |A| = R by exact (max_eq_left hh).symm) hp.1 (by linarith)
      simp [terms]
  · have hd : vector (1,-1) := Or.inr (Or.inr rfl)
    refine ⟨_,hd,fun t p hp => ⟨?_,fun n => up hp hd ?_⟩⟩
    · rw [show terms C A B t (1,-1) p 1 = -(A*exp p.1-B*exp p.2) by
          norm_num [terms,center]; ring,abs_neg]
      exact small_z hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 h
    · simp only [show center (1,-1) = 0 by norm_num [center],
        zero_pow (Nat.succ_ne_zero _),mul_zero,zero_mul,abs_zero]
      linarith


/-- The sequence g n is the nth directional derivative. -/
def Jet (d : ℝ × ℝ) (g : ℕ → ℝ × ℝ → ℝ) : Prop :=
  ∀ n p, HasDerivAt (fun s => g n (slice p d s)) (g (n+1) p) 0

def amplitude (W : ℝ × ℝ → ℂ) (D : ℕ → ℝ) : Prop :=
  (∀ p, W p ≠ 0 → band p) ∧ ∀ d, vector d →
  ∃ g : ℕ → ℝ × ℝ → ℂ, g 0 = W ∧
    (∀ n p, HasDerivAt (fun s => g n (slice p d s)) (g (n+1) p) 0) ∧
    ∀ n p, ‖g n p‖ ≤ D n

def oscillate (W : ℝ × ℝ → ℂ) (φ : ℝ × ℝ → ℝ) :=
  ∫ p, W p * Saddle.wave (φ p)

/-- Uniform repeated integration by parts along a constant direction
on a fixed compact set. The derivative hypotheses concern the phase
along each line, unrelated to the parameters of the application. -/
def Nonstationary : Prop :=
  ∀ (D : ℕ → ℝ) (s : ℝ), 0 < s → ∃ L : ℝ, 0 < L ∧
    ∀ (W : ℝ × ℝ → ℂ), amplitude W D → ∀ d, vector d →
    ∀ g, Jet d g → ∀ R : ℝ, 1 ≤ R →
    (∀ p, band p → R/4 ≤ |g 1 p| ∧ ∀ n, |g (n+1) p| ≤ 6*R) →
    ‖oscillate W (g 0)‖ ≤ L * R^(-s)

def jets (C A B t ν : ℝ) (d : ℝ × ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => phase C A B t ν
  | n+1 => fun p => terms C A B t d p (n+1)

theorem jet_phase (C A B t ν : ℝ) (d : ℝ × ℝ) : Jet d (jets C A B t ν d) := by
  rintro (_|n) p
  · exact dphase C A B t ν p d
  · exact dterms C A B t p d (n+1)

def integral (W : ℝ × ℝ → ℂ) (C A B ν : ℝ) :=
  ∫ t in -π..π, oscillate W (phase C A B t ν)

theorem decay (H : Nonstationary) (D : ℕ → ℝ) (s : ℝ) (hs : 0 < s) :
    ∃ L : ℝ, 0 < L ∧ ∀ W, amplitude W D →
      ∀ C A B ν : ℝ, 0 ≤ C → 1 ≤ radius A B → bad C A B →
      ‖integral W C A B ν‖ ≤ L * (radius A B)^(-s) := by
  obtain ⟨L,hL,h⟩ := H D s hs
  refine ⟨2*π*L,by positivity,?_⟩
  intro W hW C A B ν hC hr hb
  obtain ⟨d,hd⟩ := direction hC hb
  have he (t : ℝ) (_ : t ∈ Set.uIoc (-π) π) :
      ‖oscillate W (phase C A B t ν)‖ ≤ L * (radius A B)^(-s) :=
    h W hW d hd.1 _ (jet_phase C A B t ν d) _ hr (hd.2 t)
  apply (intervalIntegral.norm_integral_le_of_norm_le_const he).trans_eq
  rw [abs_of_nonneg (by linarith [Real.pi_pos] : 0 ≤ π - -π)]
  ring


def weight (m : ℤ) : ℝ := 1/(1+(m:ℝ)^2)
def envelope (z : ℤ × ℤ) := weight z.1 * weight z.2

theorem weight_nonneg : 0 ≤ weight := fun m => by
  simp only [Pi.zero_apply,weight]
  positivity

theorem weight_sum : Summable weight := by
  have h : Summable (fun m : ℤ => 1 / (m:ℝ)^2) :=
    Real.summable_one_div_int_pow.mpr (by decide)
  have e : Summable (fun m : ℤ => if m = 0 then (1:ℝ) else 0) :=
    (hasSum_ite_eq 0 1).summable
  apply Summable.of_nonneg_of_le weight_nonneg _ (e.add h)
  intro m
  by_cases hm : m = 0
  · simp [hm,weight]
  rw [if_neg hm,zero_add,weight]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem envelope_sum : Summable envelope :=
  weight_sum.mul_of_nonneg weight_sum weight_nonneg weight_nonneg

theorem pair_bound {R : ℝ} (hR : 1 ≤ R) (m : ℤ) (hm : |(m:ℝ)| ≤ R) :
    1 ≤ 2*R^2*weight m := by
  rw [weight,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
  have h₀ := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs] at h₀
  nlinarith

theorem tail_major {R α L : ℝ} (hR : 1 ≤ R) (hk : 1 ≤ k) (hl : 0 ≤ L)
    (hα : 0 < α) (hL : 0 < C) (hc : k^α ≤ R)
    (z : ℤ × ℤ) (hx : |(z.1:ℝ)| ≤ R) (hy : |(z.2:ℝ)| ≤ R) :
    C * R^(-(L/α+4)) ≤ (4*C*k^(-L))*envelope z := by
  have hp := zero_lt_one.trans_le hR
  have hq := zero_lt_one.trans_le hk
  have h₁ := Real.rpow_le_rpow_of_nonpos (by positivity) hc
    (show -(L/α) ≤ 0 by exact neg_nonpos.mpr (by positivity))
  rw [← Real.rpow_mul hq.le,show α * -(L/α) = -L by field_simp; ring] at h₁
  have h₂ := mul_le_mul (pair_bound hR z.1 hx) (pair_bound hR z.2 hy)
    zero_le_one (zero_le_one.trans (pair_bound hR z.1 hx))
  have h₃ : 1 ≤ 4*R^4*envelope z := by
    unfold envelope
    linarith
  rw [show -(L/α+4) = -(L/α) + -(4:ℝ) by ring,Real.rpow_add hp,Real.rpow_neg hp.le 4,
    show R^(4:ℝ) = R^4 by exact_mod_cast Real.rpow_natCast R 4]
  calc
    _ ≤ C * (k^(-L) * (R^4)⁻¹) := by gcongr
    _ ≤ C * (k^(-L) * (R^4)⁻¹) * (4*R^4*envelope z) :=
      le_mul_of_one_le_right (by positivity) h₃
    _ = _ := by field_simp; ring


def R (X Y : ℝ) (z : ℤ × ℤ) := radius (X*z.1) (Y*z.2)
def region (C X Y : ℝ) (z : ℤ × ℤ) := bad C (X*z.1) (Y*z.2)

theorem points {X Y : ℝ} (hx : 1 ≤ X) (hy : 1 ≤ Y) (z : ℤ × ℤ) :
    |(z.1:ℝ)| ≤ R X Y z ∧ |(z.2:ℝ)| ≤ R X Y z := by
  have h (a : ℝ) (h : 1 ≤ a) (z : ℤ) : |(z:ℝ)| ≤ |a*z| := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ a)]
    exact le_mul_of_one_le_left (abs_nonneg _) h
  exact ⟨(h X hx _).trans (le_max_left _ _),(h Y hy _).trans (le_max_right _ _)⟩

theorem radius_ge {X Y t : ℝ} (ht : 0 ≤ t) (hx : t ≤ X) (hy : t ≤ Y)
    (z : ℤ × ℤ) (hz : z ≠ 0) : t ≤ R X Y z := by
  have h {U : ℝ} (hu : t ≤ U) (n : ℤ) (hn : n ≠ 0) : t ≤ |U*n| := by
    rw [abs_mul,abs_of_nonneg (ht.trans hu)]
    apply hu.trans
    apply le_mul_of_one_le_right (ht.trans hu)
    exact_mod_cast (show (1:ℤ) ≤ |n| from Int.add_one_le_of_lt (abs_pos.mpr hn))
  by_cases ha : z.1 = 0
  · have hb : z.2 ≠ 0 := fun hh => hz (Prod.ext ha hh)
    exact (h hy _ hb).trans (le_max_right _ _)
  exact (h hx _ ha).trans (le_max_left _ _)

def square (L : ℝ) :=
  (Icc (-⌈L⌉) ⌈L⌉) ×ˢ (Icc (-⌈L⌉) ⌈L⌉)

theorem in_square {X Y L : ℝ} (hx : 1 ≤ X) (hy : 1 ≤ Y)
    (z : ℤ × ℤ) (hz : R X Y z ≤ L) : z ∈ square L := by
  have bound (n : ℤ) (h : |(n:ℝ)| ≤ R X Y z) : n ∈ Icc (-⌈L⌉) ⌈L⌉ := by
    rw [mem_Icc,← abs_le]
    exact_mod_cast (h.trans hz).trans (Int.le_ceil L)
  exact mem_product.mpr ⟨bound _ (points hx hy z).1,bound _ (points hx hy z).2⟩

theorem square_bound {L : ℝ} (hl : 0 ≤ L) : ((square L).card:ℝ) ≤ (2*L+3)^2 := by
  have hn : 0 ≤ ⌈L⌉ := by exact_mod_cast hl.trans (Int.le_ceil L)
  rw [square,card_product,← sq,Nat.cast_pow]
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  rw [Int.card_Icc,show (⌈L⌉+1 - -⌈L⌉).toNat = 2*⌈L⌉.toNat + 1 by omega]
  push_cast
  have hh : (⌈L⌉.toNat : ℝ) = (⌈L⌉:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
  rw [hh]
  linarith [Int.ceil_lt_add_one L]

theorem shell_count {X Y L : ℝ} (hx : 1 ≤ X) (hy : 1 ≤ Y)
    (hl : 0 ≤ L) (S : Finset (ℤ × ℤ)) (h : ∀ z ∈ S, R X Y z ≤ 2*L) :
    (S.card:ℝ) ≤ (4*L+3)^2 := by
  have hsub : S ⊆ square (2*L) := fun z hz => in_square hx hy z (h z hz)
  rw [show 4*L = 2*(2*L) by ring]
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans (square_bound (by positivity))

theorem power_spacing (hg : ξ < η) : ∀ᶠ k : ℝ in atTop,
    ∀ q v M N c, Scales k q v M N c η ξ →
      k^((η-ξ)/2) ≤ step M c q ∧ k^((η-ξ)/2) ≤ step N c q := by
  have ht := tendsto_rpow_atTop (show 0 < (η-ξ)/2 by linarith)
  filter_upwards [ht.eventually (eventually_ge_atTop cost)] with k hk
  intro q v M N c h
  have hh {X Y : ℝ} (g : Scales k q v X Y c η ξ) : k^((η-ξ)/2) ≤ step X c q := by
    have hp := zero_lt_one.trans_le h.hk
    apply le_of_mul_le_mul_left _ cost_pos
    apply le_trans _ (step_bound g)
    refine (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ k^((η-ξ)/2))).trans_eq ?_
    rw [← Real.rpow_add hp,show (η-ξ)/2+(η-ξ)/2 = η-ξ by ring]
  exact ⟨hh h,hh (swap h)⟩


def retained (C X Y : ℝ) :=
  (square (8*C)).filter fun z => ¬region C X Y z

theorem retained_iff {X Y : ℝ} (hx : 1 ≤ X) (hy : 1 ≤ Y) (z : ℤ × ℤ) :
    z ∈ retained C X Y ↔ ¬region C X Y z := by
  rw [retained,mem_filter]
  exact ⟨And.right,fun h => ⟨in_square hx hy z
    (le_of_not_ge fun h' => h (Or.inl h')),h⟩⟩

theorem survivor {X Y : ℝ} {z : ℤ × ℤ} (h : z ∈ retained C X Y) :
    R X Y z < 8*C ∧ 0 < X*z.1*(Y*z.2) ∧
      |X*z.1| < 8*|Y*z.2| ∧ |Y*z.2| < 8*|X*z.1| := by
  have ht := (mem_filter.mp h).2
  simp only [region,bad,not_or,not_le] at ht
  exact ⟨ht.1,ht.2.1,ht.2.2.2,ht.2.2.1⟩

theorem residual (f : ℤ × ℤ → ℂ) (S : Finset (ℤ × ℤ)) {U : ℝ}
    (h : ∀ z ∉ S, ‖f z‖ ≤ U*envelope z) (hu : 0 ≤ U) :
    Summable f ∧ ‖(∑' z, f z) - ∑ z ∈ S, f z‖ ≤ U * ∑' z, envelope z := by
  let g := fun z => if z ∈ S then f z else 0
  have hg : HasSum g (∑ z ∈ S, f z) := by
    have he : ∑ z ∈ S, g z = ∑ z ∈ S, f z :=
      sum_congr rfl (fun z hz => if_pos hz)
    rw [← he]
    exact hasSum_sum_of_ne_finset_zero (fun z hz => if_neg hz)
  have he (z : ℤ × ℤ) : ‖f z - g z‖ ≤ U*envelope z := by
    by_cases hz : z ∈ S
    · simp only [g,if_pos hz,sub_self,norm_zero]
      exact mul_nonneg hu (mul_nonneg (weight_nonneg _) (weight_nonneg _))
    · simpa only [g,if_neg hz,sub_zero] using h z hz
  have hr : Summable (fun z => f z - g z) :=
    Summable.of_norm_bounded _ (envelope_sum.mul_left U) he
  have hf : Summable f := (hr.add hg.summable).congr (fun z => sub_add_cancel _ _)
  refine ⟨hf,?_⟩
  rw [← (hf.hasSum.sub hg).tsum_eq,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hr.norm).trans
    (hr.norm.tsum_le_tsum he (envelope_sum.mul_left U))


/-- Angular representation with a uniform bound on every derivative
of the amplitude. This is a paper-specific interface at (5.9). -/
def Representation (D : ℕ → ℝ) (k C X Y : ℝ) (f : ℤ × ℤ → ℂ) :=
  f 0 = 0 ∧ ∀ z : ℤ × ℤ, z ≠ 0 → ∃ W ν, ∃ β : ℂ,
    amplitude W D ∧ ‖β‖ ≤ k^3 ∧ f z = β * integral W C (X*z.1) (Y*z.2) ν

theorem eliminate (H : Nonstationary) (D : ℕ → ℝ) {A : ℝ} (ha : 0 < A)
    (hg : ξ < η) :
    ∃ L k₀ : ℝ, 0 < L ∧ ∀ k : ℝ, k₀ ≤ k → ∀ q v M N c : ℝ,
      Scales k q v M N c η ξ →
      ∀ f : ℤ × ℤ → ℂ, Representation D k (angular v M N c) (step M c q) (step N c q) f →
      Summable f ∧ ‖(∑' z, f z) -
        ∑ z ∈ retained (angular v M N c) (step M c q) (step N c q), f z‖ ≤ L*k^(-A) := by
  let α := (η-ξ)/2
  have hα : 0 < α := by unfold α; linarith
  obtain ⟨L,hL,h⟩ := decay H D ((A+3)/α+4) (by positivity)
  obtain ⟨k₀,h₀⟩ := eventually_atTop.mp (power_spacing hg)
  have hn (z : ℤ × ℤ) : 0 ≤ envelope z :=
    mul_nonneg (weight_nonneg _) (weight_nonneg _)
  have ht := tsum_nonneg hn
  refine ⟨1+4*L*∑' z, envelope z,k₀,by positivity,?_⟩
  intro k hk q v M N c hs f hf
  let X := step M c q
  let Y := step N c q
  let C := angular v M N c
  have hc : 0 ≤ C := by
    have := hs.hc
    have := hs.hm
    have := hs.hn
    have := hs.hv
    unfold C angular
    positivity
  have hkp := zero_lt_one.trans_le hs.hk
  have h₁ : 1 ≤ k^α := Real.one_le_rpow hs.hk hα.le
  obtain ⟨hx,hy⟩ := h₀ k hk q v M N c hs
  have hu (z : ℤ × ℤ) (hz : z ∉ retained C X Y) :
      ‖f z‖ ≤ (4*L*k^(-A))*envelope z := by
    by_cases he : z = 0
    · rw [he,hf.1,norm_zero]
      exact mul_nonneg (by positivity) (hn _)
    obtain ⟨W,ν,β,hw,hβ,rfl'⟩ := hf.2 z he
    have hr := radius_ge (zero_le_one.trans h₁) hx hy z he
    have hbad : region C X Y z :=
      by_contra fun h' => hz ((retained_iff (h₁.trans hx) (h₁.trans hy) z).mpr h')
    have hd := h W hw C (X*z.1) (Y*z.2) ν hc (h₁.trans hr) hbad
    obtain ⟨ha',hb'⟩ := points (h₁.trans hx) (h₁.trans hy) z
    have ht' := tail_major (h₁.trans hr) hs.hk (by linarith : 0 ≤ A+3) hα hL hr z ha' hb'
    rw [rfl',norm_mul]
    apply (mul_le_mul hβ (hd.trans ht') (norm_nonneg _) (by positivity)).trans_eq
    rw [show -(A+3) = -A + -(3:ℝ) by ring, Real.rpow_add hkp,
      Real.rpow_neg hkp.le 3, show k^(3:ℝ) = k^3 by exact_mod_cast Real.rpow_natCast k 3]
    field_simp
  have hres := residual f _ hu (by positivity)
  refine ⟨hres.1,hres.2.trans ?_⟩
  linarith [Real.rpow_pos_of_pos hkp (-A)]


open DoublePoisson
open Poisson (Period Primitive)

def boxConstant := 2*((log (1+Window.κ^2)+3)/log 2)+3

theorem constant_pos : 0 < boxConstant := by
  have h := log_nonneg (show 1 ≤ 1+Window.κ^2 by nlinarith)
  have h₂ := log_pos (show (1:ℝ) < 2 by norm_num)
  unfold boxConstant
  positivity

theorem box_count (J : Instance) (Q v : ℕ) (ξ : ℝ) (j : ℕ) :
    ((Window.boxes J Q v ξ j).card:ℝ) ≤ (boxConstant*K J)^2 := by
  have hk := Arithmetic.Sieve.weight_gt J
  have hp := zero_lt_one.trans hk
  have hl := log_nonneg (show 1 ≤ 1+Window.κ^2 by nlinarith)
  have h₂ := log_pos (show (1:ℝ) < 2 by norm_num)
  apply (Window.count_boxes J Q v ξ j).trans
  have hw : Window.width (K J) ≤ ((log (1+Window.κ^2)+3)/log 2)*K J := by
    rw [Window.width,div_mul_eq_mul_div,div_le_div_iff_of_pos_right h₂]
    nlinarith [Real.log_le_sub_one_of_pos hp]
  exact pow_le_pow_left₀ (by linarith [Window.width_pos hk.le]) (by unfold boxConstant; linarith) 2

theorem modulus_count (h : Window.Data k q v ξ) :
    ((Window.moduli k q v ξ).card:ℝ) ≤ (Window.κ+1)*k^2 := by
  have hk := zero_lt_one.trans_le h.k
  have h₁ : k^ξ ≤ k := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le h.k (show ξ ≤ 1 by linarith [h.small]))
  have h₂ : √(q^2*v) ≤ k :=
    Real.sqrt_le_iff.mpr ⟨hk.le,h.size.trans (le_self_pow₀ h.k (by decide))⟩
  have h₃ := mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) hk.le
  have h₄ := mul_le_mul_of_nonneg_left h₃ Window.κ_pos.le
  apply (Window.count_moduli _ q v ξ hk).le.trans
  unfold Window.bound
  nlinarith [h.k]

variable {D E : Primitive} {Q : ℕ}

def kept (_J : Instance) (Q v j : ℕ) (b : ℤ × ℤ) :=
  retained (angular v (Dyadic.scale b.1) (Dyadic.scale b.2) (↑(j+1:ℕ)))
    (step (Dyadic.scale b.1) (↑(j+1:ℕ)) Q) (step (Dyadic.scale b.2) (↑(j+1:ℕ)) Q)

def Represented (D₀ : ℕ → ℝ) (J L : Instance) (i : Period Q D) (e : Period Q E)
    (u v : ℕ) (ξ : ℝ) : Prop :=
  ∀ j ∈ Window.moduli (K J) Q v ξ, ∀ b ∈ Window.boxes J Q v ξ j,
    Representation D₀ (K J) (angular v (Dyadic.scale b.1) (Dyadic.scale b.2) (↑(j+1:ℕ)))
      (step (Dyadic.scale b.1) (↑(j+1:ℕ)) Q) (step (Dyadic.scale b.2) (↑(j+1:ℕ)) Q)
      (packet Dyadic.partition J L i e u v (j+1) b)

def finite (J L : Instance) (i : Period Q D) (e : Period Q E) (u v : ℕ) (ξ : ℝ) :=
  ∑ j ∈ Window.moduli (K J) Q v ξ, ∑ b ∈ Window.boxes J Q v ξ j, ∑ z ∈ kept J Q v j b,
    packet Dyadic.partition J L i e u v (j+1) b z


/-- The entire discarded frequency contribution, for a square or a
mixed pair. The remaining analytic prerequisite is the uniform angular
representation of the dyadic packets. -/
theorem frequency_tail (H : Nonstationary) (D₀ : ℕ → ℝ)
    {A : ℝ} (ha : 0 < A) (hξ : 0 < ξ) (hs : ξ ≤ 1/20) (hg : 2*ξ < η) :
    ∃ C k₀ : ℝ, 0 < C ∧ ∀ J L : Instance, k₀ ≤ K J →
      ∀ {Q : ℕ} {D E : Primitive} (i : Period Q D) (e : Period Q E)
        (u v : ℕ), 0 < v → (Q:ℝ)^2*v ≤ K J^(1-η) →
      Represented D₀ J L i e u v ξ →
      ‖Window.finiteSum J L i e u v ξ - finite J L i e u v ξ‖ ≤ C * K J ^ (-A) := by
  obtain ⟨U,k₀,hU,h⟩ := eliminate H D₀ (show 0 < A+4 by linarith) (show ξ < η by linarith)
  have hw := Window.κ_pos
  have hb := constant_pos
  refine ⟨(Window.κ+1) * boxConstant^2 * U,k₀,by positivity,?_⟩
  intro J L hk Q D E i e u v hv hQ hr
  have hp := Arithmetic.Sieve.weight_gt J
  have hk' := zero_lt_one.trans hp
  have hq := qpos i
  have hd : Window.Data (K J) Q v ξ := by
    refine ⟨hp.le,by exact_mod_cast hq,by exact_mod_cast hv,hQ.trans ?_,hs⟩
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp.le
      (show 1-η ≤ 1 by linarith)
  let U₁ := U*K J ^ (-(A+4))
  have hU₁ : 0 ≤ U₁ := by unfold U₁; positivity
  have per (j : ℕ) (hj : j ∈ Window.moduli (K J) Q v ξ)
      (b : ℤ × ℤ) (hb' : b ∈ Window.boxes J Q v ξ j) :
      ‖(∑' z, packet Dyadic.partition J L i e u v (j+1) b z) -
        ∑ z ∈ kept J Q v j b, packet Dyadic.partition J L i e u v (j+1) b z‖ ≤ U₁ := by
    have hsc := of_retained J hq hv (Dyadic.scale_pos b.1) (Dyadic.scale_pos b.2)
      hg hQ j ((Window.criterion hd).mp hb')
    exact (h _ hk _ _ _ _ _ hsc _ (hr _ hj _ hb')).2
  rw [Window.finiteSum,finite,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ Window.moduli (K J) Q v ξ, (boxConstant*K J)^2 * U₁ := by
      apply sum_le_sum
      intro j hj
      rw [← sum_sub_distrib]
      apply (norm_sum_le _ _).trans
      apply (sum_le_sum (per j hj)).trans
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (box_count J Q v ξ j) hU₁
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right (modulus_count hd)
        (show 0 ≤ (boxConstant*K J)^2 * U₁ by positivity)).trans_eq
      unfold U₁
      rw [show -(A+4) = -A + -(4:ℝ) by ring, Real.rpow_add hk',Real.rpow_neg hk'.le 4,
        show K J^(4:ℝ) = K J^4 by exact_mod_cast Real.rpow_natCast (K J) 4]
      field_simp
      ring


/-- The actual logarithmic-coordinate amplitude. The square-root
Jacobian produces exp((x+y)/2) and the constant √(MN)/(2π). -/
def window (J L : Instance) (u : ℕ) (b : ℤ × ℤ) (p : ℝ × ℝ) : ℂ :=
  let x := Dyadic.scale b.1 * exp p.1
  let y := Dyadic.scale b.2 * exp p.2
  ((Dyadic.box b (x,y) * exp (center p) * Arithmetic.Complement.Vr J (u*x) *
    Arithmetic.Complement.Vr L y : ℝ) : ℂ)

theorem window_band (J L : Instance) (u : ℕ) (b : ℤ × ℤ) (p : ℝ × ℝ)
    (hp : window J L u b p ≠ 0) : band p := by
  let x := Dyadic.scale b.1 * exp p.1
  let y := Dyadic.scale b.2 * exp p.2
  have hs : Dyadic.box b (x,y) ≠ 0 := by
    intro h
    apply hp
    simp [window,x,y] at h ⊢
    simp [h]
  have hl := Dyadic.box_support b (show (x,y) ∈ Function.support (Dyadic.box b) from hs)
  have h (j : ℤ) (z : ℝ) (hh : Dyadic.scale j * exp z ∈ Dyadic.band j) :
      1/2 ≤ exp z ∧ exp z ≤ 2 := by
    refine ⟨le_of_mul_le_mul_left ?_ (Dyadic.scale_pos j),
      le_of_mul_le_mul_left hh.2 (Dyadic.scale_pos j)⟩
    simpa [mul_one_div] using hh.1
  exact ⟨(h _ _ hl.1).1,(h _ _ hl.1).2,(h _ _ hl.2).1,(h _ _ hl.2).2⟩

def LogForm (J L : Instance) (u v c Q : ℕ) (b : ℤ × ℤ) :=
  let M := Dyadic.scale b.1
  let N := Dyadic.scale b.2
  ∀ z : ℤ × ℤ, z ≠ 0 →
    transform (c*Q) (cut Dyadic.partition (Arithmetic.Kernel.F J L u v c) b) z =
      ((√(M*N)/(2*π):ℝ):ℂ) * integral (window J L u b) (angular v M N c)
        (step M c Q * z.1) (step N c Q * z.2) (Arithmetic.Petersson.order J)

theorem represented (D₀ : ℕ → ℝ) (J L : Instance) (i : Period Q D) (e : Period Q E)
    (u v : ℕ) (ξ : ℝ) (h : Window.Data (K J) Q v ξ)
    (ha : ∀ b, amplitude (window J L u b) D₀)
    (ht : ∀ j b, LogForm J L u v (j+1) Q b) :
    Represented D₀ J L i e u v ξ := by
  intro j _ b hb
  refine ⟨by simp [packet],?_⟩
  intro z hz
  have hsq := (Window.criterion h).mp hb
  simp only [Removed,not_or,not_le] at hsq
  have hp := zero_lt_one.trans_le h.k
  have hm := Dyadic.scale_pos b.1
  have hn := Dyadic.scale_pos b.2
  have hf : √(Dyadic.scale b.1 * Dyadic.scale b.2) ≤ K J^3 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by
      rw [sq]
      exact mul_le_mul (hsq.1.le.trans h.upper) (hsq.2.1.le.trans h.upper) hn.le (by positivity)⟩
  refine ⟨_,Arithmetic.Petersson.order J,
    Poisson.P (j+1) i e v z.1 z.2 * ((√(Dyadic.scale b.1*Dyadic.scale b.2)/(2*π):ℝ):ℂ),ha b,?_,?_⟩
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) (p_bound i e _ _ _)).trans
      ((div_le_self (by positivity) (by linarith [Real.two_le_pi])).trans hf)
  · rw [packet,if_neg hz,ht j b z hz,mul_assoc]

end QuadraticTwists.Frequency
