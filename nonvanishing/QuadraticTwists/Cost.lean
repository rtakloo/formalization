import QuadraticTwists.TraceError
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform cost of inserting the squared mollifier, §10

The input is the divisor bound and the aggregate estimate of Theorem 2.1.
The local coefficients γ represent the expansion of the fixed test times
the square of the local correction. The sequences x and y include the
character and vanish off the desired supports. The formulas in this file
also apply to arbitrary replacement sequences satisfying the same bounds.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Cost
open Real Filter Finset Topology Sieve TraceError Aggregate

def zetaBound (t : ℝ) := ∑' n : ℕ, 1/(n:ℝ)^(1+t)
theorem zeta_nonneg (t : ℝ) : 0 ≤ zetaBound t := tsum_nonneg fun _ => by positivity

variable {X k t : ℝ}

theorem harmonic_absorption (ht : 0 < t) (hX : 0 < X) (hx : X ≤ k) :
    ∑ n ∈ indices X, 1/(n:ℝ) ≤ k^t * zetaBound t := by
  have hk := hX.trans_le hx
  have hs := Real.summable_one_div_nat_rpow.mpr (show 1 < 1+t by linarith)
  have hq := hs.sum_le_tsum (indices X) (fun _ _ => by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ k^t))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro n hn
  have h := pos_index hn
  have hpow := Real.rpow_le_rpow h.le ((le_index hn hX.le).trans hx) ht.le
  rw [Real.rpow_add h, Real.rpow_one]
  apply le_trans _ (mul_le_mul_of_nonneg_right hpow (by positivity))
  have hp : 0 < (n:ℝ)^t := by positivity
  exact le_of_eq (by field_simp)

def hecke (s : ℕ) (p : ℕ × ℕ) := s * p.1 * p.2

/-- The indices m=b p₁ and n=b p₂ give r=s m n/b². -/
theorem hecke_identity {s b : ℕ} (p : ℕ × ℕ) (hb : 0 < b) :
    s * (b*p.1) * (b*p.2) / b^2 = hecke s p := by
  rw [show s * (b*p.1) * (b*p.2) = hecke s p * b^2 by unfold hecke; ring]
  exact Nat.mul_div_cancel _ (by positivity)

theorem hecke_size {s b : ℕ} (p : ℕ × ℕ) {F : ℝ} (hs : (s:ℝ) ≤ F)
    (hm : ((b*p.1:ℕ):ℝ) ≤ X) (hn : ((b*p.2:ℕ):ℝ) ≤ X) (hb : 0 < b) :
    (hecke s p : ℝ) ≤ F*X^2 := by
  have hx : 0 ≤ X := (Nat.cast_nonneg _).trans hn
  have hf : 0 ≤ F := (Nat.cast_nonneg _).trans hs
  rw [← hecke_identity p hb]
  refine (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans ?_
  rw [Nat.cast_mul,Nat.cast_mul,sq,←mul_assoc]
  exact mul_le_mul (mul_le_mul hs hm (Nat.cast_nonneg _) hf) hn
    (Nat.cast_nonneg _) (by positivity)

/-- Exact coefficient identity at a fixed Hecke index. -/
theorem sqrt_identity {s r b : ℕ} {p : ℕ × ℕ} (hs : s ∣ r)
    (hp : p ∈ (r/s).divisorsAntidiagonal) (hr : 0 < r) :
    1/√(((b*p.1:ℕ):ℝ)*((b*p.2:ℕ):ℝ)) =
    √(s:ℝ) / ((b:ℝ)*√(r:ℝ)) := by
  have hs0 := Nat.pos_of_dvd_of_pos hs hr
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs0
  have hm : s*((b*p.1)*(b*p.2)) = b^2*r := by
    calc
      _ = b^2*(s*(p.1*p.2)) := by ring
      _ = _ := by rw [(Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.mul_div_cancel' hs]
  have he := congrArg (fun n : ℕ => √(n:ℝ)) hm
  dsimp only at he
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul (b^2),Nat.cast_pow,Real.sqrt_mul hs'.le,
      Real.sqrt_mul (by positivity : 0 ≤ (b:ℝ)^2), Real.sqrt_sq (Nat.cast_nonneg _)] at he
  rw [← he,← div_div, div_self (by positivity : √(s:ℝ) ≠ 0)]


/-- Group by b, then factor r/s into the two reduced indices.
x,y are extended by zero, so one may sum over the whole antidiagonal. -/
def fibre (x y : ℕ → ℝ) (X : ℝ) (s r : ℕ) : ℝ :=
  if s ∣ r then
    ∑ b ∈ indices X, ∑ p ∈ (r/s).divisorsAntidiagonal,
      x (b*p.1) * y (b*p.2) * (1/√(((b*p.1:ℕ):ℝ)*((b*p.2:ℕ):ℝ)))
  else 0

def grouped (S : Finset ℕ) (γ x y : ℕ → ℝ) (X : ℝ) (r : ℕ) :=
  ∑ s ∈ S, γ s * fibre x y X s r

/-- A universal form of the standard divisor estimate. -/
def DivisorBound : Prop :=
  ∀ t : ℝ, 0 < t → ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 0 < n → tau n ≤ D * (n:ℝ)^t

variable {D M W G : ℝ} {x y γ : ℕ → ℝ} {r s : ℕ} {S : Finset ℕ}

theorem fibre_bound (hr : 0 < r) (hM : 0 ≤ M)
    (hW : 0 ≤ W) (hG : 0 ≤ G) (hτ : tau (r/s) ≤ W)
    (hh : ∑ n ∈ indices X, 1/(n:ℝ) ≤ G)
    (hx : ∀ n, |x n| ≤ M) (hy : ∀ n, |y n| ≤ M) :
    |fibre x y X s r| ≤ M^2 * W * G * (√(s:ℝ)/√(r:ℝ)) := by
  unfold fibre
  split_ifs with hs
  · have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
    let a := M^2 * W * (√(s:ℝ)/√(r:ℝ))
    have ha : 0 ≤ a := by unfold a; positivity
    calc
      _ ≤ ∑ b ∈ indices X, a * (1/(b:ℝ)) := by
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro b hb
        have hb0 := pos_index hb
        let term := √(s:ℝ) / ((b:ℝ)*√(r:ℝ))
        have ht : 0 ≤ term := by unfold term; positivity
        apply (abs_sum_le_sum_abs _ _).trans
        apply le_trans (b := ∑ _p ∈ (r/s).divisorsAntidiagonal, M^2*term)
        · apply sum_le_sum
          intro p hp
          rw [sqrt_identity hs hp hr, abs_mul,abs_of_nonneg ht,abs_mul,sq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (hx _) (hy _) (abs_nonneg _) hM) ht
        · rw [sum_const,nsmul_eq_mul]
          exact (mul_le_mul_of_nonneg_right hτ (show 0 ≤ M^2*term by positivity)).trans_eq
            (by unfold a term; ring)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left hh ha).trans_eq (by unfold a; ring)
  · rw [abs_zero]
    positivity

theorem grouped_bound (ht : 0 < t) (hD : 0 < D)
    (hd : ∀ n : ℕ, 0 < n → tau n ≤ D * (n:ℝ)^t)
    (hr : 0 < r) (hrk : (r:ℝ) ≤ k) (hX : 0 < X) (hXk : X ≤ k)
    (hM : 0 ≤ M) (hx : ∀ n, |x n| ≤ M) (hy : ∀ n, |y n| ≤ M)
    (hg : ∑ s ∈ S, |γ s| *√(s:ℝ) ≤ G) :
    |grouped S γ x y X r| ≤
      (M^2 * (D*k^t) * (k^t*zetaBound t) * G) / √(r:ℝ) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hk := hr'.trans_le hrk
  have hz := zeta_nonneg t
  rw [mul_div_right_comm] -- normalize the common factor
  apply le_trans _ (mul_le_mul_of_nonneg_left hg (by positivity))
  rw [Finset.mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro s _
  have hτ : tau (r/s) ≤ D*k^t := by
    by_cases e : r/s = 0
    · simp [e,tau]
      positivity
    exact (hd _ (Nat.pos_of_ne_zero e)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
        ((Nat.cast_le.mpr (Nat.div_le_self r s)).trans hrk) ht.le) hD.le)
  rw [abs_mul]
  have hf := fibre_bound hr hM (by positivity) (by positivity) hτ
    (harmonic_absorption ht hX hXk) hx hy
  exact (mul_le_mul_of_nonneg_left hf (abs_nonneg _)).trans_eq (by ring)


variable {δ θ F L p z : ℝ}

/-- Half the spare exponent in the first restriction. -/
def margin (δ θ : ℝ) := (1-2*δ-2*θ)/2

def radius (F θ k : ℝ) := F * (k^θ)^2

theorem margin_pos (hθ : 0 < θ) (hd : θ < (1-2*δ)/3) :
    0 < margin δ θ := by unfold margin; linarith

/-- Absorb all fixed support and conductor constants before the limit. -/
theorem fit (hL : 0 < L) (hF : 1 ≤ F) (hp : 0 < p)
    (h : δ*p + 2*θ < z) :
    ∀ᶠ k : ℝ in atTop, ∀ q : ℝ, 1 ≤ q → q ≤ L*k^δ →
      q^p * radius F θ k ≤ k^z := by
  have hv := tendsto_rpow_atTop (show 0 < z-(δ*p+2*θ) by linarith)
  filter_upwards [hv.eventually (eventually_ge_atTop (L^p*F)), eventually_gt_atTop 0]
    with k hk hk'
  intro q hq hq'
  have hq0 : 0 ≤ q := by linarith
  have hf : 0 < F := by linarith
  calc
    _ ≤ (L*k^δ)^p * radius F θ k :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hq0 hq' hp.le)
        (by unfold radius; positivity)
    _ = (L^p*F)*k^(δ*p+2*θ) := by
      unfold radius
      rw [Real.mul_rpow hL.le (by positivity), ← Real.rpow_mul hk'.le,Real.rpow_add hk',
        mul_comm (2:ℝ) θ,Real.rpow_mul hk'.le θ 2,Real.rpow_two]
      ring
    _ ≤ k^(z-(δ*p+2*θ))*k^(δ*p+2*θ) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ = k^z := by rw [← Real.rpow_add hk',sub_add_cancel]

theorem ranges (hL : 0 < L) (hF : 1 ≤ F) (hδ : 0 ≤ δ)
    (hθ : 0 < θ) (hd : θ < (1-2*δ)/3) :
    ∀ᶠ k : ℝ in atTop, ∀ q : ℝ, 1 ≤ q → q ≤ L*k^δ →
      1 ≤ radius F θ k ∧ radius F θ k ≤ k ∧ k^θ ≤ k ∧
      q^2 * radius F θ k ≤ k^(1-margin δ θ) ∧
      q^(4/3:ℝ) * radius F θ k ≤ k^(2/3:ℝ) := by
  have hh := margin_pos hθ hd
  have h₁ := fit hL hF (by norm_num : (0:ℝ) < 2)
    (show δ*2 + 2*θ < 1-margin δ θ by unfold margin; linarith)
  have h₂ := fit hL hF (by norm_num : (0:ℝ) < 4/3)
    (show δ*(4/3)+2*θ < 2/3 by linarith)
  filter_upwards [h₁,h₂,eventually_ge_atTop 1] with k ha hb hk
  intro q hq hq'
  have hk' : 0 < k := by linarith
  have hl := ha q hq hq'
  rw [Real.rpow_two] at hl
  have hr : 1 ≤ radius F θ k := one_le_mul_of_one_le_of_one_le hF
    (one_le_pow₀ (Real.one_le_rpow hk hθ.le))
  refine ⟨hr,?_,?_,hl,hb q hq hq'⟩
  · apply (le_mul_of_one_le_left (by linarith : 0 ≤ radius F θ k)
      (one_le_pow₀ hq (n := 2))).trans
    exact hl.trans ((Real.rpow_le_rpow_of_exponent_le hk
      (show 1-margin δ θ ≤ 1 by linarith)).trans_eq (Real.rpow_one _))
  · exact (Real.rpow_le_rpow_of_exponent_le hk (show θ ≤ 1 by linarith)).trans_eq (Real.rpow_one _)

def correction (S : Finset ℕ) (γ x y : ℕ → ℝ) (J : Instance) (F θ : ℝ) :=
  ∑ r ∈ indices (radius F θ (K J)), grouped S γ x y (K J ^ θ) r * squareError J r

/-- All losses of (10.6) are explicit. One t is spent in the trace
estimate, two on x,y, one on the divisor function and one on ∑1/b. -/
theorem cost_at_weight {J : Instance} (ht : 0 < t) (hD : 0 < D)
    (hd : ∀ n : ℕ, 0 < n → tau n ≤ D * (n:ℝ)^t)
    (hF : 1 ≤ F) (hM : 0 < M) (hG : 0 < G)
    (hx : ∀ n, |x n| ≤ M*K J^t) (hy : ∀ n, |y n| ≤ M*K J^t)
    (hg : ∑ s ∈ S, |γ s| * √(s:ℝ) ≤ G)
    (hr : radius F θ (K J) ≤ K J) (hxk : K J ^ θ ≤ K J)
    (he : weighted (radius F θ (K J)) (squareError J) ≤
      W*K J^(-(1/3:ℝ)+t) * (J.D.q:ℝ)^(2/3:ℝ) * √(radius F θ (K J))) :
    |correction S γ x y J F θ| ≤
      (M^2 * D * zetaBound t * G * W * √F) *
      K J ^ (-(1/3:ℝ)+5*t) * (J.D.q:ℝ)^(2/3:ℝ) * K J ^ θ := by
  have hk : 0 < K J := by linarith [weight_gt J]
  have hz := zeta_nonneg t
  have hF' : 0 < F := by linarith
  let Y := (M*K J^t)^2 * (D*K J^t) * (K J^t*zetaBound t) * G
  have hw : 0 ≤ Y := by unfold Y; positivity
  have ha : ∀ r ∈ indices (radius F θ (K J)),
      |grouped S γ x y (K J ^ θ) r| ≤ Y / √(r:ℝ) := by
    intro r hi
    have hp : 0 < r := (mem_Icc.mp hi).1
    have hl : (r:ℝ) ≤ K J := (le_index hi (by unfold radius; positivity)).trans hr
    exact grouped_bound ht hD hd hp hl (by positivity) hxk (by positivity) hx hy hg
  refine (insertion ha).trans ((mul_le_mul_of_nonneg_left he hw).trans_eq ?_)
  have heq : K J ^ (-(1/3:ℝ)+5*t) = K J ^ (-(1/3:ℝ)+t) * (K J ^ t)^4 := by
    rw [← Real.rpow_mul_natCast hk.le, ← Real.rpow_add hk]
    push_cast
    ring_nf
  unfold radius Y
  rw [Real.sqrt_mul hF'.le,Real.sqrt_sq (by positivity),heq]
  ring


/-- The implied constant in (10.6) is independent of J and of every
coefficient sequence in the indicated class. -/
theorem uniform_cost {ε : ℝ} (he : 0 < ε) (hL : 0 < L) (hF : 1 ≤ F)
    (hδ : 0 ≤ δ) (hθ : 0 < θ) (hd : θ < (1-2*δ)/3)
    (hM : 0 < M) (hG : 0 < G) (hdv : DivisorBound)
    (H : SquareConclusion (margin δ θ) (ε/5)) :
    ∃ C k₀ : ℝ, 0 < C ∧
      ∀ J : Instance, k₀ ≤ K J → sign J.F J.D = 1 → (J.D.q:ℝ) ≤ L*K J^δ →
      ∀ (S : Finset ℕ) (γ x y : ℕ → ℝ),
        (∀ n, |x n| ≤ M*K J^(ε/5)) → (∀ n, |y n| ≤ M*K J^(ε/5)) →
        (∑ s ∈ S, |γ s| * √(s:ℝ) ≤ G) →
        |correction S γ x y J F θ| ≤
          C * K J ^ (-(1/3:ℝ)+ε) * (J.D.q:ℝ)^(2/3:ℝ) * K J ^ θ := by
  have ht : 0 < ε/5 := by positivity
  obtain ⟨D,hD,d⟩ := hdv _ ht
  obtain ⟨W,k₁,hW,h⟩ := H
  obtain ⟨k₂,hr⟩ := eventually_atTop.1 (ranges hL hF hδ hθ hd)
  let C := M^2 * D * zetaBound (ε/5) * G * W * √F
  have hz := zeta_nonneg (ε/5)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C+1,max k₁ k₂,by positivity,?_⟩
  intro J hk ha hq S γ x y hx hy hg
  have hp : 0 < K J := by linarith [weight_gt J]
  obtain ⟨hk1,hk2⟩ := max_le_iff.mp hk
  obtain ⟨hr1,hr2,hxk,hq1,hq2⟩ := hr _ hk2 _ (conductor_ge J.D) hq
  have hh := cost_at_weight ht hD d hF hM hG hx hy hg hr2 hxk
    (h J hk1 _ ⟨ha,hr1,hq1,hq2⟩)
  rw [show 5*(ε/5)=ε by ring] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show C ≤ C + 1 by linarith) (by positivity)) (by positivity)) (by positivity))

/-- Sequential o(1) for every admissible sequence, including varying
conductors. The coefficient and support hypotheses are uniform in j. -/
theorem vanishing_cost (hL : 0 < L) (hF : 1 ≤ F) (hδ : 0 ≤ δ)
    (hθ : 0 < θ) (hd : θ < (1-2*δ)/3)
    (hdv : DivisorBound)
    (H : ∀ η ε : ℝ, 0 < η → 0 < ε → SquareConclusion η ε)
    (J : ℕ → Instance) (S : ℕ → Finset ℕ) (γ x y : ℕ → ℕ → ℝ)
    (hK : Tendsto (fun j => K (J j)) atTop atTop)
    (ha : ∀ᶠ j in atTop, sign (J j).F (J j).D = 1)
    (hq : ∀ᶠ j in atTop, ((J j).D.q:ℝ) ≤ L*K (J j)^δ)
    (hg : ∃ G : ℝ, 0 < G ∧ ∀ᶠ j in atTop, ∑ s ∈ S j, |γ j s| * √(s:ℝ) ≤ G)
    (hxy : ∀ t : ℝ, 0 < t → ∃ M : ℝ, 0 < M ∧ ∀ᶠ j in atTop,
      (∀ n, |x j n| ≤ M*K (J j)^t) ∧ (∀ n, |y j n| ≤ M*K (J j)^t)) :
    Tendsto (fun j => correction (S j) (γ j) (x j) (y j) (J j) F θ) atTop (𝓝 0) := by
  let ε := (1-2*δ-3*θ)/6
  have he : 0 < ε := by unfold ε; linarith
  have ht : 0 < ε/5 := by positivity
  obtain ⟨M,hM,hw⟩ := hxy (ε/5) ht
  obtain ⟨G,hG,hg'⟩ := hg
  obtain ⟨C,k₀,hC,h⟩ := uniform_cost he hL hF hδ hθ hd hM hG hdv
    (H _ _ (margin_pos hθ hd) ht)
  have hl : Tendsto (fun j => (C*L^(2/3:ℝ))*K (J j)^(-ε)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_rpow_neg_atTop he).comp hK).const_mul (C*L^(2/3:ℝ))
  apply squeeze_zero_norm' _ hl
  filter_upwards [ha,hq,hg',hw,hK.eventually (eventually_ge_atTop k₀)]
    with j hj hqj hgj hwj hkj
  rw [Real.norm_eq_abs]
  have hk : 0 < K (J j) := by linarith [weight_gt (J j)]
  have hp := Real.rpow_le_rpow (Nat.cast_nonneg _) hqj (by norm_num : (0:ℝ) ≤ 2/3)
  apply (h (J j) hkj hj hqj _ _ _ _ hwj.1 hwj.2 hgj).trans
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
    (show 0 ≤ C*K (J j)^(-(1/3:ℝ)+ε) by positivity))
    (show 0 ≤ K (J j)^θ by positivity)).trans_eq ?_
  rw [Real.mul_rpow hL.le (by positivity),← Real.rpow_mul hk.le]
  have hid : K (J j)^(-ε) =
      K (J j)^(-(1/3:ℝ)+ε)*K (J j)^(δ*(2/3:ℝ))*K (J j)^θ := by
    rw [← Real.rpow_add hk, ← Real.rpow_add hk]
    unfold ε
    ring_nf
  rw [hid]
  ring


/-- The ungrouped terms in a Hecke product at a fixed output r.
A triple consists of (m,n), followed by a common divisor b. -/
abbrev Triple := (ℕ × ℕ) × ℕ

def raw (X : ℝ) (s r : ℕ) : Finset Triple :=
  (((indices X ×ˢ indices X) ×ˢ indices X).filter fun a =>
    a.2 ∣ a.1.1 ∧ a.2 ∣ a.1.2 ∧ s*a.1.1*a.1.2 = r*a.2^2)

def rawCoeff (x y : ℕ → ℝ) (X : ℝ) (s r : ℕ) :=
  ∑ a ∈ raw X s r, x a.1.1 * y a.1.2 * (1/√((a.1.1:ℝ)*a.1.2))

def expandPair (a : Triple) : Triple := ((a.2*a.1.1,a.2*a.1.2),a.2)
def reducePair (a : Triple) : Triple := ((a.1.1/a.2,a.1.2/a.2),a.2)

def reduced (X : ℝ) (s r : ℕ) : Finset Triple :=
  (((r/s).divisorsAntidiagonal ×ˢ indices X).filter fun a =>
    a.2*a.1.1 ∈ indices X ∧ a.2*a.1.2 ∈ indices X)

theorem forward (hs : s ∣ r) {a : Triple} (ha : a ∈ reduced X s r) :
    expandPair a ∈ raw X s r := by
  obtain ⟨ht,hm,hn⟩ := mem_filter.mp ha
  obtain ⟨hd,hb⟩ := mem_product.mp ht
  have he := (Nat.mem_divisorsAntidiagonal.mp hd).1
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hm,hn⟩,hb⟩,
    dvd_mul_right _ _,dvd_mul_right _ _,?_⟩
  change s * (a.2*a.1.1) * (a.2*a.1.2) = r*a.2^2
  calc
    _ = s * (a.1.1*a.1.2) * a.2^2 := by ring
    _ = _ := by rw [he,Nat.mul_div_cancel' hs]

theorem backwards {a : Triple} (ha : a ∈ raw X s r) :
    s * (a.1.1 / a.2 * (a.1.2 / a.2)) = r ∧ expandPair (reducePair a) = a := by
  obtain ⟨ht,hm,hn,he⟩ := mem_filter.mp ha
  have hb : 0 < a.2 := (mem_Icc.mp (mem_product.mp ht).2).1
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (show 0 < a.2^2 by positivity)
    calc
      _ = s * (a.2 * (a.1.1/a.2)) * (a.2 * (a.1.2/a.2)) := by ring
      _ = _ := by rw [Nat.mul_div_cancel' hm,Nat.mul_div_cancel' hn,he,mul_comm r]
  · simp [reducePair,expandPair,Nat.mul_div_cancel' hm,Nat.mul_div_cancel' hn]

theorem backward (hr : 0 < r) {a : Triple} (ha : a ∈ raw X s r) :
    reducePair a ∈ reduced X s r := by
  have hd := (backwards ha).1
  have hs : 0 < s := Nat.pos_of_dvd_of_pos ⟨_,hd.symm⟩ hr
  have eq : a.1.1 / a.2 * (a.1.2 / a.2) = r/s := by
    rw [← hd,Nat.mul_div_cancel_left _ hs]
  have hp : r/s ≠ 0 := by
    intro hz
    rw [hz] at eq
    rw [eq,mul_zero] at hd
    exact hr.ne hd
  obtain ⟨ht,hm,hn,_⟩ := mem_filter.mp ha
  obtain ⟨hmn,hb⟩ := mem_product.mp ht
  refine mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨eq,hp⟩,hb⟩,?_⟩
  simpa [reducePair,Nat.mul_div_cancel' hm,Nat.mul_div_cancel' hn] using mem_product.mp hmn

theorem regroup (hr : 0 < r)
    (hx : ∀ n, n ∉ indices X → x n = 0)
    (hy : ∀ n, n ∉ indices X → y n = 0) :
    rawCoeff x y X s r = fibre x y X s r := by
  by_cases hs : s ∣ r
  · let f := fun a : Triple =>
      x (a.2*a.1.1) * y (a.2*a.1.2) * (1/√(((a.2*a.1.1:ℕ):ℝ)*((a.2*a.1.2:ℕ):ℝ)))
    have he : (∑ a ∈ reduced X s r, f a) = rawCoeff x y X s r := by
      apply sum_bij' (fun a _ => expandPair a) (fun a _ => reducePair a)
      · exact fun _ ha => forward hs ha
      · exact fun _ ha => backward hr ha
      · intro a ha
        have hb : 0 < a.2 := (mem_Icc.mp (mem_product.mp (mem_filter.mp ha).1).2).1
        simp [reducePair,expandPair,Nat.mul_div_cancel_left _ hb]
      · exact fun _ ha => (backwards ha).2
      · exact fun _ _ => rfl
    rw [← he]
    apply Eq.trans (b := ∑ a ∈ ((r/s).divisorsAntidiagonal ×ˢ indices X), f a)
    · apply sum_subset (filter_subset _ _)
      intro a ha hna
      by_cases hm : a.2*a.1.1 ∈ indices X
      · have hn : a.2*a.1.2 ∉ indices X := fun hn => hna (mem_filter.mpr ⟨ha,hm,hn⟩)
        simp [f,hy _ hn]
      · simp [f,hx _ hm]
    · rw [sum_product,sum_comm,fibre,if_pos hs]
  · have hz : raw X s r = ∅ := by
      ext a
      simp only [Finset.not_mem_empty,iff_false]
      intro ha
      exact hs ⟨_,(backwards ha).1.symm⟩
    simp [fibre,hs,rawCoeff,hz]


/-- For m,n in the original support, the common divisor and Hecke
output lie in the asserted ranges. No truncation of divisors is needed. -/
theorem hecke_membership {m n b : ℕ} (hm : m ∈ indices X) (hn : n ∈ indices X)
    (hb : b ∈ (Nat.gcd m n).divisors)
    (hX : 0 < X) (hs : 0 < s) (hF : (s:ℝ) ≤ F) :
    ∃ r ∈ indices (F*X^2), ((m,n),b) ∈ raw X s r ∧
      r = s*m*n / b^2 := by
  have hm' : 0 < m := (mem_Icc.mp hm).1
  have hn' : 0 < n := (mem_Icc.mp hn).1
  have hd := Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hb).1
  have hb0 := Nat.pos_of_dvd_of_pos hd.1 hm'
  have hbm := Nat.le_of_dvd hm' hd.1
  have hbr : b ∈ indices X := mem_Icc.mpr ⟨hb0,hbm.trans (mem_Icc.mp hm).2⟩
  let a := (m/b,n/b)
  let r := hecke s a
  have hma : b*a.1 = m := Nat.mul_div_cancel' hd.1
  have hna : b*a.2 = n := Nat.mul_div_cancel' hd.2
  have h₀ : s*m*n = r*b^2 := by
    calc
      _ = s*(b*a.1)*(b*a.2) := by rw [hma,hna]
      _ = _ := by unfold r hecke; ring
  have hr0 : 0 < r := by
    by_contra! h
    have hz : r = 0 := Nat.eq_zero_of_le_zero h
    have hmn : 0 < s*m*n := by positivity
    rw [hz,zero_mul] at h₀
    exact hmn.ne' h₀
  have hsz : (r:ℝ) ≤ F*X^2 :=
    hecke_size a hF (hma.symm ▸ le_index hm hX.le : ((b*a.1:ℕ):ℝ) ≤ X)
      (hna.symm ▸ le_index hn hX.le : ((b*a.2:ℕ):ℝ) ≤ X) hb0
  refine ⟨r,mem_Icc.mpr ⟨hr0,Nat.le_floor hsz⟩,
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hm,hn⟩,hbr⟩,hd.1,hd.2,h₀⟩,?_⟩
  rw [h₀,Nat.mul_div_cancel _ (by positivity)]


def rawCorrection (S : Finset ℕ) (γ x y : ℕ → ℝ) (J : Instance) (F θ : ℝ) :=
  ∑ r ∈ indices (radius F θ (K J)),
    (∑ s ∈ S, γ s * rawCoeff x y (K J ^ θ) s r) * squareError J r

theorem correction_eq (J : Instance)
    (hx : ∀ n, n ∉ indices (K J^θ) → x n = 0)
    (hy : ∀ n, n ∉ indices (K J^θ) → y n = 0) :
    rawCorrection S γ x y J F θ = correction S γ x y J F θ := by
  apply sum_congr rfl
  intro r hr
  have hr' : 0 < r := (mem_Icc.mp hr).1
  unfold grouped
  simp_rw [regroup hr' hx hy]

/-- The §10 error arising from the square trace, starting with ordered
pairs of coefficients and their common divisors. The only analytical
assumptions here are the divisor estimate and the §8 construction. -/
theorem raw_vanishing (hL : 0 < L) (hF : 1 ≤ F) (hδ : 0 ≤ δ)
    (hθ : 0 < θ) (hd : θ < (1-2*δ)/3)
    (hdv : DivisorBound)
    (H : ∀ η ε : ℝ, 0 < η → 0 < ε → SquareConstruction η ε)
    (J : ℕ → Instance) (S : ℕ → Finset ℕ) (γ x y : ℕ → ℕ → ℝ)
    (hK : Tendsto (fun j => K (J j)) atTop atTop)
    (ha : ∀ᶠ j in atTop, sign (J j).F (J j).D = 1)
    (hq : ∀ᶠ j in atTop, ((J j).D.q:ℝ) ≤ L*K (J j)^δ)
    (hg : ∃ G : ℝ, 0 < G ∧ ∀ᶠ j in atTop, ∑ s ∈ S j, |γ j s| * √(s:ℝ) ≤ G)
    (hx : ∀ j n, n ∉ indices (K (J j)^θ) → x j n = 0)
    (hy : ∀ j n, n ∉ indices (K (J j)^θ) → y j n = 0)
    (hxy : ∀ t : ℝ, 0 < t → ∃ M : ℝ, 0 < M ∧ ∀ᶠ j in atTop,
      (∀ n, |x j n| ≤ M*K (J j)^t) ∧ (∀ n, |y j n| ≤ M*K (J j)^t)) :
    Tendsto (fun j => rawCorrection (S j) (γ j) (x j) (y j) (J j) F θ) atTop (𝓝 0) := by
  have hh := vanishing_cost hL hF hδ hθ hd hdv
    (fun η ε hη hε => square_deduction hε (H η _ hη (by positivity)))
    J S γ x y hK ha hq hg hxy
  exact hh.congr' (Eventually.of_forall fun j => (correction_eq (J j) (hx j) (hy j)).symm)

end QuadraticTwists.Arithmetic.Cost
