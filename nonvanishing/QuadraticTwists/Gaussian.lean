import QuadraticTwists.Pair
import QuadraticTwists.Moments

/-! # From short sums to the logarithms in §§16–18

The inputs are bounds for global expectations, a mean-square approximation
by smooth mollifiers, and (for a box) the conditional moments. No estimates
of probabilities involving a central logarithm enter the comparison.
The treatment of zero central values is explicit.
-/
noncomputable section
open Real Finset Filter Topology
open scoped Classical

namespace QuadraticTwists.Gaussian

def F (j : ℕ) (s : ℝ) := (1 + s / j)^j

theorem exp_double (x : ℝ) : exp (2*x) = exp x^2 := by rw [two_mul,Real.exp_add,sq]

theorem F_nonneg {j : ℕ} (hj : Even j) (s : ℝ) : 0 ≤ F j s :=
  hj.pow_nonneg _

/-- Global majorants of §17.1, including the negative-base tail. -/
theorem F_upper {j : ℕ} (h : 0 < j) (s : ℝ) :
    F j s ≤ exp s + exp (-2*j-s) ∧ F j s ^ 2 ≤ exp (2*s) + exp (-4*j-2*s) := by
  have hj : (0:ℝ) < j := by exact_mod_cast h
  have hu : |F j s| ≤ exp s ∨ |F j s| ≤ exp (-2*j-s) := by
    rw [F,abs_pow]
    rcases le_total 0 (1+s/j) with hs|hs
    · left
      rw [abs_of_nonneg hs]
      have hp : 1+s/j ≤ exp (s/j) := by linarith [add_one_le_exp (s/j)]
      apply (pow_le_pow_left₀ hs hp j).trans
      rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hj.ne']
    · right
      rw [abs_of_nonpos hs]
      have hp : -(1+s/j) ≤ exp (-2-s/j) := by linarith [add_one_le_exp (-2-s/j)]
      apply (pow_le_pow_left₀ (neg_nonneg.mpr hs) hp j).trans
      rw [← Real.exp_nat_mul, mul_sub, mul_div_cancel₀ _ hj.ne']
      exact le_of_eq (by congr 1; ring)
  rw [show -4*(j:ℝ)-2*s = 2*(-2*(j:ℝ)-s) by ring, exp_double, exp_double]
  rcases hu with hu|hu
  · exact ⟨(le_abs_self _).trans (hu.trans (le_add_of_nonneg_right (by positivity))),
      (sq_le_sq' (abs_le.mp hu).1 (abs_le.mp hu).2).trans (le_add_of_nonneg_right (by positivity))⟩
  · exact ⟨(le_abs_self _).trans (hu.trans (le_add_of_nonneg_left (by positivity))),
      (sq_le_sq' (abs_le.mp hu).1 (abs_le.mp hu).2).trans (le_add_of_nonneg_left (by positivity))⟩

/-- The comparison only needs a constant log error. The condition
4s² ≤ j misses a negligible set whenever E S² = o(j). -/
theorem F_lower {j : ℕ} (hj : 0 < j) {s : ℝ} (hs : 4*s^2 ≤ j) :
    exp (s-1) ≤ F j s := by
  have h1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hp : (0:ℝ) < j := by linarith
  have ha : 0 < (j:ℝ)+s := by nlinarith [sq_nonneg (2*s+1)]
  have hx : 0 < 1+s/j := by rw [show 1+s/(j:ℝ) = (j+s)/j by field_simp]; exact div_pos ha hp
  rw [F,← Real.exp_log (pow_pos hx j),Real.log_pow,Real.exp_le_exp]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hx) hp.le)
  rw [show 1+s/(j:ℝ) = (j+s)/j by field_simp, inv_div]
  field_simp
  rw [le_div_iff₀ ha]
  nlinarith [sq_nonneg (2*s+1)]

variable {n : ℕ → ℕ}
abbrev Vector (n : ℕ → ℕ) := ∀ k, Fin (n k) → ℝ
abbrev Laws (n : ℕ → ℕ) := ∀ k, Law (n k)
abbrev Event (n : ℕ → ℕ) := ∀ k, Finset (Fin (n k))

def Rare (μ : Laws n) (E : Event n) :=
  Tendsto (fun k => (μ k).mass (E k)) atTop (𝓝 0)

theorem union_le {m : ℕ} (μ : Law m) (A B : Finset (Fin m)) :
    μ.mass (A ∪ B) ≤ μ.mass A + μ.mass B := by
  have he : μ.mass (A ∪ B) + μ.mass (A ∩ B) = μ.mass A + μ.mass B :=
    Finset.sum_union_inter
  linarith only [he, μ.mass_nonneg (A ∩ B)]

variable {μ : Laws n} {A B : Event n}

theorem Rare.union (hA : Rare μ A) (hB : Rare μ B) : Rare μ (fun k => A k ∪ B k) := by
  unfold Rare at *
  apply squeeze_zero (fun k => (μ k).mass_nonneg _) (fun k => union_le _ _ _)
  simpa only [add_zero] using hA.add hB

theorem Rare.sub (hB : Rare μ B) (h : ∀ᶠ k in atTop, A k ⊆ B k) : Rare μ A :=
  squeeze_zero' (Eventually.of_forall fun k => (μ k).mass_nonneg (A k))
    (h.mono fun k hk => (μ k).mass_mono hk) hB

theorem markov {m : ℕ} (p : Law m) (s : Finset (Fin m))
    (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i)
    {b : ℝ} (hb : 0 < b) (hs : ∀ i ∈ s, b ≤ f i) :
    p.mass s ≤ p.avg f / b := by
  rw [le_div_iff₀ hb, Law.mass, Finset.sum_mul]
  apply le_trans _ (show ∑ i ∈ s, p.w i * f i ≤ p.avg f from
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => mul_nonneg (p.nonneg i) (hf i))
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hs i hi) (p.nonneg i)


/-- A subexponential loss in the first or second moment becomes negligible
when tested against a strictly larger exponential. -/
theorem exp_ratio {σ d a : ℕ → ℝ} (hσ : Tendsto σ atTop atTop)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, a k ≤ exp (d k + ε * σ k))
    {ξ C : ℝ} (hξ : 0 < ξ) (hC : 0 < C) {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k)
    (ha : ∀ᶠ k in atTop, b k ≤ a k / (C*exp (d k + ξ*σ k))) :
    Tendsto b atTop (𝓝 0) := by
  have ht : Tendsto (fun k => exp ((-(ξ/2))*σ k) / C) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (hσ.const_mul_atTop_of_neg (by linarith : -(ξ/2) < 0))).div_const C
  apply squeeze_zero' (Eventually.of_forall hb) _ ht
  filter_upwards [ha, h (ξ/2) (by positivity)] with k hk hk'
  refine hk.trans ((div_le_div_of_nonneg_right hk' (by positivity)).trans ?_)
  rw [div_mul_eq_div_div_swap, ← Real.exp_sub]
  exact le_of_eq (by ring_nf)

/-- In the paper σ = √B₀, d = B₀/2, S is the short sum and L is
the real central value. This formulation only requires σ → +∞. -/
structure Coordinate (n : ℕ → ℕ) where
  σ : ℕ → ℝ
  d : ℕ → ℝ
  j : ℕ → ℕ
  L : Vector n
  S : Vector n

namespace Coordinate
variable (X : Coordinate n)

def G (k : ℕ) (i : Fin (n k)) := (log |X.L k i| + X.d k) / X.σ k
def Z (k : ℕ) (i : Fin (n k)) := X.S k i / X.σ k

/-- Zeros are excluded by a separate condition, since Real.log 0 = 0. -/
def window (l u : ℝ) : Event n := fun k =>
  univ.filter fun i => X.L k i ≠ 0 ∧ l < X.G k i ∧ X.G k i < u

def inner (l u ξ : ℝ) : Event n := fun k =>
  univ.filter fun i => l + ξ < X.Z k i ∧ X.Z k i < u - ξ

def atypical : Event n := fun k =>
  univ.filter fun i => (X.j k : ℝ) < 4*(X.S k i)^2

def high (ξ : ℝ) : Event n := fun k =>
  univ.filter fun i => X.L k i ≠ 0 ∧ X.Z k i + ξ < X.G k i

def low (ξ : ℝ) : Event n := fun k =>
  univ.filter fun i => X.L k i = 0 ∨ X.G k i < X.Z k i - ξ

def weightedL (k : ℕ) (i : Fin (n k)) := |X.L k i| * F (X.j k) (-X.S k i)
def weightedM (M : Vector n) (k : ℕ) (i : Fin (n k)) := M k i * F (X.j k) (X.S k i)

/-- The lower-tail argument uses only the degree and second moment of the short sum. -/
structure Control (μ : Laws n) : Prop where
  growth : Tendsto X.σ atTop atTop
  degree : ∀ᶠ k in atTop, 0 < X.j k ∧ Even (X.j k)
  variance : Tendsto (fun k => (μ k).sq univ (X.S k) / (X.j k:ℝ)) atTop (𝓝 0)

/-- Arithmetic estimates in §17.1, also used in §18. The use of |L| here
requires positivity when identifying the sum with a signed trace. -/
structure Upper (μ : Laws n) : Prop where
  growth : Tendsto X.σ atTop atTop
  degree : ∀ᶠ k in atTop, 0 < X.j k ∧ Even (X.j k)
  variance : Tendsto (fun k => (μ k).sq univ (X.S k) / (X.j k:ℝ)) atTop (𝓝 0)
  tilt : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
    (μ k).avg (X.weightedL k) ≤ exp (-X.d k + ε * X.σ k)

/-- M is the smooth mollifier including its local factor and 1/(2H).
Approximation is in mean square, with each approximation fixed before
taking the weight limit. -/
def Smooth (μ : Laws n) (V : Vector n) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : Vector n,
    (∀ᶠ k in atTop, (μ k).sq univ (fun i => V k i - X.L k i * M k i) ≤ δ) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      (μ k).sq univ (X.weightedM M k) ≤ exp (2*X.d k + ε * X.σ k))

variable {X} (H : X.Upper μ)
include H

omit H in
theorem control_atypical (hC : X.Control μ) : Rare μ X.atypical := by
  have h := hC.variance.const_mul 4
  rw [mul_zero] at h
  apply squeeze_zero' (Eventually.of_forall fun k => (μ k).mass_nonneg _) _ h
  filter_upwards [hC.degree] with k hdeg
  have hj : (0:ℝ) < X.j k := by exact_mod_cast hdeg.1
  have ht := markov (μ k) (X.atypical k) (fun i => (X.S k i)^2)
    (fun _ => sq_nonneg _) (by positivity : 0 < (X.j k:ℝ)/4)
    (fun i hi => by linarith [(mem_filter.mp hi).2])
  change (μ k).mass _ ≤ 4 * ((μ k).sq univ (X.S k) / (X.j k:ℝ))
  exact ht.trans_eq (by unfold Law.avg Law.sq; ring)

theorem Upper.control : X.Control μ := ⟨H.growth,H.degree,H.variance⟩

theorem atypical_rare : Rare μ X.atypical := control_atypical H.control

theorem high_rare {ξ : ℝ} (hξ : 0 < ξ) : Rare μ (X.high ξ) := by
  let A : Event n := fun k => X.high ξ k \ X.atypical k
  have hA : Rare μ A := by
    apply exp_ratio (d := fun k => -X.d k) (a := fun k => (μ k).avg (X.weightedL k))
      H.growth H.tilt hξ (exp_pos (-1)) (fun k => (μ k).mass_nonneg _)
    filter_upwards [H.degree,H.growth.eventually (eventually_gt_atTop 0)] with k hd hp
    apply markov (μ k) (A k) (X.weightedL k)
      (fun i => mul_nonneg (abs_nonneg _) (F_nonneg hd.2 _)) (by positivity)
    intro i hi
    obtain ⟨hh,hs⟩ := mem_sdiff.mp hi
    obtain ⟨hl,hg⟩ := (mem_filter.mp hh).2
    have hj : 4*(-X.S k i)^2 ≤ (X.j k:ℝ) := by
      rw [neg_sq]
      exact le_of_not_gt fun h => hs (mem_filter.mpr ⟨mem_univ _,h⟩)
    unfold G Z at hg
    rw [lt_div_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne'] at hg
    unfold weightedL
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (F_lower hd.1 hj) (abs_nonneg _))
    rw [← Real.exp_log (abs_pos.mpr hl), ← Real.exp_add, ← Real.exp_add, exp_le_exp]
    linarith
  exact ((atypical_rare H).union hA).sub (Eventually.of_forall fun k i hi => by
    by_cases h : i ∈ X.atypical k
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩))


omit H
/-- Low logarithms force a large tilted mollifier, unless even the
smoothed statistic has dropped below the cutoff. -/
theorem control_low_smooth (hC : X.Control μ) {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 < a)
    (M : Vector n)
    (hM : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      (μ k).sq univ (X.weightedM M k) ≤ exp (2*X.d k + ε * X.σ k)) :
    Rare μ (fun k => (X.low ξ k) ∩
      univ.filter fun i => a ≤ |X.L k i * M k i|) := by
  let A : Event n := fun k => X.low ξ k ∩ univ.filter fun i => a ≤ |X.L k i * M k i|
  let B : Event n := fun k => A k \ X.atypical k
  have hB : Rare μ B := by
    apply exp_ratio (d := fun k => 2*X.d k) (a := fun k => (μ k).sq univ (X.weightedM M k))
      hC.growth hM (by positivity : 0 < 2*ξ)
      (by positivity : 0 < (a*exp (-1))^2) (fun k => (μ k).mass_nonneg _)
    filter_upwards [hC.degree,hC.growth.eventually (eventually_gt_atTop 0)] with k hd hp
    apply markov (μ k) (B k) (fun i => (X.weightedM M k i)^2)
      (fun _ => sq_nonneg _) (by positivity)
    intro i hi
    obtain ⟨hA,hs⟩ := mem_sdiff.mp hi
    obtain ⟨hlow,hcut⟩ := mem_inter.mp hA
    have hcut' := (mem_filter.mp hcut).2
    have hl : X.L k i ≠ 0 := by
      intro h
      rw [h,zero_mul,abs_zero] at hcut'
      exact not_le_of_gt ha hcut'
    have hg := (mem_filter.mp hlow).2.resolve_left hl
    have hj : 4*(X.S k i)^2 ≤ (X.j k:ℝ) :=
      le_of_not_gt fun h => hs (mem_filter.mpr ⟨mem_univ _,h⟩)
    unfold G Z at hg
    rw [div_lt_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne'] at hg
    have hlm : |X.L k i| * exp (X.d k + ξ*X.σ k-1) ≤ F (X.j k) (X.S k i) := by
      refine le_trans ?_ (F_lower hd.1 hj)
      rw [← Real.exp_log (abs_pos.mpr hl),← Real.exp_add,exp_le_exp]
      linarith
    have h : a * exp (X.d k + ξ*X.σ k-1) ≤ |X.weightedM M k i| := by
      refine le_trans (mul_le_mul_of_nonneg_right hcut' (exp_pos _).le) ?_
      rw [weightedM,abs_mul,abs_mul,abs_of_nonneg (F_nonneg hd.2 _),mul_comm |X.L k i|,mul_assoc]
      exact mul_le_mul_of_nonneg_left hlm (abs_nonneg _)
    rw [show 2*X.d k + 2*ξ*X.σ k = 2*(X.d k+ξ*X.σ k) by ring,
      exp_double,← mul_pow,mul_assoc,← Real.exp_add,
      show -1+(X.d k+ξ*X.σ k) = X.d k+ξ*X.σ k-1 by ring,← sq_abs (X.weightedM M k i)]
    exact pow_le_pow_left₀ (by positivity) h 2
  exact ((control_atypical hC).union hB).sub (Eventually.of_forall fun k i hi => by
    by_cases h : i ∈ X.atypical k
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩))

variable {V : Vector n}

/-- Equation (17.2). The exceptional set is sent to zero only after
fixing a smooth mollifier. Neither convergence in the smoothing parameter
nor convergence in the cutoff is assumed uniform. -/
theorem control_low_rare (hC : X.Control μ) (hV : X.Smooth μ V) {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 < a) :
    Rare μ (fun k => X.low ξ k ∩ univ.filter fun i => a ≤ |V k i|) := by
  refine tendsto_order.2 ⟨fun r hr => Eventually.of_forall fun k =>
    hr.trans_le ((μ k).mass_nonneg _),?_⟩
  intro ε hε
  let b := a/2
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨M, he, hM⟩ := hV (ε/2 * b^2) (by positivity)
  have hr := control_low_smooth hC hξ hb M hM
  unfold Rare at hr
  filter_upwards [hr.eventually_lt_const (by positivity : 0 < ε/2),he] with k hk hek
  let s := X.low ξ k ∩ univ.filter fun i => b ≤ |X.L k i * M k i|
  let f := fun i => V k i - X.L k i * M k i
  let t := univ.filter fun i => b ≤ |f i|
  have ht : (μ k).mass t ≤ ε/2 := by
    have hbound := markov (μ k) t (fun i => (f i)^2) (fun _ => sq_nonneg _)
      (by positivity : 0 < b^2) (fun i hi => by
        change b ^ 2 ≤ f i ^ 2
        rw [← sq_abs (f i)]
        exact pow_le_pow_left₀ hb.le (mem_filter.mp hi).2 2)
    exact hbound.trans ((div_le_iff₀ (by positivity)).mpr hek)
  have hsub : (X.low ξ k ∩ univ.filter fun i => a ≤ |V k i|) ⊆ s ∪ t := by
    intro i hi
    obtain ⟨hl,hc⟩ := mem_inter.mp hi
    by_cases h : b ≤ |X.L k i * M k i|
    · exact mem_union_left _ (mem_inter.mpr ⟨hl,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
    have hab : a ≤ |f i| + |X.L k i * M k i| :=
      (mem_filter.mp hc).2.trans (by
        simpa only [f,sub_add_cancel] using abs_add_le (f i) (X.L k i * M k i))
    unfold b at *
    linarith
  change (μ k).mass s < ε/2 at hk
  exact ((μ k).mass_mono hsub).trans_lt ((union_le (μ k) s t).trans_lt (by linarith))

include H

theorem low_smooth {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 < a)
    (M : Vector n)
    (hM : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      (μ k).sq univ (X.weightedM M k) ≤ exp (2*X.d k + ε * X.σ k)) :
    Rare μ (fun k => (X.low ξ k) ∩
      univ.filter fun i => a ≤ |X.L k i * M k i|) :=
  control_low_smooth H.control hξ ha M hM

theorem low_rare (hV : X.Smooth μ V) {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 < a) :
    Rare μ (fun k => X.low ξ k ∩ univ.filter fun i => a ≤ |V k i|) :=
  control_low_rare H.control hV hξ ha

theorem missed (hV : X.Smooth μ V) {l u ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 < a) :
    Rare μ (fun k => (X.inner l u ξ k ∩ univ.filter fun i => a ≤ |V k i|) \
      X.window l u k) := by
  refine ((high_rare H hξ).union (low_rare H hV hξ ha)).sub ?_
  refine Eventually.of_forall fun k i hi => ?_
  obtain ⟨⟨hin,hv⟩,hn⟩ := (show (_ ∧ _) ∧ _ from
    ⟨mem_inter.mp (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩)
  obtain ⟨hl,hu⟩ := (mem_filter.mp hin).2
  by_cases h : i ∈ X.low ξ k
  · exact mem_union_right _ (mem_inter.mpr ⟨h,hv⟩)
  have hp : X.L k i ≠ 0 := fun hz => h (mem_filter.mpr ⟨mem_univ _,Or.inl hz⟩)
  have hlo : X.Z k i - ξ ≤ X.G k i :=
    le_of_not_gt fun he => h (mem_filter.mpr ⟨mem_univ _,Or.inr he⟩)
  refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hp,?_⟩)
  exact lt_of_not_ge fun he => hn (mem_filter.mpr ⟨mem_univ _,hp,by linarith,by linarith⟩)

end Coordinate


/-- Conditioning keeps the full index set. A row with zero conditioning
mass can be filled using the original law since its contribution is zero. -/
def conditional {m : ℕ} (p : Law m) (D : Finset (Fin m)) : Law m :=
  if h : p.mass D = 0 then p else
    { w := fun i => if i ∈ D then p.w i / p.mass D else 0
      nonneg := fun i => by
        split
        · exact div_nonneg (p.nonneg _) (p.mass_nonneg _)
        exact le_rfl
      total := by
        rw [← sum_filter,show univ.filter (· ∈ D) = D by ext; simp,← sum_div]
        exact div_self h }

theorem conditional_eq {m : ℕ} (p : Law m) (D A : Finset (Fin m)) :
    p.mass (D ∩ A) = p.mass D * (conditional p D).mass A := by
  by_cases h : p.mass D = 0
  · rw [h,zero_mul]
    exact le_antisymm ((p.mass_mono (inter_subset_left)).trans_eq h) (p.mass_nonneg _)
  · rw [conditional,dif_neg h]
    simp only [Law.mass]
    rw [← sum_filter,← sum_div]
    have he : A.filter (· ∈ D) = D ∩ A := by ext; simp [and_comm]
    unfold Law.mass at h
    rw [he,mul_div_cancel₀ _ h]

def conditioned (μ : Laws n) (D : Event n) (v w t : Vector n) (k : ℕ) : Row :=
  ⟨n k,conditional (μ k) (D k),v k,w k,t k⟩

structure Box where
  l : ℝ
  u : ℝ
  r : ℝ
  s : ℝ

variable {X Y : Coordinate n} {v w t : Vector n}

def Box.target (I : Box) (X Y : Coordinate n) : Event n :=
  fun k => X.window I.l I.u k ∩ Y.window I.r I.s k

def Box.core (I : Box) (X Y : Coordinate n) (ξ : ℝ) : Event n :=
  fun k => X.inner I.l I.u ξ k ∩ Y.inner I.r I.s ξ k

/-- Compare both logarithms simultaneously, allowing arbitrary dependence
between the two coordinates. The conditioning mass is the mass of the
inner short-sum box. -/
theorem rectangle_inner (I : Box) (hx : X.Upper μ) (hy : Y.Upper μ)
    (hv : X.Smooth μ v) (hw : Y.Smooth μ w)
    {ξ z : ℝ} (hξ : 0 < ξ)
    (hz : Tendsto (fun k => (μ k).mass (I.core X Y ξ k)) atTop (𝓝 z))
    (hpair : PairData (conditioned μ (I.core X Y ξ) v w t)) :
    z * (1/10^16) ≤ liminf (fun k => (μ k).mass (I.target X Y k)) atTop := by
  apply hpair.uncondition μ (I.core X Y ξ) (I.target X Y) hz
    (Eventually.of_forall fun k A => conditional_eq (μ k) _ A)
  intro a ha
  have h1 := Coordinate.missed (l := I.l) (u := I.u) hx hv hξ ha
  have h2 := Coordinate.missed (l := I.r) (u := I.s) hy hw hξ ha
  refine (h1.union h2).sub (Eventually.of_forall fun k i hi => ?_)
  obtain ⟨he,hn⟩ := mem_sdiff.mp hi
  obtain ⟨hd,hg⟩ := mem_inter.mp he
  obtain ⟨hdx,hdy⟩ := mem_inter.mp hd
  have hg' : a ≤ min |v k i| |w k i| := (mem_filter.mp hg).2
  obtain ⟨hv',hw'⟩ := le_min_iff.mp hg'
  by_cases hx' : i ∈ X.window I.l I.u k
  · exact mem_union_right _ (mem_sdiff.mpr
      ⟨mem_inter.mpr ⟨hdy,mem_filter.mpr ⟨mem_univ _,hw'⟩⟩,
        fun hy' => hn (mem_inter.mpr ⟨hx',hy'⟩)⟩)
  exact mem_union_left _ (mem_sdiff.mpr
    ⟨mem_inter.mpr ⟨hdx,mem_filter.mpr ⟨mem_univ _,hv'⟩⟩,hx'⟩)

/-- Inner-box exhaustion for the normalized test law. At a standard
Gaussian input the numbers z j are products of two Gaussian increments.
No joint convergence in j and in k is required. -/
theorem rectangle (I : Box) (hx : X.Upper μ) (hy : Y.Upper μ)
    (hv : X.Smooth μ v) (hw : Y.Smooth μ w)
    {z : ℕ → ℝ} {target : ℝ} (hz : Tendsto z atTop (𝓝 target))
    (hcore : ∀ j, ∃ ξ : ℝ, 0 < ξ ∧
      Tendsto (fun k => (μ k).mass (I.core X Y ξ k)) atTop (𝓝 (z j)) ∧
      ∃ t : Vector n, PairData (conditioned μ (I.core X Y ξ) v w t)) :
    target * (1/10^16) ≤ liminf (fun k => (μ k).mass (I.target X Y k)) atTop := by
  apply le_of_tendsto (hz.mul_const (1/10^16))
  refine Eventually.of_forall fun j => ?_
  obtain ⟨ξ,hξ,hzj,t',ht'⟩ := hcore j
  exact rectangle_inner I hx hy hv hw hξ hzj ht'

/-- A threshold on both central values, with h → ∞. The same box law
can be used for every fixed interval, even if its evaluation requires
different auxiliary functions. -/
theorem size_of_boxes {h : ℕ → ℝ} (hh : Tendsto h atTop atTop)
    (hx : Tendsto X.σ atTop atTop) (hy : Tendsto Y.σ atTop atTop)
    {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 1))
    (hb : ∀ j : ℕ, z j * (1/10^16) ≤ liminf (fun k =>
        (μ k).mass ((Box.mk (-((j:ℝ)+1)) (j+1) (-((j:ℝ)+1)) (j+1)).target X Y k)) atTop) :
    1/10^16 ≤ liminf (fun k => (μ k).mass (univ.filter fun i =>
      exp (-X.d k - h k * X.σ k) < |X.L k i| ∧ exp (-Y.d k - h k * Y.σ k) < |Y.L k i|)) atTop := by
  let E : Event n := fun k => univ.filter fun i =>
    exp (-X.d k - h k * X.σ k) < |X.L k i| ∧ exp (-Y.d k - h k * Y.σ k) < |Y.L k i|
  have ht := hz.mul_const (1/10^16)
  rw [one_mul] at ht
  apply le_of_tendsto ht
  refine Eventually.of_forall fun j => ?_
  let I := Box.mk (-((j:ℝ)+1)) (j+1) (-((j:ℝ)+1)) (j+1)
  refine (hb j).trans (liminf_le_liminf ?_
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun k =>
      (μ k).mass_nonneg (I.target X Y k)))
    (isBoundedUnder_of_eventually_le (Eventually.of_forall fun k =>
      (μ k).mass_le_one (E k))).isCoboundedUnder_ge)
  filter_upwards [hh.eventually (eventually_ge_atTop ((j:ℝ)+1)),
    hx.eventually (eventually_gt_atTop 0),hy.eventually (eventually_gt_atTop 0)] with k hk hp hq
  have imply (Z : Coordinate n) (i : Fin (n k)) (hs : 0 < Z.σ k)
      (hi : i ∈ Z.window (-((j:ℝ)+1)) (j+1) k) :
      exp (-Z.d k - h k * Z.σ k) < |Z.L k i| := by
    obtain ⟨hl,hg,_⟩ := (mem_filter.mp hi).2
    rw [← Real.lt_log_iff_exp_lt (abs_pos.mpr hl)]
    unfold Coordinate.G at hg
    rw [lt_div_iff₀ hs] at hg
    linarith only [hg,mul_le_mul_of_nonneg_right hk hs.le]
  apply (μ k).mass_mono
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
  exact mem_filter.mpr ⟨mem_univ _,imply X i hp h₁,imply Y i hq h₂⟩


/-- Restricted signed first moment, before division by a box mass. -/
def restricted {m : ℕ} (p : Law m) (D : Finset (Fin m)) (f : Fin m → ℝ) :=
  ∑ i ∈ D, p.w i * f i

/-- Tangent form of the restricted Cauchy argument of §18, charging
the good but missed observations by their probability and every small
observation by 2ra. No control of signed tails outside D is needed. -/
theorem interval_finite {m : ℕ} (p : Law m) (D E : Finset (Fin m)) (V : Fin m → ℝ)
    {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    2*r*restricted p D V - r^2*p.sq D V ≤
      p.mass E + p.mass ((D ∩ univ.filter fun i => a ≤ |V i|) \ E) + 2*r*a := by
  let B := (D ∩ univ.filter fun i => a ≤ |V i|) \ E
  have hmain : 2*r*restricted p D V - r^2*p.sq D V ≤ p.mass (D ∩ (E ∪ B)) + p.mass D * (2*r*a) := by
    have hi : D ∩ (E ∪ B) = D.filter (· ∈ E ∪ B) := by ext; simp
    unfold restricted Law.sq Law.mass
    rw [hi,sum_filter,mul_sum,mul_sum,sum_mul,← sum_sub_distrib,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [show 2*r*(p.w i*V i)-r^2*(p.w i*V i^2) = p.w i*(2*r*V i-r^2*V i^2) by ring]
    by_cases h : i ∈ E ∪ B
    · rw [if_pos h]
      have h1 : 2*r*V i-r^2*V i^2 ≤ 1 := by nlinarith only [sq_nonneg (1-r*V i)]
      have h2 := mul_le_mul_of_nonneg_left h1 (p.nonneg i)
      rw [mul_one] at h2
      exact h2.trans (le_add_of_nonneg_right (mul_nonneg (p.nonneg i) (by positivity)))
    · rw [if_neg h,zero_add]
      have hsmall : |V i| < a := by
        apply lt_of_not_ge
        intro he
        have hne : i ∉ E := fun he' => h (mem_union_left B he')
        exact h (mem_union_right E (mem_sdiff.mpr
          ⟨mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,he⟩⟩,hne⟩))
      exact mul_le_mul_of_nonneg_left
        ((sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_left
         ((le_abs_self _).trans hsmall.le) (by positivity))) (p.nonneg i)
  exact hmain.trans (add_le_add ((p.mass_mono (inter_subset_right)).trans (union_le p E B))
    (mul_le_of_le_one_left (by positivity) (p.mass_le_one _)))

/-- An interior short-sum interval supplies a bound on the central
logarithm interval. The second moment may oscillate with the conductor,
and the first moment need not have a positive limit. -/
theorem interval_inner (hx : X.Upper μ) (hv : X.Smooth μ v)
    {l u ξ m s r : ℝ} (hξ : 0 < ξ) (hr : 0 ≤ r)
    (hm : Tendsto (fun k => restricted (μ k) (X.inner l u ξ k) (v k)) atTop (𝓝 m))
    {Q : ℕ → ℝ} (hs : Tendsto Q atTop (𝓝 s))
    (hQ : ∀ᶠ k in atTop, (μ k).sq (X.inner l u ξ k) (v k) ≤ Q k) :
    Moments.Lower (fun k => (μ k).mass (X.window l u k)) (2*r*m - r^2*s) := by
  intro y hy
  have hlim : Tendsto (fun a : ℝ => y + 2*r*a) (𝓝[>] 0) (𝓝 y) := by
    have hi : Tendsto (fun a : ℝ => a) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero,add_zero] using (hi.const_mul (2*r)).const_add y
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,hcut⟩ := (hpos.and (hlim.eventually_lt_const hy)).exists
  have hrare := Coordinate.missed (l := l) (u := u) hx hv hξ ha
  unfold Rare at hrare
  have he := ((hrare.const_add y).add_const (2*r*a)).eventually_lt
    ((hm.const_mul (2*r)).sub (hs.const_mul (r^2))) (by simpa using hcut)
  filter_upwards [he,hQ] with k hk hq
  have hlo := sub_le_sub_left (mul_le_mul_of_nonneg_left hq (sq_nonneg r))
    (2*r*restricted (μ k) (X.inner l u ξ k) (v k))
  exact lt_of_add_lt_add_right (lt_of_add_lt_add_right
    (hk.trans_le (hlo.trans (interval_finite (μ k) _ (X.window l u k) _ ha hr))))

/-- Lower fraction of (18.1) from short-sum interval moments with
fixed interior lengths. ξ tends to zero only after the weight limit. -/
theorem interval (hx : X.Upper μ) {l u δ z : ℝ}
    (hd : 0 ≤ δ) (hd' : δ < 1/2)
    (hm : ∀ θ : ℝ, 0 < θ → θ < (1-2*δ)/3 →
      ∃ (v : Vector n) (b : ℕ → ℝ), X.Smooth μ v ∧ Tendsto b atTop (𝓝 z) ∧
        ∀ j, ∃ (ξ : ℝ) (Q : ℕ → ℝ), 0 < ξ ∧
          Tendsto (fun k => restricted (μ k) (X.inner l u ξ k) (v k)) atTop (𝓝 (b j)) ∧
          Tendsto Q atTop (𝓝 (b j*(1+(1+δ)/θ))) ∧
          ∀ᶠ k in atTop, (μ k).sq (X.inner l u ξ k) (v k) ≤ Q k) :
    z * ((1-2*δ)/(4+δ)) ≤ liminf (fun k => (μ k).mass (X.window l u k)) atTop := by
  let A := (1-2*δ)/3
  have hA : 0 < A := by unfold A; linarith
  have ht : Tendsto (fun θ => z*(θ/(1+δ+θ))) (𝓝[<] A) (𝓝 (z*((1-2*δ)/(4+δ)))) := by
    have hi : Tendsto (fun θ : ℝ => θ) (𝓝[<] A) (𝓝 A) := tendsto_id.mono_left nhdsWithin_le_nhds
    rw [show (1-2*δ)/(4+δ) = A/(1+δ+A) by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      unfold A
      ring]
    exact (hi.div (hi.const_add (1+δ)) (by positivity)).const_mul z
  refine (le_liminf_iff (isBoundedUnder_of_eventually_le
    (Eventually.of_forall fun k => (μ k).mass_le_one _)).isCoboundedUnder_ge
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun k => (μ k).mass_nonneg _))).mpr ?_
  apply Moments.lower_of_limit ht
  filter_upwards [Ioo_mem_nhdsLT hA] with θ hθ
  obtain ⟨hθ,hθ'⟩ := hθ
  obtain ⟨v,h,hv,hb,hdata⟩ := hm θ hθ hθ'
  let r := θ/(1+δ+θ)
  have hr : 0 < r := by unfold r; positivity
  apply Moments.lower_of_limit (hb.mul_const r)
  refine Eventually.of_forall fun j => ?_
  obtain ⟨ξ,Q,hξ,hfirst,hsecond,hq⟩ := hdata j
  convert interval_inner hx hv hξ hr.le hfirst hsecond hq using 1
  unfold r
  field_simp
  ring


def tail (X : Coordinate n) (a : ℝ) : Event n := fun k =>
  univ.filter fun i => X.L k i ≠ 0 ∧ a ≤ X.G k i

/-- The upper bound (18.2) uses no mollified second moments. -/
theorem tail_upper (hx : X.Upper μ) (a z : ℝ)
    (ht : ∀ y : ℝ, z < y → ∃ ξ m : ℝ, 0 < ξ ∧ m < y ∧
      Tendsto (fun k => (μ k).mass (univ.filter fun i => a - ξ ≤ X.Z k i)) atTop (𝓝 m)) :
    limsup (fun k => (μ k).mass (tail X a k)) atTop ≤ z := by
  refine (limsup_le_iff (isCoboundedUnder_le_of_eventually_le _
    (Eventually.of_forall fun k => (μ k).mass_nonneg (tail X a k)))
    (isBoundedUnder_of_eventually_le (Eventually.of_forall fun k =>
      (μ k).mass_le_one (tail X a k)))).mpr ?_
  intro y hy
  obtain ⟨ξ,m,hξ,hmy,hm⟩ := ht y hy
  have he := Coordinate.high_rare hx hξ
  unfold Rare at he
  filter_upwards [(hm.add he).eventually_lt_const (by simpa using hmy)] with k hk
  let A := univ.filter fun i => a - ξ ≤ X.Z k i
  have hs : tail X a k ⊆ A ∪ X.high ξ k := by
    intro i hi
    obtain ⟨hl,hg⟩ := (mem_filter.mp hi).2
    by_cases h : a - ξ ≤ X.Z k i
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hl,by linarith⟩)
  exact ((μ k).mass_mono hs).trans_lt ((union_le _ _ _).trans_lt hk)

/-- Exhaustion gives (18.3) for arbitrary divergent h, with strict
inequality at the threshold. -/
theorem size_of_intervals {h : ℕ → ℝ} (hh : Tendsto h atTop atTop)
    (hx : Tendsto X.σ atTop atTop) {z : ℕ → ℝ} {r : ℝ}
    (hz : Tendsto z atTop (𝓝 r))
    (hb : ∀ j : ℕ, z j ≤ liminf (fun k =>
      (μ k).mass (X.window (-((j:ℝ)+1)) (j+1) k)) atTop) :
    r ≤ liminf (fun k => (μ k).mass (univ.filter fun i =>
      exp (-X.d k - h k * X.σ k) < |X.L k i|)) atTop := by
  let E : Event n := fun k => univ.filter fun i => exp (-X.d k - h k * X.σ k) < |X.L k i|
  apply le_of_tendsto hz
  refine Eventually.of_forall fun j => ?_
  refine (hb j).trans (liminf_le_liminf ?_
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun k =>
      (μ k).mass_nonneg (X.window (-((j:ℝ)+1)) (j+1) k)))
    (isBoundedUnder_of_eventually_le (Eventually.of_forall fun k =>
      (μ k).mass_le_one (E k))).isCoboundedUnder_ge)
  filter_upwards [hh.eventually (eventually_ge_atTop ((j:ℝ)+1)),
    hx.eventually (eventually_gt_atTop 0)] with k hk hp
  apply (μ k).mass_mono
  intro i hi
  obtain ⟨hl,hg,_⟩ := (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [← Real.lt_log_iff_exp_lt (abs_pos.mpr hl)]
  unfold Coordinate.G at hg
  rw [lt_div_iff₀ hp] at hg
  linarith only [hg,mul_le_mul_of_nonneg_right hk hp.le]


/-- Conditional normalization of a restricted moment. -/
theorem normalized {m : ℕ} (p : Law m) (D : Finset (Fin m)) (f : Fin m → ℝ)
    (h : 0 < p.mass D) :
    (conditional p D).avg f = restricted p D f / p.mass D := by
  rw [conditional,dif_neg h.ne']
  unfold Law.avg restricted
  simp only [ite_mul, zero_mul]
  rw [← sum_filter,show univ.filter (· ∈ D) = D by ext; simp,Finset.sum_div]
  exact sum_congr rfl fun _ _ => by ring

/-- Passing from positive square measures to a signed product, as in §16. -/
theorem polarize {m : ℕ} (p : Law m) (f g : Fin m → ℝ) :
    p.avg (fun i => f i*g i) =
      (p.sq univ (fun i => f i+g i) - p.sq univ f - p.sq univ g)/2 := by
  unfold Law.avg Law.sq
  rw [← sum_sub_distrib,← sum_sub_distrib,Finset.sum_div]
  exact sum_congr rfl fun i _ => by ring

theorem normalize_square {D : Event n} {z a : ℝ} (hz : 0 < z)
    (hm : Tendsto (fun k => (μ k).mass (D k)) atTop (𝓝 z))
    (hs : Tendsto (fun k => (μ k).sq (D k) (v k)) atTop (𝓝 (z*a))) :
    Tendsto (fun k => (conditional (μ k) (D k)).sq univ (v k)) atTop (𝓝 a) := by
  have ht := hs.div hm hz.ne'
  rw [mul_div_cancel_left₀ _ hz.ne'] at ht
  refine ht.congr' ?_
  filter_upwards [hm.eventually_const_lt hz] with k hk
  exact (normalized (μ k) (D k) (fun i => (v k i)^2) hk).symm

open Projection

/-- Unnormalized component moment bounds on a short-sum rectangle. The
scalars A and B bound the two component norms after normalization. -/
def Parts {m : ℕ} (p : Law m) (D : Finset (Fin m)) (t : Fin m → ℝ) (A B : ℝ) : Prop :=
  0 ≤ A ∧ 0 ≤ B ∧ ∃ P Q R S : Fin m → ℝ,
  (∀ i, t i = 2 + P i + Q i + R i + S i) ∧
  restricted p D (fun i => |P i|^4) ≤ p.mass D * A^4 ∧
  restricted p D (fun i => |Q i|^4) ≤ p.mass D * A^4 ∧
  restricted p D (fun i => |R i|^3) ≤ p.mass D * B^3 ∧
  restricted p D (fun i => |S i|^3) ≤ p.mass D * B^3

/-- In Lemma 16.2 five nonnegative square measures suffice for the
second moments of PairData. The component bounds still have to come
from the arithmetic comparison. -/
theorem conditioned_pair {D : Event n} {z : ℝ} (hz : 0 < z)
    (hm : Tendsto (fun k => (μ k).mass (D k)) atTop (𝓝 z))
    (hv : Tendsto (fun k => (μ k).sq (D k) (v k)) atTop (𝓝 (z*(1+1/θ))))
    (hw : Tendsto (fun k => (μ k).sq (D k) (w k)) atTop (𝓝 (z*(1+1/θ))))
    (hs : Tendsto (fun k => (μ k).sq (D k) (fun i => v k i + w k i)) atTop
      (𝓝 (z*(4+2/θ))))
    (ht : Tendsto (fun k => (μ k).sq (D k) (t k)) atTop (𝓝 (z*(4+2*c))))
    (hu : Tendsto (fun k => (μ k).sq (D k) (fun i => t k i + (v k i + w k i))) atTop
      (𝓝 (z*((4+2/θ)+3*(4+2*c)))))
    {A B : ℕ → ℝ} (ha : Tendsto A atTop (𝓝 1.26)) (hb : Tendsto B atTop (𝓝 2.29))
    (hparts : ∀ᶠ k in atTop, Parts (μ k) (D k) (t k) (A k) (B k)) :
    PairData (conditioned μ D v w t) := by
  have hv' := normalize_square hz hm hv
  have hw' := normalize_square hz hm hw
  have hs' := normalize_square (v := fun k i => v k i + w k i) hz hm hs
  have ht' := normalize_square hz hm ht
  have hu' := normalize_square (v := fun k i => t k i + (v k i + w k i)) hz hm hu
  refine ⟨hv',hw',?_,?_,ht',A,B,ha,hb,?_⟩
  · have h := ((hs'.sub hv').sub hw').div_const 2
    rw [show ((4+2/θ)-(1+1/θ)-(1+1/θ))/2 = 1 by ring] at h
    exact h.congr (fun k => (polarize _ (v k) (w k)).symm)
  · have h := ((hu'.sub ht').sub hs').div_const 2
    rw [show ((4+2/θ)+3*(4+2*c)-(4+2*c)-(4+2/θ))/2 = 4+2*c by ring] at h
    exact h.congr (fun k => (polarize _ (t k) (fun i => v k i + w k i)).symm)
  · filter_upwards [hparts,hm.eventually_const_lt hz] with k hk hp
    obtain ⟨hA,hB,P,Q,R,S,hsum,hP,hQ,hR,hS⟩ := hk
    have bd (f : Fin (n k) → ℝ) (d : ℕ) (u : ℝ)
        (hf : restricted (μ k) (D k) (fun i => |f i|^d) ≤ (μ k).mass (D k) * u) :
        (conditional (μ k) (D k)).moment d f ≤ u := by
      rw [Law.moment,normalized _ _ _ hp,div_le_iff₀ hp,mul_comm u]
      exact hf
    exact ⟨hA,hB,P,Q,R,S,hsum,bd P _ _ hP,bd Q _ _ hQ,bd R _ _ hR,bd S _ _ hS⟩




/-- Symmetric integral convention for the standard normal CDF. -/
def Φ (a : ℝ) := 1/2 + (∫ x in (0:ℝ)..a, exp (-(x^2)/2)) / √(2*π)

theorem continuous_Φ : Continuous Φ := by
  have hc : Continuous (fun x : ℝ => exp (-(x^2)/2)) := by fun_prop
  apply continuous_const.add
  apply Continuous.div_const
  exact continuous_iff_continuousAt.mpr fun x =>
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt

def γ (l u ξ : ℝ) := Φ (u-ξ) - Φ (l+ξ)

theorem normal_limit {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (l u : ℝ) :
    Tendsto (fun j => γ l u (e j)) atTop (𝓝 (Φ u - Φ l)) := by
  have hu : Tendsto (fun j => u-e j) atTop (𝓝 u) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := u)).sub he
  have hl : Tendsto (fun j => l+e j) atTop (𝓝 l) := by
    simpa only [add_zero] using he.const_add l
  exact (continuous_Φ.continuousAt.tendsto.comp hu).sub
    (continuous_Φ.continuousAt.tendsto.comp hl)

/-- Finite open rectangles in Theorem 1.2 under a normalized test law. -/
theorem normal_rectangle (I : Box) (hx : X.Upper μ) (hy : Y.Upper μ)
    (hv : X.Smooth μ v) (hw : Y.Smooth μ w)
    {e : ℕ → ℝ} (hp : ∀ j, 0 < e j) (he : Tendsto e atTop (𝓝 0))
    (hcore : ∀ j,
      Tendsto (fun k => (μ k).mass (I.core X Y (e j) k)) atTop
        (𝓝 (γ I.l I.u (e j) * γ I.r I.s (e j))) ∧
      ∃ t : Vector n, PairData (conditioned μ (I.core X Y (e j)) v w t)) :
    (Φ I.u - Φ I.l) * (Φ I.s - Φ I.r) * (1/10^16) ≤
      liminf (fun k => (μ k).mass (I.target X Y k)) atTop :=
  rectangle I hx hy hv hw ((normal_limit he I.l I.u).mul (normal_limit he I.r I.s))
    (fun j => ⟨e j,hp j,hcore j⟩)

/-- Normalized-test version of (18.1) from the short-sum interval moments. -/
theorem normal_interval (hx : X.Upper μ) {l u δ : ℝ}
    (hd : 0 ≤ δ) (hd' : δ < 1/2)
    {e : ℕ → ℝ} (hp : ∀ j, 0 < e j) (he : Tendsto e atTop (𝓝 0))
    (hm : ∀ θ : ℝ, 0 < θ → θ < (1-2*δ)/3 →
      ∃ v : Vector n, X.Smooth μ v ∧
        ∀ j, ∃ Q : ℕ → ℝ,
          Tendsto (fun k => restricted (μ k) (X.inner l u (e j) k) (v k))
            atTop (𝓝 (γ l u (e j))) ∧
          Tendsto Q atTop (𝓝 (γ l u (e j)*(1+(1+δ)/θ))) ∧
          ∀ᶠ k in atTop, (μ k).sq (X.inner l u (e j) k) (v k) ≤ Q k) :
    (Φ u - Φ l) * ((1-2*δ)/(4+δ)) ≤
      liminf (fun k => (μ k).mass (X.window l u k)) atTop := by
  apply interval hx hd hd'
  intro θ hθ hθ'
  obtain ⟨V,hV,hQ⟩ := hm θ hθ hθ'
  refine ⟨V,fun j => γ l u (e j),hV,normal_limit he l u,?_⟩
  intro j
  obtain ⟨Q,hQ'⟩ := hQ j
  exact ⟨e j,Q,hp j,hQ'⟩

/-- Normalized-test version of (18.2) from the upper-tail law for Z. -/
theorem normal_tail (hx : X.Upper μ) (a : ℝ)
    {e : ℕ → ℝ} (hp : ∀ j, 0 < e j) (he : Tendsto e atTop (𝓝 0))
    (ht : ∀ j, Tendsto (fun k => (μ k).mass (univ.filter fun i =>
      a - e j ≤ X.Z k i)) atTop (𝓝 (1 - Φ (a-e j)))) :
    limsup (fun k => (μ k).mass (tail X a k)) atTop ≤ 1 - Φ a := by
  apply tail_upper hx
  intro y hy
  have ha : Tendsto (fun j => a-e j) atTop (𝓝 a) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := a)).sub he
  have hh := (tendsto_const_nhds (x := (1:ℝ))).sub (continuous_Φ.continuousAt.tendsto.comp ha)
  obtain ⟨j,hj⟩ := (hh.eventually_lt_const hy).exists
  exact ⟨e j,_,hp j,hj,ht j⟩

end QuadraticTwists.Gaussian
