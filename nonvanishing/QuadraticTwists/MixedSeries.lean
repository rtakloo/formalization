import QuadraticTwists.Projection
import Mathlib.Order.LiminfLimsup

/-! # Mixed Dirichlet series in §12

For the leading coefficient and an O(log X) error one can avoid the
second-order asymptotic of Hψ. The coefficients h(i) of ζ/L are
nonnegative for a real character. Sum the shared divisor last and use
the first absolute weighted sum of h to absorb the tail of L.
-/
noncomputable section
open Real Finset Filter Topology
namespace QuadraticTwists.MixedSeries

def cut (x : ℝ) := Icc 1 ⌊x⌋₊

theorem bounds {x : ℝ} {i : ℕ} (hi : i ∈ cut x) :
    0 < (i:ℝ) ∧ (i:ℝ) ≤ x := by
  obtain ⟨hp,hu⟩ := mem_Icc.mp hi
  have hx : 0 ≤ x := by
    by_contra! hh
    rw [Nat.floor_of_nonpos hh.le] at hu
    omega
  exact ⟨by exact_mod_cast hp,(Nat.le_floor_iff hx).mp hu⟩

theorem member {x : ℝ} {i : ℕ} (hp : 1 ≤ i) (hi : (i:ℝ) ≤ x) : i ∈ cut x :=
  mem_Icc.mpr ⟨hp,Nat.le_floor hi⟩

theorem count (x : ℝ) (hx : 1 ≤ x) : ((cut x).card : ℝ) ≤ x := by
  rw [cut,Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le (by linarith)

def coeff (m : ℕ → ℝ) (i : ℕ) :=
  ∑ a ∈ cut i, if a ∣ i then m a else 0

/-- Exact divisor reindexing with real endpoints. -/
theorem divisor_sum (m f : ℕ → ℝ) (x : ℝ) :
    ∑ i ∈ cut x, coeff m i * f i =
    ∑ a ∈ cut x, m a * ∑ b ∈ cut (x/a), f (a*b) := by
  have he (i) (hi : i ∈ cut x) :
      coeff m i * f i = ∑ a ∈ cut x, if a ∣ i then m a * f i else 0 := by
    unfold coeff
    rw [sum_mul]
    simp only [ite_mul,zero_mul]
    apply sum_subset
    · intro a ha
      exact member (mem_Icc.mp ha).1 ((bounds ha).2.trans (bounds hi).2)
    intro a ha hn
    exact if_neg (fun hd => hn (member (mem_Icc.mp ha).1
      (by exact_mod_cast Nat.le_of_dvd (mem_Icc.mp hi).1 hd)))
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_filter,mul_sum]
  have hp := (bounds ha).1
  have hn : 0 < a := by exact_mod_cast hp
  symm
  apply sum_bij (fun b _ => a*b)
  · intro b hb
    refine mem_filter.mpr ⟨member (Nat.mul_pos hn (mem_Icc.mp hb).1) ?_,dvd_mul_right _ _⟩
    rw [Nat.cast_mul,mul_comm]
    exact (le_div_iff₀ hp).mp (bounds hb).2
  · intro b _ c _ h
    exact Nat.eq_of_mul_eq_mul_left hn h
  · intro i hi
    obtain ⟨hi,b,rfl⟩ := mem_filter.mp hi
    refine ⟨b,member ?_ ?_,rfl⟩
    · have hh := (mem_Icc.mp hi).1
      exact Nat.pos_of_mul_pos_left hh
    rw [le_div_iff₀ hp,mul_comm,← Nat.cast_mul]
    exact (bounds hi).2
  · intros; rfl

def harmonic (x : ℝ) := ∑ b ∈ cut x, 1/(b:ℝ)
def h (m : ℕ → ℝ) (i : ℕ) := coeff m i / i
def H (m : ℕ → ℝ) (x : ℝ) := ∑ i ∈ cut x, h m i
def U (m : ℕ → ℝ) (x : ℝ) := ∑ i ∈ cut x, (i:ℝ)*h m i
def summatory (m : ℕ → ℝ) (x : ℝ) := ∑ a ∈ cut x, m a / a
def logPrefix (m : ℕ → ℝ) (x : ℝ) := ∑ a ∈ cut x, (m a / a) * log a

theorem expand_H (m : ℕ → ℝ) (x : ℝ) :
    H m x = ∑ a ∈ cut x, m a / a * harmonic (x/a) := by
  unfold H h
  refine Eq.trans (b := ∑ i ∈ cut x, coeff m i * (1 / (i:ℝ))) ?_ ?_
  · exact sum_congr rfl fun i _ => div_eq_mul_one_div _ _
  rw [divisor_sum m (fun i => 1 / (i:ℝ))]
  refine sum_congr rfl fun a _ => ?_
  unfold harmonic
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun b _ => by rw [Nat.cast_mul]; simp only [div_eq_mul_inv,mul_inv]; ring

theorem expand_U (m : ℕ → ℝ) (x : ℝ) :
    U m x = ∑ a ∈ cut x, m a * ⌊x/a⌋₊ := by
  have hu := divisor_sum m (fun _ => 1) x
  simp only [mul_one,sum_const,nsmul_eq_mul,cut,Nat.card_Icc,Nat.add_sub_cancel] at hu
  refine Eq.trans ?_ hu
  refine sum_congr rfl fun i hi => ?_
  exact mul_div_cancel₀ _ (bounds hi).1.ne'

/-- Standard harmonic estimate, stated with arbitrary admissible constants. -/
def HarmonicBound (γ C : ℝ) :=
  ∀ x : ℝ, 1 ≤ x → |harmonic x - (log x + γ)| ≤ C / x

/-- Fixed character data. m(a) = Möbius(a) ψ(a). The signed bounds are
weighted partial summation consequences of fixed-modulus Davenport,
the Dirichlet tail uses bounded partial sums of ψ. -/
structure Input (m ψ : ℕ → ℝ) (L C : ℝ) : Prop where
  pos : 0 < L
  const : 1 ≤ C
  bound : ∀ a, |m a| ≤ 1
  coeff_nn : ∀ i, 1 ≤ i → 0 ≤ coeff m i
  bounded : ∀ x : ℝ, 1 ≤ x → |summatory m x| ≤ C
  reciprocal : ∀ x : ℝ, 1 ≤ x → |log x * (summatory m x - 1 / L)| ≤ C
  derivative : ∀ x : ℝ, 1 ≤ x → |logPrefix m x| ≤ C
  tail : ∀ x : ℝ, 1 ≤ x → |summatory ψ x - L| ≤ C / x

variable {m ψ : ℕ → ℝ} {L C γ : ℝ} (D : Input m ψ L C)
include D

theorem h_nonneg {i : ℕ} (hi : 1 ≤ i) : 0 ≤ h m i :=
  div_nonneg (D.coeff_nn i hi) (Nat.cast_nonneg _)

theorem U_bound {x : ℝ} (hx : 1 ≤ x) : U m x ≤ (C+1)*x := by
  have he : U m x - summatory m x * x ≤ ∑ _i ∈ cut x, (1:ℝ) := by
    rw [expand_U,summatory,sum_mul,← sum_sub_distrib]
    refine sum_le_sum fun a ha => ?_
    have hp := (bounds ha).1
    have hn : 0 ≤ x/a := by exact div_nonneg (by linarith) hp.le
    rw [show m a * ⌊x/a⌋₊ - m a / a * x = m a * ((⌊x/a⌋₊:ℝ) - x/a) by ring]
    rcases abs_le.mp (D.bound a) with ⟨hm,_⟩
    nlinarith only [mul_nonneg (sub_nonneg.mpr (Nat.floor_le hn)) (sub_nonneg.mpr hm),
      Nat.lt_floor_add_one (x/a)]
  rw [sum_const,nsmul_eq_mul,mul_one] at he
  linarith only [he,count x hx,mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (D.bounded x hx)) (by linarith : 0 ≤ x)]


def E (γ C : ℝ) := C * (3 + |γ|)

theorem H_bound (hγ : HarmonicBound γ C) {x : ℝ} (hx : 1 ≤ x) :
    |H m x - log x / L| ≤ E γ C := by
  have hp : 0 < x := by linarith
  have hc : 0 < C := by linarith [D.const]
  have h₁ : |H m x - ((log x + γ) * summatory m x - logPrefix m x)| ≤ C := by
    rw [expand_H,summatory,logPrefix,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b := ∑ _a ∈ cut x, C/x) (sum_le_sum ?_) ?_
    · intro a ha
      have hpa := (bounds ha).1
      have hqa := (bounds ha).2
      rw [show m a / a * harmonic (x/a) - ((log x + γ) * (m a / a) - m a / a * log a) =
          (m a / a)*(harmonic (x/a)-(log (x/a)+γ)) by
            rw [Real.log_div hp.ne' hpa.ne']; ring, abs_mul,abs_div,abs_of_pos hpa]
      refine le_trans (mul_le_mul (div_le_div_of_nonneg_right (D.bound a) hpa.le)
          (hγ _ ((one_le_div hpa).mpr hqa)) (abs_nonneg _) (by positivity)) ?_
      exact le_of_eq (by field_simp)
    · rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (count x hx) (by positivity : 0 ≤ C/x)).trans_eq
        (mul_div_cancel₀ _ hp.ne')
  have h₂ : |γ*summatory m x| ≤ |γ| * C := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (D.bounded x hx) (abs_nonneg _)
  have h₃ := D.reciprocal x hx
  have h₄ := D.derivative x hx
  unfold E
  rw [abs_le] at h₁ h₂ h₃ h₄ ⊢
  rw [show log x / L = log x*(1/L) by ring]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

def rectangle (m ψ : ℕ → ℝ) (R S : ℝ) :=
  ∑ i ∈ cut R, ∑ j ∈ cut S, h m i * h m j * summatory ψ (min (R/i) (S/j))

theorem rectangular_error {R S : ℝ} (hr : 1 ≤ R) (hs : 1 ≤ S) :
    |rectangle m ψ R S - L * H m R * H m S| ≤
    C * (C+1) * (H m R + H m S) := by
  have hp : 0 < R := by linarith
  have hq : 0 < S := by linarith
  have hc : 0 < C := by linarith [D.const]
  have hn (x : ℝ) : 0 ≤ H m x :=
    sum_nonneg fun i hi => h_nonneg D (mem_Icc.mp hi).1
  have hmain : L * H m R * H m S =
      ∑ i ∈ cut R, ∑ j ∈ cut S, h m i * h m j * L := by
    unfold H
    rw [mul_sum (cut R) _ L,sum_mul]
    exact sum_congr rfl fun _ _ => by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [rectangle,hmain,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let w (i j : ℕ) := C / R * (i*h m i)*h m j + C / S * h m i*(j*h m j)
  refine le_trans (b := ∑ i ∈ cut R, ∑ j ∈ cut S, w i j) (sum_le_sum ?_) ?_
  · intro i hi
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    have hpi := (bounds hi).1
    have hpj := (bounds hj).1
    have h₁ := h_nonneg D (mem_Icc.mp hi).1
    have h₂ := h_nonneg D (mem_Icc.mp hj).1
    have ht := D.tail (min (R/i) (S/j))
      (le_min ((one_le_div hpi).mpr (bounds hi).2) ((one_le_div hpj).mpr (bounds hj).2))
    rw [← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg h₁ h₂)]
    have hb : C / min (R/i) (S/j) ≤ C / (R/i) + C / (S/j) := by
      rcases min_choice (R/i) (S/j) with he|he
      · rw [he]; exact le_add_of_nonneg_right (by positivity)
      · rw [he]; exact le_add_of_nonneg_left (by positivity)
    exact (mul_le_mul_of_nonneg_left (ht.trans hb) (mul_nonneg h₁ h₂)).trans_eq (by
      unfold w
      simp only [div_div_eq_mul_div]
      ring)
  · have he : ∑ i ∈ cut R, ∑ j ∈ cut S, w i j =
        (C/R * U m R)*H m S + (C/S * U m S)*H m R := by
      unfold w H U
      rw [mul_sum (cut R) _ (C/R),sum_mul,mul_sum (cut S) _ (C/S),mul_sum (cut R),← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_add_distrib,mul_sum,sum_mul]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    have hb (x : ℝ) (hx : 1 ≤ x) : C/x * U m x ≤ C*(C+1) := by
      have hu : 0 < x := by linarith
      exact (mul_le_mul_of_nonneg_left (U_bound D hx) (by positivity : 0 ≤ C/x)).trans_eq
        (by field_simp;ring)
    rw [he,mul_add,add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_right (hb S hs) (hn R))
      (mul_le_mul_of_nonneg_right (hb R hr) (hn S))


def B (γ C L : ℝ) := E γ C + 1/L
def cost (γ C L : ℝ) := 2*C*(C+1)*B γ C L + 2*L*(B γ C L)^2

/-- Uniform shifted rectangle. This also bounds the unshifted square
upon taking a=b=1. -/
theorem shifted (hγ : HarmonicBound γ C) {X a b : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (ha' : a ≤ X) (hb' : b ≤ X) :
    |rectangle m ψ (X/a) (X/b) - (log X)^2 / L| ≤
      cost γ C L * (1+log X) * (1+log a+log b) := by
  have hx := ha.trans ha'
  have xp : 0 < X := by linarith
  have hc : 0 < C := by linarith [D.const]
  have hl := D.pos
  have he : 0 < E γ C := by unfold E; positivity
  have ht : 0 ≤ log X := log_nonneg hx
  have hn : 0 ≤ log a := log_nonneg ha
  have hm : 0 ≤ log b := log_nonneg hb
  let K := B γ C L
  let t := 1+log X
  let q := 1+log a+log b
  let u := log X / L
  have hk : 0 < K := by unfold K B; positivity
  have hq : 1 ≤ q := by unfold q; linarith
  have hq' : 0 < q := by linarith
  have htp : 0 < t := by unfold t; positivity
  have hub : u ≤ K*t := by
    unfold u K B t
    rw [div_eq_mul_one_div]
    nlinarith only [he,show 0 < 1/L by positivity,mul_nonneg he.le ht]
  have bound (d : ℝ) (hd : 1 ≤ d) (hd' : d ≤ X) (hdq : log d ≤ q) :
      0 ≤ H m (X/d) ∧ H m (X/d) ≤ K*t ∧ |H m (X/d) - u| ≤ K*q := by
    have dp : 0 < d := by linarith
    have hd₁ := log_nonneg hd
    have h := H_bound D hγ ((one_le_div dp).mpr hd')
    rw [Real.log_div xp.ne' dp.ne',sub_div] at h
    refine ⟨sum_nonneg (fun i hi => h_nonneg D (mem_Icc.mp hi).1),?_,?_⟩
    · have hu : u + E γ C ≤ K*t := by
        unfold u K B t
        rw [div_eq_mul_one_div]
        nlinarith only [he,show 0 < 1/L by positivity,mul_nonneg he.le ht]
      apply le_trans _ hu
      unfold u
      linarith only [abs_le.mp h,div_nonneg hd₁ hl.le]
    · have hu : E γ C + log d/L ≤ K*q := by
        unfold K B
        rw [add_mul,div_eq_mul_one_div (log d)]
        exact add_le_add (le_mul_of_one_le_right he.le hq)
          (by rw [mul_comm (1/L)]; exact mul_le_mul_of_nonneg_right hdq (by positivity))
      refine le_trans ?_ hu
      unfold u
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp h,div_nonneg hd₁ hl.le]
  obtain ⟨hr,hr',hr''⟩ := bound a ha ha' (by unfold q; linarith)
  obtain ⟨hs,hs',hs''⟩ := bound b hb hb' (by unfold q; linarith)
  have hmain : |L * H m (X/a) * H m (X/b) - (log X)^2/L| ≤ 2*L*K^2*t*q := by
    have heq : L * H m (X/a) * H m (X/b) - (log X)^2/L =
        L*((H m (X/a)-u)*H m (X/b)+u*(H m (X/b)-u)) := by
      unfold u; field_simp; ring
    rw [heq,abs_mul,abs_of_pos hl]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hl.le).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hs,abs_of_nonneg (show 0 ≤ u by unfold u; positivity)]
    exact (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul hr'' hs' hs (by positivity))
      (mul_le_mul hub hs'' (abs_nonneg _) (by positivity))) hl.le).trans_eq (by ring)
  have hd := rectangular_error D ((one_le_div (by linarith : 0 < a)).mpr ha')
    ((one_le_div (by linarith : 0 < b)).mpr hb')
  have hsupp := hd.trans (mul_le_mul_of_nonneg_left (add_le_add hr' hs') (by positivity))
  have hbnd := hsupp.trans (le_mul_of_one_le_right (by positivity) hq)
  exact (abs_sub_le _ _ _).trans ((add_le_add hbnd hmain).trans_eq
    (by unfold cost K t q; ring))


omit D in
theorem empty_cut {y : ℝ} (hy : y < 1) : cut y = ∅ := by
  ext i
  constructor
  swap
  · simp
  intro hi
  exfalso
  have he : (1:ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
  exact not_le_of_gt hy (he.trans (bounds hi).2)

def loss (γ C L : ℝ) := cost γ C L + 1/L

theorem all_shifts (hγ : HarmonicBound γ C) {X a b : ℝ}
    (hx : 1 ≤ X) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |rectangle m ψ (X/a) (X/b) - (log X)^2 / L| ≤
      loss γ C L * (1+log X) * (1+log a+log b) := by
  have hl := D.pos
  have hc : 0 < C := by linarith [D.const]
  have hco : 0 ≤ cost γ C L := by unfold cost B E; positivity
  have ht := log_nonneg hx
  have hu := log_nonneg ha
  have hv := log_nonneg hb
  by_cases h : a ≤ X ∧ b ≤ X
  · exact (shifted D hγ ha hb h.1 h.2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity : 0 ≤ 1/L)) (by positivity)) (by positivity))
  have he : rectangle m ψ (X/a) (X/b) = 0 ∧ log X ≤ 1+log a+log b := by
    rcases not_and_or.mp h with hh|hh
    · have he := empty_cut ((div_lt_one (by linarith : 0 < a)).mpr (lt_of_not_ge hh))
      exact ⟨by simp [rectangle,he], by linarith [Real.log_le_log (by linarith : 0 < X) (lt_of_not_ge hh).le]⟩
    · have he := empty_cut ((div_lt_one (by linarith : 0 < b)).mpr (lt_of_not_ge hh))
      exact ⟨by simp [rectangle,he], by linarith [Real.log_le_log (by linarith : 0 < X) (lt_of_not_ge hh).le]⟩
  rw [he.1,zero_sub,abs_neg,abs_of_nonneg (by positivity : 0 ≤ log X ^ 2/L)]
  rw [show log X ^ 2/L = 1/L * log X * log X by ring]
  unfold loss
  exact mul_le_mul (mul_le_mul (le_add_of_nonneg_left hco) (by linarith) ht
    (by positivity)) he.2 ht (by positivity)

/-- The factor W is the product at P. The main coefficient uses only
the value of G at the origin and its first absolute logarithmic moments. -/
theorem convolution {ι : Type*} (hγ : HarmonicBound γ C) (g a b : ι → ℝ)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, 1 ≤ b i)
    (hg : Summable g)
    (hw : Summable (fun i => |g i| * (1+log (a i)+log (b i))))
    {W Q : ℝ} (hW : W ≠ 0) (hval : ∑' i, g i = Q^2/W)
    {X : ℝ} (hx : 1 ≤ X)
    {Z : ℝ} (hid : HasSum (fun i => g i * rectangle m ψ (X/a i) (X/b i)) Z) :
    |4*L*W*Z - 4*Q^2*(log X)^2| ≤
      |4*L*W| * (loss γ C L * (1+log X)) *
        ∑' i, |g i| * (1+log (a i)+log (b i)) := by
  let d := (log X)^2/L
  let k := loss γ C L * (1+log X)
  have hl := D.pos
  have hsum : |Z - (∑' i, g i)*d| ≤ k * ∑' i, |g i| * (1+log (a i)+log (b i)) := by
    apply le_of_tendsto_of_tendsto' (hid.sub (hg.hasSum.mul_right d)).abs (hw.hasSum.mul_left k)
    intro S
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    dsimp only
    rw [← mul_sub,abs_mul,mul_left_comm k]
    exact mul_le_mul_of_nonneg_left (all_shifts D hγ hx (ha i) (hb i)) (abs_nonneg _)
  have he : 4*L*W*Z - 4*Q^2*(log X)^2 = 4*L*W*(Z-(∑' i, g i)*d) := by
    rw [hval]
    unfold d
    field_simp
    ring
  rw [he,abs_mul,mul_assoc |4*L*W|]
  exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)


omit D in
/-- After division by 4H² the leading coefficient is exactly the
integral of the local test, here denoted by T. -/
theorem normalized {X Z N : ℕ → ℝ} {W Q A : ℝ} (T : ℝ)
    (hx : Tendsto X atTop atTop) (hq : 0 < Q)
    (hn : Tendsto (fun k => N k / log (X k)) atTop (𝓝 Q))
    (hz : ∀ᶠ k in atTop,
      |4*L*W*Z k - 4*Q^2*(log (X k))^2| ≤ A*(1+log (X k))) :
    Tendsto (fun k => 4*L*W*Z k*T / (4*(N k)^2)) atTop (𝓝 T) := by
  have ht := Real.tendsto_log_atTop.comp hx
  have hp : ∀ᶠ k in atTop, 0 < log (X k) := ht.eventually (eventually_gt_atTop 0)
  have hi : Tendsto (fun k => (log (X k))⁻¹) atTop (𝓝 0) := ht.inv_tendsto_atTop
  have he : Tendsto (fun k => (4*L*W*Z k - 4*Q^2*(log (X k))^2)/(log (X k))^2)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hb := ((hi.pow 2).add hi).const_mul A
    norm_num at hb
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hb
    filter_upwards [hz,hp] with k hk hl
    simp only [Function.comp_apply,abs_div,abs_of_nonneg (sq_nonneg (log (X k)))]
    exact (div_le_div_of_nonneg_right hk (sq_nonneg _)).trans_eq (by field_simp;ring)
  have hd := (hn.pow 2).const_mul 4
  have hf := (((he.add_const (4*Q^2)).mul_const T).div hd (by positivity))
  rw [zero_add,mul_div_cancel_left₀ _ (by positivity : 4*Q^2 ≠ 0)] at hf
  apply hf.congr'
  filter_upwards [hp,hn.eventually_const_lt hq] with k hk hk'
  have hz' : 0 < N k := by
    have hh := (lt_div_iff₀ hk).mp hk'
    rwa [zero_mul] at hh
  field_simp

omit D in
theorem euler_value (p e : ℝ) (hp : 1 < p) :
    1 + 2*((1-e)/(p-1)) + ((p-2)*e+1)/(p-1)^2 = (1-e/p)/(1-1/p)^2 := by
  have hp' : 0 < p := by linarith
  have hn : 0 < p-1 := by linarith
  have hu : 0 < 1-1/p := sub_pos.mpr ((div_lt_one hp').mpr (by linarith))
  field_simp
  ring


/-- Leading term of the mixed mollified sum including all local factors.
The coefficient identity with the Euler expansion is an explicit input. -/
theorem mixed_limit {ι : Type*} (hγ : HarmonicBound γ C) (g a b : ι → ℝ)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, 1 ≤ b i)
    (hg : Summable g)
    (hw : Summable (fun i => |g i| * (1+log (a i)+log (b i))))
    {W Q : ℝ} (hW : W ≠ 0) (hval : ∑' i, g i = Q^2/W)
    {X Z N : ℕ → ℝ} (T : ℝ) (hx : Tendsto X atTop atTop) (hq : 0 < Q)
    (hn : Tendsto (fun k => N k / log (X k)) atTop (𝓝 Q))
    (hid : ∀ᶠ k in atTop, HasSum
      (fun i => g i * rectangle m ψ (X k/a i) (X k/b i)) (Z k)) :
    Tendsto (fun k => 4*L*W*Z k*T / (4*(N k)^2)) atTop (𝓝 T) := by
  let A := |4*L*W| * loss γ C L * ∑' i, |g i| * (1+log (a i)+log (b i))
  apply normalized (A := A) T hx hq hn
  filter_upwards [hx.eventually (eventually_ge_atTop 1),hid] with k hk hi
  exact (convolution D hγ g a b ha hb hg hw hW hval hk hi).trans_eq (by unfold A; ring)

end QuadraticTwists.MixedSeries
