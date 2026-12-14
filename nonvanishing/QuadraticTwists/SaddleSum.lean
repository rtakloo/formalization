import QuadraticTwists.Poisson
import QuadraticTwists.Saddle
import QuadraticTwists.Cost
import QuadraticTwists.SmoothMellin

/-! # Summing the error in Lemma 6.1

The gcd removes both small denominators in a single step. We bound
the multiplicity by injecting the contributing tuples into two
divisor-pair sets and a two-element set of signs.
-/
noncomputable section
namespace QuadraticTwists.SaddleSum
open Real Finset Poisson Arithmetic Arithmetic.TraceError

abbrev Triple := ℕ × ℤ × ℤ

def x (t : Triple) := t.2.1.natAbs * t.2.2.natAbs
def y (Z : ℕ) (t : Triple) := Z - x t
def Candidate (Z : ℕ) (t : Triple) : Prop :=
  0 < t.1 ∧ 0 < t.2.1*t.2.2 ∧ x t < Z ∧ t.1 ∣ y Z t

variable {Q v Z g n : ℕ} {D E : Primitive} {i : Period Q D} {j : Period Q E}
variable {t : Triple} {S : Finset Triple} {A U K : ℝ}

open scoped Classical

theorem ab_eq (ht : Candidate Z t) : (x t : ℤ) = t.2.1*t.2.2 := by
  rw [x, ← Int.natAbs_mul, Int.natAbs_of_nonneg ht.2.1.le]

theorem x_pos (ht : Candidate Z t) : 0 < x t := by
  have h : (0:ℤ) < x t := (ab_eq ht).symm ▸ ht.2.1
  exact_mod_cast h

theorem y_pos (ht : Candidate Z t) : 0 < y Z t := Nat.sub_pos_of_lt ht.2.2.1

def candidates (Z : ℕ) : Finset Triple :=
  let R := Icc (-(Z:ℤ)) (Z:ℤ)
  ((Icc 1 Z) ×ˢ R ×ˢ R).filter (Candidate Z)

theorem mem_candidates : t ∈ candidates Z ↔ Candidate Z t := by
  refine ⟨fun ht => (mem_filter.mp ht).2, fun ht => ?_⟩
  have h := x_pos ht
  have ha : 0 < t.2.1.natAbs := Nat.pos_of_mul_pos_right h
  have hb : 0 < t.2.2.natAbs := Nat.pos_of_mul_pos_left h
  have h₁ : t.2.1.natAbs ≤ Z :=
    (Nat.le_mul_of_pos_right _ hb).trans ht.2.2.1.le
  have h₂ : t.2.2.natAbs ≤ Z :=
    (Nat.le_mul_of_pos_left _ ha).trans ht.2.2.1.le
  have hc := (Nat.le_of_dvd (y_pos ht) ht.2.2.2).trans (Nat.sub_le _ _)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ht.1,hc⟩,
    mem_product.mpr ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩⟩,ht⟩

def occurs (g n : ℕ) (t : Triple) : Prop :=
  g ∣ t.2.1.natAbs ∧ g ∣ t.2.2.natAbs ∧ x t = g^2*n

def code (g Z : ℕ) (t : Triple) : Bool × (ℕ × ℕ) × ℕ × ℕ :=
  (decide (0 < t.2.1), (t.2.1.natAbs/g, t.2.2.natAbs/g), t.1, y Z t / t.1)

def decode (g : ℕ) (z : Bool × (ℕ × ℕ) × ℕ × ℕ) : Triple :=
  let f := fun n : ℕ => if z.1 then ((g*n:ℕ):ℤ) else -((g*n:ℕ):ℤ)
  (z.2.2.1, f z.2.1.1, f z.2.1.2)

theorem recover (ht : Candidate Z t) (h : occurs g n t) :
    decode g (code g Z t) = t := by
  obtain ⟨c,a,b⟩ := t
  have hab : 0 < a*b := ht.2.1
  rcases h with ⟨ha,hb,_⟩
  change g ∣ a.natAbs at ha
  change g ∣ b.natAbs at hb
  dsimp [decode,code]
  rw [Nat.mul_div_cancel' ha, Nat.mul_div_cancel' hb]
  rcases mul_pos_iff.mp hab with h | h
  · simp [h.1,Int.natAbs_of_nonneg h.1.le,Int.natAbs_of_nonneg h.2.le]
  · simp [not_lt.mpr h.1.le,Int.natCast_natAbs,abs_of_neg h.1,abs_of_neg h.2]

theorem factors (hg : 0 < g) (ht : Candidate Z t) (h : occurs g n t) :
    code g Z t ∈ (univ : Finset Bool) ×ˢ n.divisorsAntidiagonal ×ˢ
      (Z - g^2*n).divisorsAntidiagonal := by
  have hpos : 0 < g^2*n := h.2.2 ▸ x_pos ht
  have hn := Nat.pos_of_mul_pos_left hpos
  have hy : y Z t = Z - g^2*n := by rw [y,h.2.2]
  refine mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
    ⟨?_,hn.ne'⟩, Nat.mem_divisorsAntidiagonal.mpr ?_⟩⟩
  · apply Nat.eq_of_mul_eq_mul_left (pow_pos hg 2)
    dsimp [code]
    rw [← h.2.2,x, sq,mul_mul_mul_comm,Nat.mul_div_cancel' h.1,Nat.mul_div_cancel' h.2.1]
  · rw [← hy]
    exact ⟨Nat.mul_div_cancel' ht.2.2.2,(y_pos ht).ne'⟩

theorem multiplicity (hS : ∀ t ∈ S, Candidate Z t) (hg : 0 < g) :
    ((S.filter (occurs g n)).card:ℝ) ≤ 2*(tau n*tau (Z-g^2*n)) := by
  have hi : Set.InjOn (code g Z) ↑(S.filter (occurs g n)) := by
    intro a ha b hb h
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    exact (recover (hS _ ha) ha').symm.trans
      ((congrArg (decode g) h).trans (recover (hS _ hb) hb'))
  have hc := Finset.card_le_card_of_injOn (code g Z)
    (fun a ha => factors hg (hS a (mem_filter.mp ha).1) (mem_filter.mp ha).2) hi
  rw [card_product,card_product,card_univ,Fintype.card_bool] at hc
  unfold tau
  exact_mod_cast hc


def T (Z g : ℕ) := Z / g^2

def endpoint (T r : ℕ) : ℝ := 1 / (((r:ℝ)+1)*(((T-1:ℕ):ℝ) - r))^(1/4:ℝ)

def factor (Z : ℕ) (t : Triple) : ℝ := ((x t:ℝ)*(y Z t:ℝ))^(1/4:ℝ)

def envelope (Z g r : ℕ) (t : Triple) : ℝ :=
  if occurs g (r+1) t then endpoint (T Z g) r else 0

theorem divides (h : g ∣ Q) : g^2 ∣ Q^2*v := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h _) v

theorem recover_T (h : g^2 ∣ Z) : g^2 * T Z g = Z := Nat.mul_div_cancel' h

theorem nz_T (h : g^2 ∣ Z) (hz : 0 < Z) : 0 < T Z g := by
  apply Nat.pos_of_mul_pos_left (a := g^2)
  rwa [recover_T h]

theorem le_T : T Z g ≤ Z := Nat.div_le_self _ _

theorem endpoint_nonneg {T r : ℕ} (hr : r ∈ range (T-1)) : 0 ≤ endpoint T r := by
  have ht : (r:ℝ) < ((T-1:ℕ):ℝ) := by exact_mod_cast mem_range.mp hr
  unfold endpoint
  have h := sub_pos.mpr ht
  positivity

theorem envelope_nonneg {r : ℕ} (hr : r ∈ range (T Z g-1)) :
    0 ≤ envelope Z g r t := by
  unfold envelope
  split
  · exact endpoint_nonneg hr
  · exact le_rfl

theorem group_exists (ht : Candidate Z t) (hd : g^2 ∣ Z)
    (ha : g ∣ t.2.1.natAbs) (hb : g ∣ t.2.2.natAbs) :
    ∃ r ∈ range (T Z g-1), occurs g (r+1) t := by
  have h : g^2 ∣ x t := by rw [x, sq]; exact mul_dvd_mul ha hb
  obtain ⟨n,hx⟩ := h
  have hl := x_pos ht
  rw [hx] at hl
  have hn := Nat.pos_of_mul_pos_left hl
  have hr : n < T Z g := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (g^2))
    rw [← hx,recover_T hd]
    exact ht.2.2.1
  exact ⟨n-1,mem_range.mpr (by omega),ha,hb,by rwa [Nat.sub_add_cancel hn]⟩

theorem scale (hd : g^2 ∣ Z) (hg : 0 < g) {r : ℕ}
    (hr : r ∈ range (T Z g-1)) (ho : occurs g (r+1) t) :
    (g:ℝ)/factor Z t = endpoint (T Z g) r := by
  have htr : r < T Z g-1 := mem_range.mp hr
  have hl : (r:ℝ) < ((T Z g-1:ℕ):ℝ) := by exact_mod_cast htr
  have hy : y Z t = g^2 * ((T Z g-1)-r) := by
    rw [y, ho.2.2, show T Z g - 1 - r = T Z g - (r+1) by omega,
        Nat.mul_sub,recover_T hd]
  have h₁ : ((g:ℝ)^4)^(1/4:ℝ) = g := by
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  rw [factor,hy,ho.2.2,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub htr.le]
  rw [show (g:ℝ)^2*((r:ℝ)+1)*((g:ℝ)^2*(((T Z g-1:ℕ):ℝ)-r)) =
      (g:ℝ)^4*(((r:ℝ)+1)*(((T Z g-1:ℕ):ℝ)-r)) by ring,
      Real.mul_rpow (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr hl.le)),h₁]
  rw [endpoint,div_mul_eq_div_div,div_self (by positivity : (g:ℝ) ≠ 0)]

theorem endpoint_bound (hd : g^2 ∣ Z) (hz : 0 < Z) :
    ∑ r ∈ range (T Z g-1), endpoint (T Z g) r ≤ 2*√(Z:ℝ) := by
  have he : T Z g - 1 + 1 = T Z g := Nat.sub_add_cancel (nz_T hd hz)
  have htop : (((T Z g-1:ℕ):ℝ)+1) ≤ (Z:ℝ) := by
    exact_mod_cast he.trans_le (Nat.div_le_self Z _)
  exact (Saddle.endpoint_sum (T Z g-1)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htop) (by norm_num))


theorem middle (hg : 0 < g) (hd : g^2 ∣ Z) {r : ℕ} (hr : r ∈ range (T Z g-1)) :
    r+1 ≤ Z ∧ 0 < Z - g^2*(r+1) := by
  have ht : r+1 < T Z g := by have := mem_range.mp hr; omega
  exact ⟨ht.le.trans le_T,Nat.sub_pos_of_lt
    ((Nat.mul_lt_mul_of_pos_left ht (pow_pos hg 2)).trans_eq (recover_T hd))⟩

theorem sum_one (hS : ∀ t ∈ S, Candidate Z t) (hg : 0 < g) (hd : g^2 ∣ Z)
    (hb : ∀ m : ℕ, 0 < m → m ≤ Z → tau m ≤ U)
    {r : ℕ} (hr : r ∈ range (T Z g-1)) :
    ∑ t ∈ S, envelope Z g r t ≤ 2*U^2 * endpoint (T Z g) r := by
  obtain ⟨hm,hn⟩ := middle hg hd hr
  have uh := hb _ (Nat.succ_pos r) hm
  have hU : 0 ≤ U := (show 0 ≤ tau (r+1) by unfold tau; positivity).trans uh
  have hl := mul_le_mul uh (hb _ hn (Nat.sub_le _ _)) (by unfold tau; positivity) hU
  unfold envelope
  rw [← Finset.sum_filter, sum_const,nsmul_eq_mul,sq]
  exact mul_le_mul_of_nonneg_right
    ((multiplicity hS hg).trans (mul_le_mul_of_nonneg_left hl (by norm_num)))
    (endpoint_nonneg hr)

theorem sum_group (hS : ∀ t ∈ S, Candidate Z t) (hg : 0 < g) (hd : g^2 ∣ Z)
    (hz : 0 < Z) (hb : ∀ m : ℕ, 0 < m → m ≤ Z → tau m ≤ U) :
    ∑ t ∈ S, ∑ r ∈ range (T Z g-1), envelope Z g r t ≤ 4*U^2*√(Z:ℝ) := by
  rw [sum_comm]
  apply (sum_le_sum fun r hr => sum_one hS hg hd hb hr).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (endpoint_bound hd hz)
    (by positivity : 0 ≤ 2*U^2)).trans_eq (by ring)

def budget (Q Z : ℕ) (t : Triple) :=
  ∑ p ∈ Q.divisorsAntidiagonal, ∑ r ∈ range (T Z p.1-1), envelope Z p.1 r t

theorem budget_nonneg (Q Z : ℕ) (t : Triple) : 0 ≤ budget Q Z t :=
  sum_nonneg fun _ _ => sum_nonneg fun _ hr => envelope_nonneg hr

theorem covers (ht : Candidate (Q^2*v) t) (hQ : 0 < Q) (hg : 0 < g) (hgQ : g ∣ Q)
    (ha : (g:ℤ) ∣ t.2.1) (hb : (g:ℤ) ∣ t.2.2) :
    (g:ℝ)/factor (Q^2*v) t ≤ budget Q (Q^2*v) t := by
  let p : ℕ × ℕ := (g, Q/g)
  have hmem : p ∈ Q.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr
    ⟨Nat.mul_div_cancel' hgQ,hQ.ne'⟩
  have hd : g^2 ∣ Q^2*v := divides hgQ
  obtain ⟨r,hr,ho⟩ := group_exists ht hd
    (by simpa using Int.natAbs_dvd_natAbs.mpr ha) (by simpa using Int.natAbs_dvd_natAbs.mpr hb)
  let Z := Q^2*v
  have h₁ : (∑ k ∈ range (T Z g-1), envelope Z g k t) ≤ budget Q Z t :=
    single_le_sum (f := fun p : ℕ × ℕ =>
      ∑ k ∈ range (T Z p.1-1), envelope Z p.1 k t)
      (fun _ _ => sum_nonneg fun _ hk => envelope_nonneg hk) hmem
  have h₂ : envelope Z g r t ≤ ∑ k ∈ range (T Z g-1), envelope Z g k t :=
    single_le_sum (f := fun k => envelope Z g k t) (fun _ hk => envelope_nonneg hk) hr
  have h₃ : (g:ℝ)/factor Z t = envelope Z g r t := by
    rw [envelope,if_pos ho,scale hd hg hr ho]
  exact h₃.trans_le (h₂.trans h₁)

theorem budget_sum (hS : ∀ t ∈ S, Candidate (Q^2*v) t) (hQ : 0 < Q) (hv : 0 < v)
    (hb : ∀ m : ℕ, 0 < m → m ≤ Q^2*v → tau m ≤ U) :
    ∑ t ∈ S, budget Q (Q^2*v) t ≤ 4*U^3*√((Q^2*v:ℕ):ℝ) := by
  have hqz : Q ≤ Q^2*v := by
    rw [sq]
    exact (Nat.le_mul_of_pos_right _ hQ).trans (Nat.le_mul_of_pos_right _ hv)
  have hz : 0 < Q^2*v := by positivity
  unfold budget
  rw [sum_comm]
  apply le_trans (b := ∑ _p ∈ Q.divisorsAntidiagonal, 4*U^2*√((Q^2*v:ℕ):ℝ))
  · apply sum_le_sum
    intro p hp
    have hm := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hh : 0 < p.1*p.2 := hm.symm ▸ hQ
    exact sum_group hS (Nat.pos_of_mul_pos_right hh) (divides ⟨p.2,hm.symm⟩) hz hb
  · rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (hb Q hQ hqz)
      (by positivity : 0 ≤ 4*U^2*√((Q^2*v:ℕ):ℝ))).trans_eq (by ring)


/-- Extend the coefficient by zero at c=0. -/
def coefficient (i : Period Q D) (j : Period Q E) (v : ℕ) (t : Triple) : ℂ :=
  if h : 0 < t.1 then
    letI : NeZero t.1 := ⟨h.ne'⟩
    P t.1 i j v t.2.1 t.2.2
  else 0

theorem coefficient_eq (i : Period Q D) (j : Period Q E) (v : ℕ) (t : Triple)
    [NeZero t.1] : coefficient i j v t = P t.1 i j v t.2.1 t.2.2 := by
  rw [coefficient,dif_pos (NeZero.pos t.1)]

def amp (Q : ℕ) (D E : Primitive) := (Q:ℝ) / √((D.q:ℝ)*E.q)

theorem amp_nonneg (Q : ℕ) (D E : Primitive) : 0 ≤ amp Q D E := by
  unfold amp
  positivity

theorem amp_self (D : Primitive) : amp D.q D D = 1 := by
  have hp : 0 < (D.q:ℝ) := by exact_mod_cast D.pos
  rw [amp,← sq,Real.sqrt_sq hp.le,div_self hp.ne']

theorem period_pos (i : Period Q D) : 0 < Q :=
  i.exact_period.symm.trans_gt (Nat.mul_pos i.pos D.pos)

theorem factor_pos (ht : Candidate Z t) : 0 < factor Z t := by
  have hx := x_pos ht
  have hy := y_pos ht
  unfold factor
  positivity

/-- A nonzero Poisson coefficient picks out one term of the budget.
Zero coefficients do not require the divisibility hypotheses. -/
theorem charged (i : Period Q D) (j : Period Q E) (ht : Candidate (Q^2*v) t) :
    ‖coefficient i j v t‖ * ((t.1:ℝ)*Q) / factor (Q^2*v) t ≤
      amp Q D E * budget Q (Q^2*v) t := by
  letI : NeZero t.1 := ⟨ht.1.ne'⟩
  rw [coefficient_eq]
  by_cases hp : P t.1 i j v t.2.1 t.2.2 = 0
  · rw [hp,norm_zero,zero_mul,zero_div]
    exact mul_nonneg (amp_nonneg _ _ _) (budget_nonneg _ _ _)
  obtain ⟨_,ha,hb,hc⟩ := five_seven i j v t.2.1 t.2.2 hp
  have hg := Nat.gcd_pos_of_pos_right t.1 (period_pos i)
  have hh := covers ht (period_pos i) hg (Nat.gcd_dvd_right _ _) ha hb
  rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast,mul_comm] at hc
  apply (div_le_div_of_nonneg_right hc (factor_pos ht).le).trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hh (amp_nonneg _ _ _)

theorem weighted (i : Period Q D) (j : Period Q E)
    (hS : ∀ t ∈ S, Candidate (Q^2*v) t) (hv : 0 < v)
    (hb : ∀ m : ℕ, 0 < m → m ≤ Q^2*v → tau m ≤ U) :
    (∑ t ∈ S, ‖coefficient i j v t‖ * ((t.1:ℝ)*Q) / factor (Q^2*v) t) ≤
      amp Q D E * (4*U^3*√((Q^2*v:ℕ):ℝ)) := by
  apply (sum_le_sum fun t ht => charged i j (hS t ht)).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (budget_sum hS (period_pos i) hv hb) (amp_nonneg _ _ _)

theorem divisor_bound (h : Arithmetic.Cost.DivisorBound) {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ (K : ℝ), 0 < K → ∀ (Z : ℕ), (Z:ℝ) ≤ K → ∀ (n : ℕ),
      0 < n → n ≤ Z → tau n ≤ L*K^(ε/3) := by
  have hp : 0 < ε/3 := by positivity
  obtain ⟨L,hL,hb⟩ := h (ε/3) hp
  refine ⟨L,hL,fun K _ Z hZ n hn hzn =>
    (hb n hn).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) ((Nat.cast_le.mpr hzn).trans hZ) hp.le) hL.le)⟩

theorem cube (hK : 0 < K) (L ε : ℝ) : (L*K^(ε/3))^3 = L^3*K^ε := by
  rw [mul_pow,← Real.rpow_mul_natCast hK.le]
  push_cast
  ring_nf


theorem uniform_weighted (h : Arithmetic.Cost.DivisorBound) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ), 0 < K → ∀ (Q v : ℕ), 0 < v → ((Q^2*v:ℕ):ℝ) ≤ K →
      ∀ {D E : Primitive} (i : Period Q D) (j : Period Q E) (S : Finset Triple),
      (∀ t ∈ S, Candidate (Q^2*v) t) →
      (∑ t ∈ S, ‖coefficient i j v t‖ * ((t.1:ℝ)*Q) / factor (Q^2*v) t) ≤
      C * amp Q D E * K^ε * √((Q^2*v:ℕ):ℝ) := by
  obtain ⟨L,hL,hb⟩ := divisor_bound h he
  refine ⟨4*L^3,by positivity,?_⟩
  intro K hK Q v hv hZ D E i j S hS
  exact (weighted i j hS hv (hb K hK _ hZ)).trans_eq (by rw [cube hK]; ring)

/-- Unweighted absolute error allowed on a tuple after summing boxes. -/
def allowance (K B : ℝ) (Q Z : ℕ) (t : Triple) : ℝ :=
  B*((t.1:ℝ)*Q)/(√K*factor Z t) * (√(Z:ℝ)/K)

def sum (i : Period Q D) (j : Period Q E) (v : ℕ) (S : Finset Triple)
    (I : Triple → ℂ) := ∑ t ∈ S, coefficient i j v t * I t

theorem total_difference {B : ℝ} (i : Period Q D) (j : Period Q E)
    (I M : Triple → ℂ)
    (hr : ∀ t ∈ S, coefficient i j v t ≠ 0 →
      ‖I t - M t‖ ≤ allowance K B Q (Q^2*v) t) :
    ‖sum i j v S I - sum i j v S M‖ ≤
      (∑ t ∈ S, ‖coefficient i j v t‖ * ((t.1:ℝ)*Q) / factor (Q^2*v) t) *
        (B * √((Q^2*v:ℕ):ℝ) / (K * √K)) := by
  unfold sum
  rw [← sum_sub_distrib,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro t ht
  rw [← mul_sub,norm_mul]
  by_cases hz : coefficient i j v t = 0
  · simp [hz]
  apply (mul_le_mul_of_nonneg_left (hr t ht hz) (norm_nonneg _)).trans_eq
  unfold allowance
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem scale_error (hK : 0 < K) (Z : ℕ) (C B A ε δ : ℝ) :
    C * A * K^ε * √(Z:ℝ) * (B * K^δ * √(Z:ℝ) / (K * √K)) =
      C * B * A * K^(-(3/2:ℝ)+ε+δ) * Z := by
  have hh : K^(-(3/2:ℝ)+ε+δ) = K^ε*K^δ/(K*√K) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_one K, ← Real.rpow_mul hK.le]
    simp only [one_mul,Real.rpow_one]
    rw [show K*K^(1/2:ℝ) = K^(3/2:ℝ) by
      rw [show (3/2:ℝ) = 1+(1/2:ℝ) by norm_num,Real.rpow_add hK,Real.rpow_one],
      ← Real.rpow_add hK,← Real.rpow_sub hK]
    ring_nf
  rw [hh]
  ring_nf
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  ring


/-- Final error summation for the individual or common period, allowing
a loss of K^(ε/2) on the summands. The other half of ε pays for all
three divisor factors. -/
theorem uniform_difference (h : Arithmetic.Cost.DivisorBound) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ), 0 < K → ∀ (Q v : ℕ), 0 < v → ((Q^2*v:ℕ):ℝ) ≤ K →
      ∀ {D E : Primitive} (i : Period Q D) (j : Period Q E) (S : Finset Triple),
      (∀ t ∈ S, Candidate (Q^2*v) t) →
      ∀ (I M : Triple → ℂ) (B : ℝ), 0 ≤ B →
      (∀ t ∈ S, coefficient i j v t ≠ 0 →
        ‖I t - M t‖ ≤ allowance K (B*K^(ε/2)) Q (Q^2*v) t) →
      ‖sum i j v S I - sum i j v S M‖ ≤
        C * B * amp Q D E * K^(-(3/2:ℝ)+ε) * ((Q^2*v:ℕ):ℝ) := by
  obtain ⟨C,hC,hc⟩ := uniform_weighted h (half_pos he)
  refine ⟨C,hC,?_⟩
  intro K hK Q v hv hz D E i j S hS I M B hB hR
  apply (total_difference i j I M hR).trans
  apply (mul_le_mul_of_nonneg_right (hc K hK Q v hv hz i j S hS)
    (by positivity : 0 ≤ B * K^(ε/2)*√((Q^2*v:ℕ):ℝ)/(K * √K))).trans_eq
  rw [scale_error hK,show -(3/2:ℝ)+ε/2+ε/2 = -(3/2:ℝ)+ε by ring]

/-- Recover the factor √v/u in the remainder of the dual sum (§8).
The unit bound is the only property of the complex phase needed. -/
theorem exterior {u : ℕ} (hu : 0 < u) (hv : 0 < v) {M : ℝ}
    (z χ phase : ℂ) (hc : ‖χ‖ ≤ 1) (hp : ‖phase‖ = 1)
    (hz : ‖z‖ ≤ M * ((Q^2*v:ℕ):ℝ)) :
    |((4 * χ / (√(u:ℝ):ℂ) * (2*π*phase) * z).re : ℝ) / √((u*v:ℕ):ℝ)| ≤
      (8*π * M) * (Q:ℝ)^2 * (√(v:ℝ) / u) := by
  have h₁ : 0 < (u:ℝ) := by exact_mod_cast hu
  have h₂ : 0 < (v:ℝ) := by exact_mod_cast hv
  rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ √((u*v:ℕ):ℝ))]
  apply (div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (by positivity)).trans
  simp only [norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,hp,abs_of_pos pi_pos,
    abs_of_pos (Real.sqrt_pos_of_pos h₁)]
  apply le_trans _ (le_of_eq (show 4 * 1 / √(u:ℝ) * (2*π*1) *
      (M*((Q^2*v:ℕ):ℝ)) / √((u*v:ℕ):ℝ) = 8*π * M * (Q:ℝ)^2 * (√(v:ℝ) / u) by
      push_cast
      rw [Real.sqrt_mul h₁.le]
      field_simp
      ring_nf
      rw [Real.sq_sqrt h₂.le,Real.sq_sqrt h₁.le]))
  gcongr


open MeasureTheory Saddle Projection

variable {B C d L σ ν X Y M N c q : ℝ}

def price (B : ℝ) := 12*B^2 + 6*B^3

theorem angular_cost (hk : 0 < K) (hc : 0 < C) (hd : 0 < d) (hn : 0 < ν)
    (hb : 0 < B) (lo : K ≤ B*d) (lo' : K ≤ 2*ν) (up : ν ≤ K) :
    cost C d ν B ≤ price B * (C / (d*K^2)) := by
  have h₁ : 6*C/d^3 ≤ 6*B^2 * (C/(d*K^2)) := by
    rw [show 6*B^2 * (C/(d*K^2)) = (6*C/d^3) * ((B*d)^2/K^2) by field_simp;ring]
    exact le_mul_of_one_le_right (by positivity)
      ((one_le_div (by positivity)).mpr (pow_le_pow_left₀ hk.le lo _))
  have h₂ : 3*B*C/(d^2*ν) ≤ 6*B^2 * (C/(d*K^2)) := by
    rw [show 6*B^2 * (C/(d*K^2)) = (3*B*C/(d^2*ν)) * ((B*d)*(2*ν)/K^2) by field_simp;ring]
    exact le_mul_of_one_le_right (by positivity)
      ((one_le_div (by positivity)).mpr (by rw [sq];gcongr))
  have h₃ : 6*ν*C/d^4 ≤ 6*B^3 * (C/(d*K^2)) := by
    rw [show 6*B^3 * (C/(d*K^2)) = 6*K*C/d^4 * ((B*d)^3/K^3) by field_simp;ring]
    exact (show 6*ν*C/d^4 ≤ 6*K*C/d^4 by gcongr).trans
      (le_mul_of_one_le_right (by positivity)
        ((one_le_div (by positivity)).mpr (pow_le_pow_left₀ hk.le lo _)))
  unfold price cost
  linarith only [h₁,h₂,h₃]

def radial (d U ν : ℝ) := √(π*d/(U*ν))

def shortAngle (κ : ℝ → ℝ) (ν C σ U R : ℝ) (W : ℝ → ℂ) :=
  ∫ s in Set.Icc (-R) R, integrand κ ν C (2*σ*U) s * W s

/-- The data on a retained box after the angular and radial substitutions.
The F-transform and its integral concern only w = ν/d. The angular
Fourier moment and each tail are scaled to their natural units. -/
structure FourierData (B K ν C U d σ : ℝ) (I W₀ : ℂ) where
  κ : ℝ → ℝ
  W : ℝ → ℂ
  W₁ : ℝ → ℂ
  F : ℝ → ℂ
  R : ℝ
  short : 6*C*R ≤ d^2
  inv : InversePair W W₁
  support : W₁ (ν/d) = 0 ∨ κ (d/ν) = 1
  bounded : ∀ z, |κ z| ≤ 1
  lip : ∀ z w, |κ z - κ w| ≤ B*|z-w|
  int : IntegrableOn (fun s : ℝ => (|s| + s^2)*‖W s‖) (Set.Icc (-R) R)
  moment : (∫ s in Set.Icc (-R) R, (|s| + s^2)*‖W s‖) ≤ B*radial d U ν
  int₁ : IntegrableOn (fun s => integrand κ ν C (2*σ*U) s * W s) (Set.Icc (-R) R)
  int₂ : IntegrableOn (fun s => linearized κ ν C (2*σ*U) d s * W s) (Set.Icc (-R) R)
  tail : ‖(∫ s in Set.Icc (-R) R, linearized κ ν C (2*σ*U) d s * W s) -
      ∫ s : ℝ, linearized κ ν C (2*σ*U) d s * W s‖ ≤ B * C/(d*K^2)*radial d U ν
  omitted : ‖I - shortAngle κ ν C σ U R W‖ ≤ B * C/(d*K^2)*radial d U ν
  gaussian : W₁ (ν/d) = wave (-σ*π/4) * ((radial d U ν:ℝ):ℂ) *
    (∫ s : ℝ, F s * wave (σ*s^2/(4*U*(ν/d))))
  inversion : (∫ s : ℝ, F s) = W₀
  fourier : Integrable F
  second : Integrable (fun s : ℝ => ‖F s‖*s^2)
  fourier_moment : (∫ s : ℝ, ‖F s‖*s^2) ≤ 4*(ν/d)*B

theorem radial_error {I W₀ : ℂ} (h : FourierData B K ν C U d σ I W₀)
    (pu : 0 < U) (pd : 0 < d) (pn : 0 < ν) (sg : σ = 1 ∨ σ = -1) :
    ‖h.W₁ (ν/d) - wave (-σ*π/4) * ((radial d U ν:ℝ):ℂ)*W₀‖ ≤ radial d U ν*(B/U) := by
  have he := gaussian_error pu (show 0 < ν/d by positivity) sg h.F h.fourier h.second
  rw [h.inversion] at he
  rw [h.gaussian,← mul_sub,norm_mul,norm_mul,wave_norm,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ radial d U ν by unfold radial; positivity)]
  apply mul_le_mul_of_nonneg_left _ (by unfold radial; positivity)
  exact he.trans ((mul_le_mul_of_nonneg_left h.fourier_moment
    (by positivity : 0 ≤ 1/(4*U*(ν/d)))).trans_eq (by field_simp; ring))


def boxConst (B : ℝ) := (price B + 2)*B

theorem boxConst_pos (hb : 0 < B) : 0 < boxConst B := by unfold boxConst price; positivity

theorem internal {I W₀ : ℂ} (h : FourierData B K ν C U d σ I W₀)
    (geometry : Geometry C U d L X Y) (sg : σ = 1 ∨ σ = -1)
    (hk : 0 < K) (hn : 0 < ν) (hb : 0 < B) (lo : K ≤ B*d) (lo' : K ≤ 2*ν) (up : ν ≤ K) :
    ‖I - (2*π/d:ℝ) * wave (-σ*ν*phase X Y) * (wave (-σ*π/4) *
      ((radial d U ν:ℝ):ℂ)*W₀)‖ ≤
      (2*π/d) * radial d U ν * (boxConst B * (1/U + C/K^2)) := by
  have pd := (arcData geometry sg).pd
  have pc := (arcData geometry sg).pc
  have pu : 0 < U := by
    have pl := geometry.pL
    have px := geometry.px
    linarith [geometry.radial,show 0 < L*√X by positivity]
  have hr : 0 < radial d U ν := by unfold radial; positivity
  have he := angular_error geometry sg h.short hn hb.le h.inv h.κ h.support h.bounded h.lip
    _ h.int h.moment h.int₁ h.int₂ h.tail
  have hc := angular_cost hk pc pd hn hb lo lo' up
  have hg := radial_error h pu pd hn sg
  let T := ((2*π/d:ℝ):ℂ)*wave (-σ*ν*phase X Y)
  apply (norm_sub_le_norm_sub_add_norm_sub I (T * h.W₁ (ν/d)) _).trans
  have hI := (norm_sub_le_norm_sub_add_norm_sub I (shortAngle h.κ ν C σ U h.R h.W)
    (T * h.W₁ (ν/d))).trans (add_le_add h.omitted he)
  have ht : ‖T‖ = 2*π/d := by
    rw [show T = ((2*π/d:ℝ):ℂ)*wave (-σ*ν*phase X Y) by rfl,norm_mul,wave_norm,
      mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  change _ + ‖T * _ - T * _‖ ≤ _
  rw [← mul_sub,norm_mul,ht]
  apply (add_le_add hI (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2*π/d))).trans
  have hm := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ B*radial d U ν)
  have hb' : B ≤ boxConst B := by
    unfold boxConst price
    nlinarith [show 0 ≤ B^4 by positivity, show 0 ≤ B^3 by positivity]
  have hp : 1 ≤ 2*π := by linarith [Real.two_le_pi]
  have h₂ := mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ 2*π/d*radial d U ν/U)
  have h₃ := mul_le_mul_of_nonneg_left hp
    (by have := boxConst_pos hb; positivity : 0 ≤ boxConst B * (C/(d*K^2))*radial d U ν)
  simp only [boxConst,div_eq_mul_inv,mul_inv] at hm h₂ h₃ ⊢
  linarith only [hm,h₂,h₃]

def leading (ν σ c q X Y : ℝ) (W₀ : ℂ) : ℂ :=
  ((c*q/(√(2*π*ν)*(X*Y)^(1/4:ℝ)):ℝ):ℂ) *
    wave (-σ*(ν*phase X Y + π/4)) * W₀

theorem principal_error {I W₀ : ℂ} (h : FourierData B K ν C U d σ I W₀)
    (geometry : Geometry C U d L X Y) (sg : σ = 1 ∨ σ = -1)
    (hk : 0 < K) (hn : 0 < ν) (hb : 0 < B) (lo : K ≤ B*d) (lo' : K ≤ 2*ν) (up : ν ≤ K)
    (pc : 0 < c) (pq : 0 < q) (hp : 0 < M*N) (hL : L = 4*π*√(M*N)/(c*q))
    (hx : 1 ≤ X) (hy : 1 ≤ Y) (top : d ≤ B*K) :
    ‖((√(M*N)/π:ℝ):ℂ) * I - leading ν σ c q X Y W₀‖ ≤
      (boxConst B*(3*B))*(c*q)/(√K*(X*Y)^(1/4:ℝ)) * (√(X+Y)/K) := by
  have H := internal h geometry sg hk hn hb lo lo' up
  rw [leading,← principal geometry hn hp pc pq hL W₀,← mul_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < √(M*N)/π)]
  apply (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ √(M*N)/π)).trans
  rw [← mul_assoc,← mul_assoc (√(M*N)/π) (2*π/d),radial,prefactor geometry hn hp pc pq hL]
  have hxy := geometry.px
  have hyy := geometry.py
  have pb := boxConst_pos hb
  have hl : K ≤ 2*π*ν := by nlinarith [Real.two_le_pi]
  apply le_trans (b := c*q/(√K*(X*Y)^(1/4:ℝ)) *
    (boxConst B*(3*B*√(X+Y)/K)))
  · exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hl) (by positivity)))
      (mul_le_mul_of_nonneg_left (relative_cost geometry hk hx hy hb lo top) pb.le)
      (by
        have hc := (arcData geometry sg).pc
        have pu : 0 < U := by
          have pl := geometry.pL
          linarith [geometry.radial,show 0 < L*√X by positivity]
        positivity) (by positivity)
  · exact le_of_eq (by ring)


def signOf (t : Triple) : ℝ := if 0 < t.2.1 then 1 else -1

theorem sign_choice (t : Triple) : signOf t = 1 ∨ signOf t = -1 := by
  unfold signOf
  split <;> simp

def principalTerm (ν : ℝ) (Q Z : ℕ) (t : Triple) (w : ℂ) :=
  leading ν (signOf t) t.1 Q (x t) (y Z t) w

/-- One retained dyadic piece after transformation to the angular and
radial variables. The analytic data expose the remaining uniform Fourier
estimates. -/
structure Piece (B K ν : ℝ) (Q Z : ℕ) (t : Triple) where
  M : ℝ
  N : ℝ
  C : ℝ
  U : ℝ
  d : ℝ
  L : ℝ
  I : ℂ
  w : ℂ
  pM : 0 < M
  pN : 0 < N
  scale : L = 4*π*√(M*N)/((t.1:ℝ)*Q)
  geometry : Geometry C U d L (x t) (y Z t)
  lo : K ≤ B*d
  up : d ≤ B*K
  data : FourierData B K ν C U d (signOf t) I w

def Piece.value (b : Piece B K ν Q Z t) := ((√(b.M*b.N)/π:ℝ):ℂ) * b.I

theorem piece_bound (hk : 0 < K) (hn : 0 < ν) (hb : 0 < B) (lo' : K ≤ 2*ν)
    (up : ν ≤ K) (hq : 0 < Q) (ht : Candidate Z t) (b : Piece B K ν Q Z t) :
    ‖b.value - principalTerm ν Q Z t b.w‖ ≤ allowance K (boxConst B * (3*B)) Q Z t := by
  have e := principal_error b.data b.geometry (sign_choice t) hk hn hb b.lo lo' up
    (show (0:ℝ) < t.1 by exact_mod_cast ht.1) (show (0:ℝ) < Q by exact_mod_cast hq)
    (mul_pos b.pM b.pN) b.scale (by exact_mod_cast x_pos ht) (by exact_mod_cast y_pos ht) b.up
  have eq : (x t:ℝ) + y Z t = Z := by
    exact_mod_cast Nat.add_sub_of_le ht.2.2.1.le
  rw [eq] at e
  exact e


def unitCost (B : ℝ) := boxConst B * (3*B)

/-- Discarded boxes can be estimated on each side separately. The
number of retained pairs of scales has the logarithmic bound of §5. -/
structure Boxes (B H K ν : ℝ) (Q Z : ℕ) (t : Triple) (I W₀ : ℂ) where
  n : ℕ
  b : Fin n → Piece B K ν Q Z t
  count : (n:ℝ) ≤ H * (1+log K)^2
  outside : ‖I - ∑ l, (b l).value‖ ≤ allowance K (unitCost B) Q Z t
  partition : ‖principalTerm ν Q Z t (W₀ - ∑ l, (b l).w)‖ ≤ allowance K (unitCost B) Q Z t

variable {H ε : ℝ}

def absorb (H ε : ℝ) := H * (1+4/ε)^2 + 2

theorem count_bound (hK : 1 ≤ K) (hH : 0 ≤ H) (he : 0 < ε)
    (hc : (n:ℝ) ≤ H * (1+log K)^2) : (n:ℝ) + 2 ≤ absorb H ε * K^(ε/2) := by
  have pk := zero_lt_one.trans_le hK
  have ha : 1 ≤ K^(ε/4) := Real.one_le_rpow hK (by positivity)
  have hu := Real.log_le_sub_one_of_pos (show 0 < K^(ε/4) by positivity)
  rw [Real.log_rpow pk] at hu
  have h₁ : 1+log K ≤ (1+4/ε)*K^(ε/4) := by
    rw [add_mul,one_mul]
    refine add_le_add ha ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ he]
    linarith
  have h₂ := pow_le_pow_left₀ (by linarith [Real.log_nonneg hK]) h₁ 2
  rw [mul_pow,← Real.rpow_mul_natCast pk.le,show ε/4*((2:ℕ):ℝ) = ε/2 by push_cast;ring] at h₂
  rw [absorb,add_mul,mul_assoc]
  exact add_le_add (hc.trans (mul_le_mul_of_nonneg_left h₂ hH))
    (le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow hK (by positivity)))

theorem assembled {I W₀ : ℂ} (b : Boxes B H K ν Q Z t I W₀)
    (hk : 1 ≤ K) (hn : 0 < ν) (hb : 0 < B) (hH : 0 ≤ H) (he : 0 < ε)
    (lo' : K ≤ 2*ν) (up : ν ≤ K) (hq : 0 < Q) (ht : Candidate Z t) :
    ‖I - principalTerm ν Q Z t W₀‖ ≤
      allowance K ((absorb H ε*unitCost B)*K^(ε/2)) Q Z t := by
  have pk := zero_lt_one.trans_le hk
  let V := fun l => (b.b l).value
  let M := fun l => principalTerm ν Q Z t (b.b l).w
  let F := allowance K (unitCost B) Q Z t
  have hs : ‖(∑ l, V l) - ∑ l, M l‖ ≤ (b.n:ℝ)*F := by
    rw [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply le_trans (b := ∑ _l : Fin b.n, F)
    · exact sum_le_sum fun l _ => piece_bound pk hn hb lo' up hq ht (b.b l)
    · simp
  have hm : ‖(∑ l, M l) - principalTerm ν Q Z t W₀‖ ≤ F := by
    rw [norm_sub_rev]
    dsimp only [M,principalTerm,leading]
    rw [← Finset.mul_sum,← mul_sub]
    exact b.partition
  apply (norm_sub_le_norm_sub_add_norm_sub I (∑ l, V l) _).trans
  apply (add_le_add b.outside ((norm_sub_le_norm_sub_add_norm_sub _ (∑ l, M l) _).trans
    (add_le_add hs hm))).trans
  have hu := boxConst_pos hb
  have hf : 0 ≤ F := by unfold F allowance unitCost factor; positivity
  calc
    _ = ((b.n:ℝ)+2)*F := by change F + (_*F + F) = _; ring
    _ ≤ absorb H ε * K^(ε/2) * F := mul_le_mul_of_nonneg_right (count_bound hk hH he b.count) hf
    _ = _ := by unfold F allowance; ring


def mStar (ν : ℝ) (Q Z : ℕ) (t : Triple) :=
  ν * t.1 * Q / (4 * π * √(y Z t:ℝ)) * √((t.2.2:ℝ)/t.2.1)

def nStar (ν : ℝ) (Q Z : ℕ) (t : Triple) :=
  ν * t.1 * Q / (4 * π * √(y Z t:ℝ)) * √((t.2.1:ℝ)/t.2.2)

def weights (J J' : Instance) (ν : ℝ) (u Q Z : ℕ) (t : Triple) : ℂ :=
  ((SmoothMellin.weight J (u * mStar ν Q Z t) *
    SmoothMellin.weight J' (nStar ν Q Z t) : ℝ) : ℂ)

/-- The displayed finite main term of Lemma 6.1, with the leading
constant distributed across the sum. -/
def main (J J' : Instance) (K : ℝ) (i : Period Q D) (j : Period Q E) (u v : ℕ) :=
  let Z := Q^2*v
  sum i j v (candidates Z)
    (fun t => principalTerm (K-1) Q Z t (weights J J' (K-1) u Q Z t))

theorem conductor_le (i : Period Q D) : D.q ≤ Q :=
  i.exact_period.symm ▸ (Nat.le_mul_of_pos_left _ i.pos)

theorem amp_one (i : Period Q D) (j : Period Q E) : 1 ≤ amp Q D E := by
  have h : 0 < (D.q:ℝ) := by exact_mod_cast D.pos
  have h' : 0 < (E.q:ℝ) := by exact_mod_cast E.pos
  have hq : 0 ≤ (Q:ℝ) := by positivity
  rw [amp,one_le_div (by positivity)]
  apply le_trans _ (le_of_eq (Real.sqrt_sq hq))
  rw [sq]
  exact Real.sqrt_le_sqrt (by gcongr; exact conductor_le i; exact conductor_le j)

theorem absorbs (i : Period Q D) (j : Period Q E)
    (hk : 1 ≤ K) (he : 0 < ε) (hv : 0 < v) :
    K^(-(2:ℝ)) ≤ amp Q D E * K^(-(3/2:ℝ)+ε) * ((Q^2*v:ℕ):ℝ) := by
  have hq := period_pos i
  have hZ : 1 ≤ ((Q^2*v:ℕ):ℝ) := by exact_mod_cast (show 0 < Q^2*v by positivity)
  have pk := zero_lt_one.trans_le hk
  apply (Real.rpow_le_rpow_of_exponent_le hk (by linarith : -(2:ℝ) ≤ -(3/2:ℝ)+ε)).trans
  apply (le_mul_of_one_le_left (by positivity) (amp_one i j)).trans
  exact le_mul_of_one_le_right (mul_nonneg (amp_nonneg _ _ _) (by positivity)) hZ

/-- Remaining analytic obligations. The exterior includes noncandidate
frequencies and the errors of the initial truncation. No arithmetic
separation or estimate summed over candidate tuples is required here. -/
structure Expansion (J J' : Instance) (B H K : ℝ) (i : Period Q D) (j : Period Q E)
    (u v : ℕ) (integral : Triple → ℂ) (value : ℂ) : Prop where
  omitted : ‖value - sum i j v (candidates (Q^2*v)) integral‖ ≤ H*K^(-(2:ℝ))
  retained : ∀ t, Candidate (Q^2*v) t → coefficient i j v t ≠ 0 →
    Nonempty (Boxes B H K (K-1) Q (Q^2*v) t (integral t) (weights J J' (K-1) u Q (Q^2*v) t))

/-- The arithmetic and Fourier deductions of Lemma 6.1, conditional on
the specific dyadic substitutions, moment and tail estimates in
Expansion. The constant is chosen before all arithmetic data. -/
theorem summed_remainder (h : Arithmetic.Cost.DivisorBound) (he : 0 < ε)
    (hb : 0 < B) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ), 2 ≤ K → ∀ (Q u v : ℕ), 0 < v → ((Q^2*v:ℕ):ℝ) ≤ K →
      ∀ {D E : Primitive} (i : Period Q D) (j : Period Q E) (J J' : Instance)
        (I : Triple → ℂ) (V : ℂ), Expansion J J' B H K i j u v I V →
      ‖V - main J J' K i j u v‖ ≤
        C * amp Q D E * K^(-(3/2:ℝ)+ε) * ((Q^2*v:ℕ):ℝ) := by
  obtain ⟨C,hC,hc⟩ := uniform_difference h he
  let R := absorb H ε * unitCost B
  have hR : 0 < R := by
    have hu := boxConst_pos hb
    unfold R absorb unitCost
    positivity
  refine ⟨H + C*R,by positivity,?_⟩
  intro K hK Q u v hv hZ D E i j J J' I V X
  let S := candidates (Q^2*v)
  let W := fun t => principalTerm (K-1) Q (Q^2*v) t (weights J J' (K-1) u Q (Q^2*v) t)
  have hS : ∀ t ∈ S, Candidate (Q^2*v) t := fun _ ht => mem_candidates.mp ht
  have hr : ∀ t ∈ S, coefficient i j v t ≠ 0 →
      ‖I t - W t‖ ≤ allowance K (R*K^(ε/2)) Q (Q^2*v) t := by
    intro t ht hp
    exact assembled (X.retained t (hS _ ht) hp).some (by linarith) (by linarith)
      hb hH he (by linarith) (by linarith) (period_pos i) (hS _ ht)
  have hmain := hc K (by linarith) Q v hv hZ i j S hS I W R hR.le hr
  have hother := X.omitted.trans (mul_le_mul_of_nonneg_left (absorbs i j (by linarith) he hv) hH)
  apply (norm_sub_le_norm_sub_add_norm_sub V (sum i j v S I) _).trans
  exact (add_le_add hother hmain).trans_eq (by ring)


theorem forced_candidate (i : Period Q D) (j : Period Q E) (hc : 0 < t.1)
    (hp : coefficient i j v t ≠ 0)
    (hab : 0 < t.2.1*t.2.2) (hZ : t.2.1*t.2.2 < ((Q^2*v:ℕ):ℤ)) :
    t ∈ candidates (Q^2*v) := by
  letI : NeZero t.1 := ⟨hc.ne'⟩
  rw [coefficient_eq] at hp
  have hx : (x t:ℤ) = t.2.1*t.2.2 := by
    rw [x,← Int.natAbs_mul,Int.natAbs_of_nonneg hab.le]
  have hlt : x t < Q^2*v := by exact_mod_cast (hx.trans_lt hZ)
  refine mem_candidates.mpr ⟨hc,hab,hlt,Int.natCast_dvd_natCast.mp ?_⟩
  rw [y,Nat.cast_sub hlt.le,hx,Nat.cast_mul,Nat.cast_pow]
  exact (five_seven i j _ _ _ hp).1

/-- The normalized error of an entry indexed by uv after inserting
the exterior factor of the trace expansion. -/
def entry (u v : ℕ) (χ phase z : ℂ) :=
  ((4 * χ / (√(u:ℝ):ℂ) * (2*π*phase) * z).re : ℝ) / √((u*v:ℕ):ℝ)

theorem entry_bound (h : Arithmetic.Cost.DivisorBound) (he : 0 < ε)
    (hb : 0 < B) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ), 2 ≤ K → ∀ (Q u v : ℕ), 0 < u → 0 < v →
      ((Q^2*v:ℕ):ℝ) ≤ K → ∀ {D E : Primitive} (i : Period Q D) (j : Period Q E)
      (J J' : Instance) (I : Triple → ℂ) (V χ phase : ℂ), ‖χ‖ ≤ 1 → ‖phase‖ = 1 →
      Expansion J J' B H K i j u v I V →
      |entry u v χ phase (V - main J J' K i j u v)| ≤
        (C * amp Q D E * K^ε) * K^(-(3/2:ℝ)) * (Q:ℝ)^2 * (√(v:ℝ)/u) := by
  obtain ⟨C,hC,hc⟩ := summed_remainder h he hb hH
  refine ⟨8*π*C,by positivity,?_⟩
  intro K hK Q u v hu hv hz D E i j J J' I V χ phase ha hP X
  have hM := hc K hK Q u v hv hz i j J J' I V X
  exact (exterior hu hv _ χ phase ha hP hM).trans_eq
    (by rw [Real.rpow_add (by linarith : 0 < K) (-(3/2:ℝ)) ε];ring)




theorem weight_all (H : MellinBounds.Inputs) :
    ∃ C K₀ : ℝ, 1 ≤ C ∧ ∀ J : Instance, K₀ ≤ Sieve.K J →
      ∀ z : ℝ, |SmoothMellin.weight J z| ≤ C := by
  obtain ⟨C,K₀,hC,h⟩ := SmoothMellin.exp_bound 0 1 one_pos H
  refine ⟨C,K₀,hC,?_⟩
  intro J hJ z
  simpa [SmoothMellin.weight,SmoothMellin.profile] using
    h J hJ 1 one_pos 1 (by norm_num) (Real.log z)

theorem weighted_main (i : Period Q D) (j : Period Q E) (J J' : Instance)
    (u v : ℕ) (hk : 2 ≤ K)
    (hb : ∀ t, ‖weights J J' (K-1) u Q (Q^2*v) t‖ ≤ B) :
    ‖main J J' K i j u v‖ ≤ B / √K *
      (∑ t ∈ candidates (Q^2*v), ‖coefficient i j v t‖ * ((t.1:ℝ)*Q) / factor (Q^2*v) t) := by
  unfold main sum
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro t ht
  have hx := factor_pos (mem_candidates.mp ht)
  have pk : 0 < K := by linarith
  have hn : 0 < K-1 := by linarith
  have hd : K ≤ 2*π*(K-1) := by nlinarith [Real.two_le_pi]
  have hu : 0 ≤ (t.1:ℝ)*Q / (√(2*π*(K-1))*factor (Q^2*v) t) := by positivity
  simp only [principalTerm,leading,norm_mul,Complex.norm_real,Real.norm_eq_abs,wave_norm,mul_one]
  rw [← factor,abs_of_nonneg hu]
  have hl := div_le_div_of_nonneg_left (show 0 ≤ (t.1:ℝ)*Q by positivity)
    (show 0 < √K * factor (Q^2*v) t by positivity)
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hd) hx.le)
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hl (hb t) (norm_nonneg _) (by positivity)) (norm_nonneg _))
  exact le_of_eq (by ring)

/-- The pointwise size of the concrete main term of Lemma 6.1. -/
theorem main_bound (h : Arithmetic.Cost.DivisorBound) (H : MellinBounds.Inputs) (he : 0 < ε) :
    ∃ C K₀ : ℝ, 0 < C ∧ 2 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∀ Q u v : ℕ,
      0 < v → ((Q^2*v:ℕ):ℝ) ≤ K → ∀ {D E : Primitive} (i : Period Q D) (j : Period Q E)
      (J J' : Instance), K ≤ Sieve.K J → K ≤ Sieve.K J' →
      ‖main J J' K i j u v‖ ≤ C * amp Q D E * K^(-(1/2:ℝ)+ε) * √((Q:ℝ)^2*v) := by
  obtain ⟨C,hC,hc⟩ := uniform_weighted h he
  obtain ⟨L,K₀,hL,hl⟩ := weight_all H
  have hL' : 0 < L := zero_lt_one.trans_le hL
  refine ⟨L^2*C,max 2 K₀,by positivity,le_max_left _ _,?_⟩
  intro K hk Q u v hv hz D E i j J J' h₁ h₂
  obtain ⟨hk,hK⟩ := max_le_iff.mp hk
  have pk : 0 < K := by linarith
  have hb (t : Triple) : ‖weights J J' (K-1) u Q (Q^2*v) t‖ ≤ L^2 := by
    rw [weights,Complex.norm_real,Real.norm_eq_abs,abs_mul,sq L]
    exact mul_le_mul (hl J (hK.trans h₁) _) (hl J' (hK.trans h₂) _) (abs_nonneg _) hL'.le
  apply (weighted_main i j J J' u v hk hb).trans
  apply (mul_le_mul_of_nonneg_left
    (hc K pk Q v hv hz i j _ (fun t ht => mem_candidates.mp ht))
    (by positivity : 0 ≤ L^2/√K)).trans_eq
  rw [Real.rpow_add pk,Real.rpow_neg pk.le,← Real.sqrt_eq_rpow,Nat.cast_mul,Nat.cast_pow]
  ring

end QuadraticTwists.SaddleSum
