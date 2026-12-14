import QuadraticTwists.Reduction
import QuadraticTwists.MixedCharacter

/-! # Reducing the mixed insertion bound to §§6 and 9 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.MixedReduction
open Filter Topology Real Finset Sieve TraceError MixedTrace DoublePoisson
variable (P : Pair)


def raw := waves P Dyadic.partition
def model := SaddleSum.main (left P) (Joint.second P) (K (left P)) (firstPeriod P) (secondPeriod P)
def entry (f : ℕ → ℕ → ℂ) (u v : ℕ) :=
  SaddleSum.entry u v (P.D₁.value u) (Hyperbola.phase (left P)) (f u v)
def residual (u v : ℕ) := entry P (fun a b => raw P a b - model P a b) u v
def diagonal (r : ℕ) := MixedTrace.error P r / √(r:ℝ)

theorem as_entry (u v : ℕ) :
    (part P Dyadic.partition u v).re / √((u*v:ℕ):ℝ) = entry P (raw P) u v := by
  unfold part entry SaddleSum.entry Hyperbola.phase raw
  rw [show (alpha P.D₁ u : ℂ) = (Gauss.data P.D₁).χ u / (√(u:ℝ):ℂ) from
    OffSeries.char_eq (left P) (Gauss.data P.D₁) (Gauss.nat_value P.D₁) u,Gauss.nat_value]
  rw [← mul_div_assoc]
  rfl

structure External : Prop where
  first : FirstMoment.External
  hecke : SecondStart.Hecke
  poisson : Formula

open Aggregate
theorem entry_split (u v : ℕ) :
    entry P (raw P) u v = residual P u v + entry P (model P) u v := by
  unfold residual entry SaddleSum.entry
  simp only [mul_sub,Complex.sub_re,sub_div,sub_add_cancel]


theorem split_index (H : External) (hk : 6 ≤ K (left P))
    (hs : P.D₂.q < P.D₁.q) {r : ℕ} (hr : 0 < r) :
    mixedError P r / √(r:ℝ) =
      diagonal P r + ∑ u ∈ r.divisors, entry P (raw P) u (r/u) := by
  have ht := congrArg Complex.re (exact_split P Dyadic.partition H.poisson H.first H.hecke
    hk hs r hr)
  simp only [MixedTrace.oscillation,Complex.add_re,Complex.ofReal_re,Complex.re_sum] at ht
  rw [ht,add_div,Finset.sum_div,add_comm,diagonal]
  refine congrArg (_ + ·) (sum_congr rfl ?_)
  intro u hu
  simpa only [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu)] using as_entry P u (r/u)

theorem split_dual (H : External) (hk : 6 ≤ K (left P)) (hs : P.D₂.q < P.D₁.q)
    {R : ℝ} (hR : 0 ≤ R) (β : ℕ → ℝ) :
    dual R β (mixedError P) =
      Aggregate.test R β (diagonal P) + Hyperbola.pairSum R β (residual P) + Hyperbola.pairSum R β (entry P (model P)) := by
  have he (r : ℕ) (hr : r ∈ Aggregate.indices R) :
      β r * mixedError P r / √(r:ℝ) = β r * diagonal P r +
      ∑ u ∈ r.divisors, β (u*(r/u)) * entry P (raw P) u (r/u) := by
    rw [mul_div_assoc,split_index P H hk hs (mem_Icc.mp hr).1,mul_add,Finset.mul_sum]
    refine congrArg (_ + ·) (sum_congr rfl ?_)
    intro u hu
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu)]
  rw [dual,sum_congr rfl he,sum_add_distrib,
    Hyperbola.reindex hR (fun u v => β (u*v) * entry P (raw P) u v),add_assoc]
  unfold Aggregate.test Hyperbola.pairSum
  simp_rw [entry_split,mul_add,Finset.sum_add_distrib]


def integral (u v : ℕ) (t : SaddleSum.Triple) : ℂ :=
  transform (t.1 * Q P) (Kernel.F (left P) (Joint.second P) u v t.1) t.2

/-- The analytic input still needed from §6 for the mixed case. -/
def Stationary (X Y : Twist) : Prop :=
  ∃ B H K₀ : ℝ, 0 < B ∧ 0 ≤ H ∧ ∀ P : Pair, P.D₁ = X → P.D₂ = Y →
    K₀ ≤ K (left P) → ∀ u v : ℕ, 0 < u → 0 < v →
    (TraceError.period P)^2*((u:ℝ)*v) ≤ K (left P) ^ (3/4:ℝ) →
    SaddleSum.Expansion (left P) (Joint.second P) B H (K (left P)) (firstPeriod P)
      (secondPeriod P) u v (integral P u v) (raw P u v)

/-- Variant allowing the sum of retained integrals for each candidate
while controlling the error against the full mixed expression. -/
def ExpansionAt (X Y : Twist) : Prop :=
  ∃ B H K₀ : ℝ, 0 < B ∧ 0 ≤ H ∧ ∀ P : Pair, P.D₁ = X → P.D₂ = Y →
    K₀ ≤ K (left P) → ∀ u v : ℕ, 0 < u → 0 < v →
    (TraceError.period P)^2*((u:ℝ)*v) ≤ K (left P) ^ (3/4:ℝ) →
    ∃ I : SaddleSum.Triple → ℂ,
      SaddleSum.Expansion (left P) (Joint.second P) B H (K (left P)) (firstPeriod P)
        (secondPeriod P) u v I (raw P u v)

theorem Stationary.toExpansionAt {X Y : Twist} (h : Stationary X Y) : ExpansionAt X Y := by
  obtain ⟨B,H,K₀,hB,hH,hh⟩ := h
  refine ⟨B,H,K₀,hB,hH,?_⟩
  intro R hx hy hk u v hu hv hr
  exact ⟨integral R u v, hh R hx hy hk u v hu hv hr⟩

structure Packets (R B : ℝ) (D : Aggregate.Expansion) : Prop where
  identity : ∀ β : ℕ → ℝ, (∀ r, |β r| ≤ 1) →
    Hyperbola.pairSum R β (entry P (model P)) = leading D (K (left P)) R β
  count : (D.divisors.card:ℝ) ≤ B
  moduli : ∀ g ∈ D.divisors, 0 < D.Q g ∧ D.Q g ≤ (TraceError.period P)^2
  boxes : ∀ g ∈ D.divisors, ∀ u ∈ Aggregate.indices R, ∀ e ∈ Aggregate.indices R,
    BoxEstimates (D.packets g u e) (K (left P)) (D.Q g) R B u e

def Separated (X Y : Twist) (δ : ℝ) : Prop :=
  ∃ C K₀ : ℝ, 1 ≤ C ∧ ∀ P : Pair, P.D₁ = X → P.D₂ = Y → K₀ ≤ K (left P) →
    ∀ R : ℝ, 1 ≤ R → R ≤ TraceError.period P ^ (-(4/3:ℝ)) * K (left P) ^ (2/3:ℝ) →
    ∃ D, Packets P R (C*K (left P)^δ) D

theorem lengths (R : ℝ) (h : R ≤ TraceError.period P ^ (-(4/3:ℝ)) * K (left P) ^ (2/3:ℝ))
    (hs : (TraceError.period P)^2 ≤ K (left P) ^ (1/12:ℝ)) :
    R ≤ K (left P) ∧ (TraceError.period P)^2 * R ≤ K (left P) ^ (3/4:ℝ) := by
  have hk := zero_lt_one.trans (weight_gt (left P))
  have hr : R ≤ K (left P) ^ (2/3:ℝ) :=
    h.trans (mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (period_ge P) (by norm_num)))
  constructor
  · exact hr.trans ((Real.rpow_le_rpow_of_exponent_le (weight_gt (left P)).le
      (by norm_num : (2/3:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  · apply (mul_le_mul_of_nonneg_left hr (sq_nonneg _)).trans
    apply (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ K (left P) ^ (2/3:ℝ))).trans_eq
    rw [← Real.rpow_add hk]
    norm_num

theorem frame {R : ℝ} (hR : 1 ≤ R)
    (hr : TraceError.period P ^ 2 * R ≤ K (left P) ^ (3/4:ℝ))
    {u v : ℕ} (hu : u ∈ Aggregate.indices R) (hv : v ∈ Aggregate.indices (R/u)) :
    ((Q P^2*v:ℕ):ℝ) ≤ K (left P) ∧
    TraceError.period P ^ 2*((u:ℝ)*v) ≤ K (left P) ^ (3/4:ℝ) := by
  have hq := pos_index hu
  have hr' : 0 < R := by linarith
  have he := (le_div_iff₀ hq).mp (le_index hv (by positivity))
  rw [mul_comm] at he
  have hf := (mul_le_mul_of_nonneg_left he (sq_nonneg (TraceError.period P))).trans hr
  refine ⟨?_,hf⟩
  rw [Nat.cast_mul,Nat.cast_pow]
  have hl : (1:ℝ) ≤ u := by exact_mod_cast (mem_Icc.mp hu).1
  apply (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg v) hl)
    (sq_nonneg (Q P:ℝ))).trans
  exact hf.trans ((Real.rpow_le_rpow_of_exponent_le (weight_gt (left P)).le
      (by norm_num : (3/4:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))


theorem amp_le :
    SaddleSum.amp (Q P) (Gauss.data P.D₁) (Gauss.data P.D₂) ≤ TraceError.period P := by
  apply div_le_self (Nat.cast_nonneg _)
  exact Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le (conductor_ge P.D₁)
    (conductor_ge P.D₂))

theorem construct_of_expansion {δ : ℝ} (hd : 0 < δ) (E : External) (h : Cost.DivisorBound)
    {X Y : Twist} (hlt : Y.q < X.q) (hs : ExpansionAt X Y) (hp : Separated X Y δ) :
    MixedConstruction X Y δ := by
  obtain ⟨A,hA,ha⟩ := MixedDiagonal.pointwise E.first.contour
  obtain ⟨D,hD,hdv⟩ := h δ hd
  obtain ⟨F,H,K₁,hF,hH,hf⟩ := hs
  obtain ⟨B,hB,hb⟩ := SaddleSum.entry_bound h hd hF hH
  obtain ⟨C,K₂,hC,hc⟩ := hp
  let q := (Nat.lcm X.q Y.q:ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr (Nat.lcm_pos X.positive Y.positive)
  obtain ⟨K₃,hq'⟩ := eventually_atTop.mp ((tendsto_rpow_atTop
    (by norm_num : (0:ℝ) < 1/12)).eventually (eventually_ge_atTop (q^2)))
  let L := A*q*D+B*q+C
  have hL : 1 ≤ L := by unfold L; linarith [show 0 < A*q*D by positivity,show 0 < B*q by positivity]
  refine ⟨L,max (max 8 K₁) (max K₂ K₃),hL,?_⟩
  intro P hx hy hj R hr ht
  obtain ⟨⟨hk,h₁⟩,h₂,h₃⟩ := (show (8 ≤ K (left P) ∧ K₁ ≤ K (left P)) ∧
    K₂ ≤ K (left P) ∧ K₃ ≤ K (left P) by simpa only [max_le_iff] using hj)
  have hkj : 0 < K (left P) := by linarith
  have he : TraceError.period P = q := by rw [TraceError.period,hx,hy]
  have ho : P.D₂.q < P.D₁.q := by rwa [hx,hy]
  obtain ⟨hl,hs'⟩ := lengths P R ht (by rw [he]; exact hq' _ h₃)
  have hlt' : 0 ≤ K (left P) ^ δ := by positivity
  have hr' : 0 ≤ R := by linarith
  obtain ⟨W,d⟩ := hc P hx hy h₂ R hr ht
  have hc' := mul_le_mul_of_nonneg_right (show C ≤ L by
    unfold L; linarith [show 0 < A*q*D by positivity,show 0 < B*q by positivity]) hlt'
  let U : Aggregate.Expansion := {W with diag := diagonal P, saddle := residual P}
  refine ⟨U,?_,?_,?_,d.count.trans hc',d.moduli,?_⟩
  · intro β hβ
    rw [split_dual P E (by linarith) ho hr' β,d.identity β hβ]
    rfl
  · intro r hri
    have hrp : 0 < r := (mem_Icc.mp hri).1
    have hij := ha P hk _ (zero_le_one.trans (period_ge P)) (MixedCharacter.prefix_bound P) r hrp
    change |MixedTrace.error P r / √(r:ℝ)| ≤ _
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply hij.trans
    apply div_le_div_of_nonneg_right _ hkj.le
    rw [he]
    have hl' := (hdv r hrp).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) ((le_index hri hr').trans hl) hd.le) hD.le)
    have hu : A*q*D ≤ L := by unfold L; linarith [show 0 < B*q by positivity]
    exact (mul_le_mul_of_nonneg_left hl' (by positivity : 0 ≤ A*q)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hu hlt')
  · intro u hu v hv
    have hu' : 0 < u := (mem_Icc.mp hu).1
    have hv' : 0 < v := (mem_Icc.mp hv).1
    obtain ⟨hZ,hZ'⟩ := frame P hr hs' hu hv
    have hphase : ‖Hyperbola.phase (left P)‖ = 1 := by simp [Hyperbola.phase]
    obtain ⟨I,hI⟩ := hf P hx hy h₁ u v hu' hv' hZ'
    have ht' := hb _ (show 2 ≤ K (left P) by linarith) (Q P) u v hu' hv' hZ
      (firstPeriod P) (secondPeriod P) (left P) (Joint.second P) I (raw P u v)
      (P.D₁.value u) (Hyperbola.phase (left P)) (P.D₁.χ.norm_le_one _) hphase hI
    have hval : B * SaddleSum.amp (Q P) (Gauss.data P.D₁) (Gauss.data P.D₂) ≤ L :=
      (mul_le_mul_of_nonneg_left ((amp_le P).trans_eq he) hB.le).trans
        (by unfold L; linarith [show 0 < A*q*D by positivity])
    apply ht'.trans
    change _ ≤ L * K (left P)^δ * K (left P) ^ (-(3/2:ℝ)) * (Q P:ℝ)^2 * (√(v:ℝ)/u)
    gcongr
  · intro g hg u hu e he'
    exact Reduction.enlarge (d.boxes g hg u hu e he') hc'

theorem construct {δ : ℝ} (hd : 0 < δ) (E : External) (h : Cost.DivisorBound)
    {X Y : Twist} (hlt : Y.q < X.q) (hs : Stationary X Y) (hp : Separated X Y δ) :
    MixedConstruction X Y δ :=
  construct_of_expansion hd E h hlt hs.toExpansionAt hp

theorem equation_2_4_of_expansion {ε : ℝ} (he : 0 < ε) (E : External) (h : Cost.DivisorBound)
    {X Y : Twist} (hlt : Y.q < X.q) (hs : ExpansionAt X Y) (hp : Separated X Y (ε/2)) :
    MixedConclusion X Y ε :=
  mixed_deduction he (construct_of_expansion (by positivity) E h hlt hs hp)

theorem equation_2_4 {ε : ℝ} (he : 0 < ε) (E : External) (h : Cost.DivisorBound)
    {X Y : Twist} (hlt : Y.q < X.q) (hs : Stationary X Y) (hp : Separated X Y (ε/2)) :
    MixedConclusion X Y ε :=
  equation_2_4_of_expansion he E h hlt hs.toExpansionAt hp

theorem both_orders_of_expansion {ε : ℝ} (he : 0 < ε) (E : External) (h : Cost.DivisorBound)
    (hclass : Classification) (hs : ∀ X Y : Twist, Y.q < X.q → ExpansionAt X Y)
    (hp : ∀ X Y : Twist, Y.q < X.q → Separated X Y (ε/2)) :
    MixedConclusion P.D₁ P.D₂ ε := by
  rcases lt_or_gt_of_ne (unequal P hclass) with hlt|hlt
  · exact swap_conclusion (equation_2_4_of_expansion he E h hlt (hs _ _ hlt) (hp _ _ hlt))
  exact equation_2_4_of_expansion he E h hlt (hs _ _ hlt) (hp _ _ hlt)

theorem both_orders {ε : ℝ} (he : 0 < ε) (E : External) (h : Cost.DivisorBound)
    (hclass : Classification) (hs : ∀ X Y : Twist, Y.q < X.q → Stationary X Y)
    (hp : ∀ X Y : Twist, Y.q < X.q → Separated X Y (ε/2)) :
    MixedConclusion P.D₁ P.D₂ ε :=
  both_orders_of_expansion P he E h hclass
    (fun X Y hlt => (hs X Y hlt).toExpansionAt) hp

end QuadraticTwists.Arithmetic.MixedReduction

namespace QuadraticTwists.Arithmetic.MixedReduction
open Filter Topology Real Finset Sieve TraceError Aggregate

/-- The square case of (2.4) follows from (2.1) for every common
period at least as large as the fixed conductor. -/
theorem square_fixed {ε : ℝ} (D : Twist) (h : SquareConclusion (1/4) ε) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, J.D = D → K₀ ≤ K J → sign J.F J.D = 1 →
      ∀ Q R : ℝ, (D.q:ℝ) ≤ Q → 1 ≤ R → R ≤ Q ^ (-(4/3:ℝ)) * K J ^ (2/3:ℝ) →
      weighted R (squareError J) ≤ C * K J ^ (-(1/3:ℝ) + ε) * √R := by
  obtain ⟨B,K₁,hB,hc⟩ := h
  have hq := conductor_ge D
  have hq' := zero_lt_one.trans_le hq
  obtain ⟨K₂,h₂⟩ := eventually_atTop.mp ((tendsto_rpow_atTop
    (by norm_num : (0:ℝ) < 1/12)).eventually (eventually_ge_atTop ((D.q:ℝ)^2)))
  refine ⟨B*(D.q:ℝ)^(2/3:ℝ),max K₁ K₂,by positivity,?_⟩
  intro J hd hk hs Q R hl hr hu
  have hk' := zero_lt_one.trans (weight_gt J)
  have hQ := hq'.trans_le hl
  have hx : Q^(4/3:ℝ) * R ≤ K J ^ (2/3:ℝ) := by
    rw [Real.rpow_neg hQ.le,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm] at hu
    exact hu
  have ht : R ≤ K J ^ (2/3:ℝ) := (le_mul_of_one_le_left (zero_le_one.trans hr)
    (Real.one_le_rpow (hq.trans hl) (by norm_num : (0:ℝ) ≤ 4/3))).trans hx
  have hi : InRange J (1/4) R := by
    refine ⟨hs,hr,?_,?_⟩
    · rw [hd]
      have ha := h₂ _ ((le_max_right _ _).trans hk)
      exact (mul_le_mul ha ht (zero_le_one.trans hr) (by positivity)).trans_eq
        (by rw [← Real.rpow_add hk']; norm_num)
    · rw [hd]
      exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hq'.le hl (by norm_num : (0:ℝ) ≤ 4/3))
        (zero_le_one.trans hr)).trans hx
  have hh := hc J ((le_max_left _ _).trans hk) R hi
  rw [hd] at hh
  exact hh.trans_eq (by ring)

end QuadraticTwists.Arithmetic.MixedReduction
