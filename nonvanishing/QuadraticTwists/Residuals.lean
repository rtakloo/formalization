import QuadraticTwists.Conductor
import QuadraticTwists.Growth
import QuadraticTwists.HarmonicBox
import QuadraticTwists.Threshold
import QuadraticTwists.Transfer

/-! # The two trace discrepancies after removing the scalar estimates
The Mertens estimates below range over real cutoffs at least one.
The two fields of Remainder are internal analytic obligations.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Real Finset Filter Topology Instance

def PrimeEstimates : Prop :=
  ∃ M : ℝ, PrimeSum.Mertens M ∧ HarmonicBox.MertensProduct M

variable (J : ℕ → Instance) (μ : Weights J) (P : Finset ℕ)

structure Remainder (a : ℝ) : Prop where
  linear : Tendsto (fun k => (box (J k) P a).errorOne (μ k)) atTop (𝓝 0)
  quadratic : Tendsto (fun k => (box (J k) P a).errorTwo (μ k)) atTop (𝓝 0)

theorem normalizers (H : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    {δ M a : ℝ} (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q : ℝ) ≤ M * K (J k) ^ δ) :
    Tendsto (fun k => (box (J k) P a).sizeRatio) atTop (𝓝 (1/a)) ∧
    Tendsto (fun k => (box (J k) P a).logRatio) atTop (𝓝 1) := by
  obtain ⟨A,hA,hp'⟩ := H
  let E := HarmonicBox.budget A
  have hE : 1 ≤ E := HarmonicBox.budget_ge hA
  obtain ⟨T,hT,hb⟩ := budget_growth J P hd hm hw hq
  have he : 0 < E := zero_lt_one.trans_le hE
  refine Growth.normalization (C := E*exp 4) (D := Harmonic.K E) hA J P ha
    (fun k => budget (J k) P) (by positivity) (by unfold Harmonic.K; positivity) hT hw ?_ ?_
  · filter_upwards [hb] with k hk
    exact ⟨budget_one _ _,hk,(Growth.logQ_le _).trans (budget_bound _ _)⟩
  · apply Eventually.of_forall
    intro k
    let B := box (J k) P a
    have hs := HarmonicBox.mertens_of_standard B hp hA hp' (budget_one (J k) P)
    exact HarmonicBox.estimate B hp hs (budget_bound _ _)

theorem assemble (H : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    {δ M a : ℝ} (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q : ℝ) ≤ M * K (J k) ^ δ)
    (e : Remainder J μ P a) : RawEstimates J μ P a := by
  have h := normalizers J P H hp hd hm ha hw hq
  exact ⟨h.1,h.2,e.linear,e.quadratic⟩

theorem weighted (H : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    {δ M : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q : ℝ) ≤ M * K (J k) ^ δ)
    (h : ∀ a : ℝ, 0 < a → a < (1-2*δ)/3 → Remainder J μ P a) :
    (1-2*δ)/(4+δ) ≤ liminf ((family J μ).mass (nonzero J μ)) atTop :=
  nonvanishing J μ P hd hd' hm hw hq fun a ha hb =>
    assemble J μ P H hp hd hm ha hw hq (h a ha hb)

theorem weighted_threshold (H : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    {δ M : ℝ} (b : ℕ → ℝ) (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q : ℝ) ≤ M * K (J k) ^ δ)
    (h : ∀ a : ℝ, 0 < a → a < (1-2*δ)/3 → Remainder J μ P a ∧ Smoothing J μ P a b) :
    (1-2*δ)/(4+δ) ≤ liminf ((family J μ).mass (event J μ b)) atTop :=
  threshold J μ P b hd hd' hm hw hq fun a ha hb =>
    ⟨assemble J μ P H hp hd hm ha hw hq (h a ha hb).1,(h a ha hb).2⟩

open Transfer in
theorem counting (E : PrimeEstimates) (H : Inputs (fun k => (J k).F))
    {δ M : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q : ℝ) ≤ M * K (J k) ^ δ)
    (h : ∀ N : ℕ, 0 < N → ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧
      ∀ a : ℝ, 0 < a → a < (1-2*δ)/3 →
        Remainder J (fun k => tilted (J k).F N (H.pos k)) P a) :
    (1-2*δ)/(4+δ) ≤ liminf (fun k =>
      ((univ.filter (fun i => (J k).X.central i ≠ 0)).card : ℝ)/(J k).F.d) atTop := by
  refine single J H hd hd' hm hw hq ?_
  intro N hn
  obtain ⟨S,hs,he⟩ := h N hn
  exact ⟨S,fun a ha hb => assemble J _ S E hs hd hm ha hw hq (he a ha hb)⟩

end QuadraticTwists.Arithmetic.Sieve

namespace QuadraticTwists.Arithmetic.Sieve
open Real Finset Filter Topology

theorem subpower (J : ℕ → Instance) (μ : Weights J) (P : Finset ℕ)
    (H : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0))
    (h : Remainder J μ P Projection.θ) :
    RawEstimates J μ P Projection.θ := by
  refine assemble J μ P H hp (δ := 1) (M := 1) zero_le_one (by norm_num)
    (by norm_num [Projection.θ]) hw ?_ h
  filter_upwards [hq.eventually_lt_const (by norm_num : (0:ℝ) < 1)] with k hk
  have hl := (div_lt_iff₀ (Real.log_pos (weight_gt _))).mp hk
  rw [one_mul] at hl
  rw [one_mul,Real.rpow_one]
  have hq' : 0 < ((J k).D.q:ℝ) := by exact_mod_cast (J k).D.positive
  exact ((Real.log_lt_log_iff hq' (zero_lt_one.trans (weight_gt _))).mp hl).le

end QuadraticTwists.Arithmetic.Sieve

namespace QuadraticTwists.Arithmetic.Joint
open Sieve Real Finset Filter Topology Projection
variable (R : ℕ → Pair) (μ : Pair.Weights R) (P : Finset ℕ)

structure PairRemainder : Prop where
  l : Remainder (left R) μ P θ
  r : Remainder (right R) μ P θ
  mixed : Cov R μ (LeftV R P) (RightV R P) 1
  projection : ProjectedEstimates R μ P

variable (H : PrimeEstimates)
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (hl : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (hr : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (right R k))) atTop (𝓝 0))
include H hw hl hr

theorem assemble_pair (hp : ∀ p ∈ P, Nat.Prime p) (h : PairRemainder R μ P) :
    Obligations R μ P :=
  ⟨subpower _ _ _ H hp hw hl h.l,subpower (right R) μ P H hp hw hr h.r,
    hl,hr,h.mixed,h.projection⟩

theorem weighted_pair (hp : ∀ p ∈ P, Nat.Prime p) (h : PairRemainder R μ P) :
    1 / 10^16 ≤ liminf (fun k => (μ k).mass (R k).simultaneous) atTop :=
  simultaneous R μ P (assemble_pair R μ P H hw hl hr hp h)

theorem counting_pair (T : Transfer.Inputs (fun k => (R k).F))
    (h : ∀ j : ℕ, 0 < j → ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧
      PairRemainder R (fun k => Transfer.tilted (R k).F j (T.pos k)) P) :
    1 / 10^16 ≤ liminf (fun k => ((R k).simultaneous.card : ℝ) / (R k).F.d) atTop := by
  refine Transfer.ordinary R T ?_
  intro j hj
  obtain ⟨S,hs,he⟩ := h j hj
  exact ⟨S,assemble_pair R _ S H hw hl hr hs he⟩

end QuadraticTwists.Arithmetic.Joint
