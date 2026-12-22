import QuadraticTwists.GaussianShiftProof
import QuadraticTwists.RankSplitDual
import QuadraticTwists.RankWeightData
import QuadraticTwists.RankDiagonalBound
import QuadraticTwists.Reduction

/-! # What remains of §21.1 after the differentiated trace calculation

The splitting of the differentiated dual trace is made uniform in the
instance: every hypothesis of `RankHyperbola.split_dual` is either a
premise of §§5, 20 and 21.1 or a threshold on the weight.  `Packets`
and `DiagonalBound` are the two internal obligations that remain, and
`construct_of_expansion` shows that they, with the residual estimate of
§21.1, give the aggregate estimates of §8 for the differentiated error.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankReduction
open Real Finset Sieve TraceError Transform Hyperbola Aggregate Poisson DoublePoisson
open Arithmetic.RankDiagonalWeight (innerV)
open Arithmetic.Joint.LogTilt.RankProfile
open Arithmetic.RankHyperbola (pairError diagonal residual model raw)

variable {η δ ε : ℝ} {j l : ℕ}

/-- The premises of §§5, 20 and 21.1 that the splitting of the
differentiated dual trace uses. -/
structure SplitInputs : Prop where
  lau : RankFirst.Lau
  petersson : Petersson.Inputs
  coeff : ∀ J : Instance, Functional.RealCoefficients J
  hecke : SecondStart.Hecke
  formula : DoublePoisson.Formula
  dlmf : Arithmetic.Complement.DLMF
  zeta : RankZetaGrowth.ZetaGrowth
  euler : Arithmetic.EulerZero.EulerMaclaurin
  stirling : DiffTrace.StirlingRatio

/-- The second range of §21.1, with the sign condition of both orders. -/
def RankRange (J : Instance) (j l : ℕ) (η R : ℝ) : Prop :=
  sign J.F J.D = (-1:ℂ)^j ∧ sign J.F J.D = (-1:ℂ)^l ∧ 1 ≤ R ∧
    (J.D.q:ℝ)^2*R ≤ K J ^ (1-η) ∧ (J.D.q:ℝ)^(4/3:ℝ)*R ≤ K J ^ (2/3:ℝ)

/-- **The differentiated dual sum splits, uniformly in the
instance.**  Every analytic hypothesis of `split_dual` is discharged
from the premises and a threshold on the weight. -/
theorem split_uniform (H : SplitInputs) (j l : ℕ) :
    ∃ K₀ : ℝ, ∀ J : Instance, K₀ ≤ K J → sign J.F J.D = (-1:ℂ)^j →
      sign J.F J.D = (-1:ℂ)^l → ∀ R : ℝ, 0 ≤ R → ∀ β : ℕ → ℝ,
      dual R β (pairError J j l) =
        test R β (diagonal J j l) + pairSum R β (residual J j l)
          + pairSum R β (RankHyperbola.entry J (model J j l)) := by
  obtain ⟨C,N,hC,hN,hdata⟩ := RankWeightData.data_pair H.lau DiffTrace.shift_holds H.petersson
    H.coeff j l (η := 1) (A := 1) one_pos one_pos (m := 10)
    (by norm_num) (by norm_num)
  obtain ⟨C',hC',hinner⟩ := RankDiagonalWeight.inner_weight DiffTrace.polyshift_holds H.zeta DiffTrace.shift_holds
    H.euler j l (l+2) (by omega) (by omega)
  refine ⟨max (max 8 N) (4*((l+2+2:ℕ):ℝ)),?_⟩
  intro J hj hsj hsl R hR β
  obtain ⟨⟨h₈,hNk⟩,hin⟩ := (show (8 ≤ K J ∧ N ≤ K J) ∧ 4*((l+2+2:ℕ):ℝ) ≤ K J by
    simpa only [max_le_iff] using hj)
  have hT : 2 < T J := StationaryPhase.Rank.tilt_large h₈
  have hK : (4:ℝ) ≤ Sieve.K J := by linarith
  have hell : 2 ≤ MellinBounds.ell J := by
    have := MellinBounds.twice_ell J
    linarith
  obtain ⟨H₁,H₂⟩ := hdata J hNk hsj hsl
  refine RankHyperbola.split_dual J j l DiffTrace.shift_holds H.hecke H.formula H.dlmf hT hK
    (by linarith) hell H.petersson hsj H₁ H₂ (fun _ => rfl) (fun _ => rfl)
    ?_ hR β
  intro r u hu
  have hd := (Nat.mem_divisors.mp hu).1
  have hr : 0 < r := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hu).2
  exact (hinner J u (r/u) (Nat.pos_of_mem_divisors hu)
    (Nat.div_pos (Nat.le_of_dvd hr hd) (Nat.pos_of_mem_divisors hu))
    (by linarith) hin).1

/-- The second range confines each divisor pair. -/
theorem rank_saddle_range {J : Instance} {η R : ℝ} (h : RankRange J j l η R)
    {u v : ℕ} (hu : u ∈ indices R) (hv : v ∈ indices (R/u)) :
    (J.D.q:ℝ)^2*((u:ℝ)*v) ≤ K J ^ (1-η) := by
  have hR := h.2.2.1
  have hR' : 0 < R := by linarith
  have hu' := pos_index hu
  have hh := (le_div_iff₀ hu').mp (le_index hv (by positivity))
  rw [mul_comm] at hh
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans h.2.2.2.1

/-- Only the explicit finite sum of differentiated stationary terms
occurs here. -/
structure Packets (J : Instance) (j l : ℕ) (R B : ℝ) (D : Aggregate.Expansion) : Prop where
  identity : ∀ β : ℕ → ℝ, (∀ r, |β r| ≤ 1) →
    pairSum R β (RankHyperbola.entry J (model J j l)) = leading D (K J) R β
  count : (D.divisors.card:ℝ) ≤ B
  moduli : ∀ g ∈ D.divisors, 0 < D.Q g ∧ D.Q g ≤ (J.D.q:ℝ)^2
  boxes : ∀ g ∈ D.divisors, ∀ u ∈ indices R, ∀ e ∈ indices R,
    BoxEstimates (D.packets g u e) (K J) (D.Q g) R B u e

/-- The lattice counting of §8 for the differentiated stationary
terms: an internal obligation of §§21.1 and 8. -/
def Separated (j l : ℕ) (η δ : ℝ) : Prop :=
  ∃ C K₀ : ℝ, 1 ≤ C ∧ ∀ J : Instance, K₀ ≤ K J → ∀ R : ℝ, RankRange J j l η R →
    ∃ D, Packets J j l R (C*K J^δ) D

/-- The evaluation of the differentiated diagonal: the zero frequency
of the dual sum, less the product action of the manuscript, saves one
power of the weight.  An internal obligation of §21.1. -/
def DiagonalBound (j l : ℕ) (η : ℝ) : Prop :=
  ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → ∀ r : ℕ, 0 < r →
    (J.D.q:ℝ)^2*(r:ℝ) ≤ K J ^ (1-η) → |diagonal J j l r| ≤ C / K J

/-- **§21.1 discharges it.** -/
theorem diagonal_bound (hη : 0 < η) (H : SplitInputs) (hjl : Even (j+l)) :
    DiagonalBound j l η :=
  RankDiagonalBound.diagonal_estimate hη H.stirling DiffTrace.polyshift_holds H.zeta DiffTrace.shift_holds H.euler j l hjl

/-- The aggregate estimates of §8 for the differentiated error. -/
def RankConstruction (j l : ℕ) (η δ : ℝ) : Prop :=
  ∃ C K₀ : ℝ, 1 ≤ C ∧ ∀ J : Instance, K₀ ≤ K J → ∀ R : ℝ, RankRange J j l η R →
    ∃ D : Expansion, Estimates D (pairError J j l) (K J) (J.D.q:ℝ) R (C * K J ^ δ)

/-- The conclusion of §21.1 for one pair of orders. -/
def RankConclusion (j l : ℕ) (η ε : ℝ) : Prop :=
  ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → ∀ R : ℝ, RankRange J j l η R →
    weighted R (pairError J j l) ≤
      C * K J ^ (-(1/3:ℝ)+ε) * (J.D.q:ℝ)^(2/3:ℝ) * √R

/-- **§8 for the differentiated error.** -/
theorem rank_deduction (hε : 0 < ε) (H : RankConstruction j l η (ε/2)) :
    RankConclusion j l η ε := by
  obtain ⟨C,K₀,hC,h⟩ := H
  refine ⟨constant C,K₀,constant_pos hC,?_⟩
  intro J hj R hr
  obtain ⟨D,hD⟩ := h J hj R hr
  exact weighted_bound (weight_gt J).le (conductor_ge J.D) hr.2.2.1 hC hε hr.2.2.2.2 hD

/-- **The differentiated aggregate.**  The residual estimate of §21.1,
the differentiated diagonal and the lattice counting of §8 give the
aggregate estimates for the differentiated error. -/
theorem construct_of_expansion (hη : 0 < η) (hd : 0 < δ) (H : SplitInputs)
    (h : Cost.DivisorBound) (hdiag : DiagonalBound j l η)
    (hs : ExpansionAt j l η) (hp : Separated j l η δ) :
    RankConstruction j l η δ := by
  obtain ⟨A,K₁,hA,ha⟩ := hdiag
  obtain ⟨B,K₂,hB,hb⟩ := remainder_estimate_of_expansion hη hd h hs
  obtain ⟨C,K₃,hC,hc⟩ := hp
  obtain ⟨K₄,hsplit⟩ := split_uniform H j l
  let L := A+B+C
  have hL : 1 ≤ L := by unfold L; linarith
  refine ⟨L,max (max 6 K₁) (max (max K₂ K₃) K₄),hL,?_⟩
  intro J hj R hr
  obtain ⟨⟨hk,h₁⟩,⟨h₂,h₃⟩,h₄⟩ := (show (6 ≤ K J ∧ K₁ ≤ K J) ∧ (K₂ ≤ K J ∧ K₃ ≤ K J)
    ∧ K₄ ≤ K J by simpa only [max_le_iff,and_assoc] using hj)
  have ht : 1 ≤ K J ^ δ := Real.one_le_rpow (weight_gt J).le hd.le
  have ht' := zero_le_one.trans ht
  have hc' := mul_le_mul_of_nonneg_right (show C ≤ L by unfold L; linarith) ht'
  obtain ⟨D,d⟩ := hc J h₃ R hr
  let X : Aggregate.Expansion := {D with diag := diagonal J j l, saddle := residual J j l}
  refine ⟨X,?_,?_,?_,d.count.trans hc',d.moduli,?_⟩
  · intro β hβ
    rw [hsplit J h₄ hr.1 hr.2.1 R (zero_le_one.trans hr.2.2.1) β,d.identity β hβ]
    rfl
  · intro r hri
    have hq := conductor_ge J.D
    have hr' : (J.D.q:ℝ)^2*(r:ℝ) ≤ K J ^ (1-η) :=
      (mul_le_mul_of_nonneg_left (le_index hri (zero_le_one.trans hr.2.2.1))
        (by positivity)).trans hr.2.2.2.1
    exact (ha J h₁ r (mem_Icc.mp hri).1 hr').trans
      (div_le_div_of_nonneg_right ((show A ≤ L by unfold L; linarith).trans
        (le_mul_of_one_le_right (zero_le_one.trans hL) ht)) (by linarith))
  · intro u hu v hv
    have hl := hb J h₂ u v (mem_Icc.mp hu).1 (mem_Icc.mp hv).1
      (rank_saddle_range hr hu hv)
    refine hl.trans ?_
    have hkj : 0 < K J := by linarith
    have hm : B ≤ L := by unfold L; linarith
    gcongr
  · intro g hg u hu e he
    exact Reduction.enlarge (d.boxes g hg u hu e he) hc'

/-- **§21.1 for one pair of orders, up to its two internal
obligations.** -/
theorem equation_rank (hη : 0 < η) (he : 0 < ε) (H : SplitInputs)
    (h : Cost.DivisorBound) (hjl : Even (j+l))
    (hs : ExpansionAt j l η) (hp : Separated j l η (ε/2)) :
    RankConclusion j l η ε :=
  rank_deduction he (construct_of_expansion hη (by positivity) H h
    (diagonal_bound hη H hjl) hs hp)

/-- **§21.1 for one pair of orders, up to the lattice counting of
§8.**  The differentiated expansion, the differentiated diagonal and
the residual estimate are all discharged; `Separated` is the only
obligation left. -/
theorem equation_rank_of_inputs (hη : 0 < η) (he : 0 < ε) (H : SplitInputs)
    (Hi : StationaryPhase.Rank.Inputs) (h : Cost.DivisorBound) (hjl : Even (j+l))
    (hp : Separated j l η (ε/2)) :
    RankConclusion j l η ε :=
  equation_rank hη he H h hjl (expansion_at hη Hi j l) hp

end QuadraticTwists.Arithmetic.RankReduction
