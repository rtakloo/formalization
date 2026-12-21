import QuadraticTwists.RankStationaryPhase
import QuadraticTwists.RankTransform
import QuadraticTwists.Hyperbola

/-! # The differentiated entry of the dual trace, §21.1

The normalization of one entry by its Hecke index is weight-free, so
the entry bound of §6 holds verbatim for the differentiated expansion.
`RankHyperbola` names the three objects of the dual trace — the
oscillatory sum, its stationary model and their difference — and
`RankReduction` states what §21.1 leaves for the arithmetic summation.
-/
noncomputable section
namespace QuadraticTwists.SaddleSum.Rank
open Real Finset Arithmetic Arithmetic.Sieve Poisson DoublePoisson SaddleSum
open Arithmetic.Joint.LogTilt.RankProfile (T)

variable {B H ε : ℝ}

/-- One normalized entry of the differentiated dual trace. -/
theorem entry_bound (h : Arithmetic.Cost.DivisorBound) (he : 0 < ε)
    (hb : 0 < B) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (J : Instance), 2 ≤ K J → ∀ (Q u v : ℕ), 0 < u → 0 < v →
      ((Q^2*v:ℕ):ℝ) ≤ K J → ∀ {D E : Primitive} (i : Period Q D) (e : Period Q E)
      (j l : ℕ) (I : Triple → ℂ) (V χ phase : ℂ), ‖χ‖ ≤ 1 → ‖phase‖ = 1 →
      Expansion J j l B H i e u v I V →
      |entry u v χ phase (V - StationWeight.Rank.rankMain J j l i e u v)| ≤
        (C * amp Q D E * K J^ε) * K J^(-(3/2:ℝ)) * (Q:ℝ)^2 * (√(v:ℝ)/u) := by
  obtain ⟨C,hC,hc⟩ := summed_remainder h he hb hH
  refine ⟨8*π*C,by positivity,?_⟩
  intro J hK Q u v hu hv hz D E i e j l I V χ phase ha hP X
  have hM := hc J hK Q u v hv hz i e j l I V X
  exact (exterior hu hv _ χ phase ha hP hM).trans_eq
    (by rw [Real.rpow_add (by linarith : 0 < K J) (-(3/2:ℝ)) ε];ring)

end QuadraticTwists.SaddleSum.Rank

namespace QuadraticTwists.Arithmetic.RankHyperbola
open Real Finset Sieve TraceError Transform Hyperbola Aggregate Poisson DoublePoisson

variable (J : Instance) (j l : ℕ)

/-- The whole oscillatory sum of one pair of divisors. -/
def raw := RankTransform.waves Dyadic.partition J j l

/-- Its stationary model. -/
def model := StationWeight.Rank.rankMain J j l
  (individual (Transform.datum J)) (individual (Transform.datum J))

def entry (f : ℕ → ℕ → ℂ) (u v : ℕ) :=
  SaddleSum.entry u v (J.D.value u) (Hyperbola.phase J) (f u v)

def residual (u v : ℕ) := entry J (fun a b => raw J j l a b - model J j l a b) u v

theorem entry_split (u v : ℕ) :
    entry J (raw J j l) u v = residual J j l u v + entry J (model J j l) u v := by
  unfold residual entry SaddleSum.entry
  simp only [mul_sub,Complex.sub_re,sub_div,sub_add_cancel]

end QuadraticTwists.Arithmetic.RankHyperbola

namespace QuadraticTwists.Arithmetic.RankReduction
open Real Finset Sieve TraceError Transform Hyperbola Aggregate Poisson DoublePoisson
open Arithmetic.Joint.LogTilt.RankProfile (T)
variable {η δ : ℝ} {j l : ℕ}

/-- The differentiated tuple integrals may be taken over just the
retained dyadic pieces.  The complete oscillatory sum is still the
value to be estimated, and both constants precede all instances. -/
def ExpansionAt (j l : ℕ) (η : ℝ) : Prop :=
  ∃ B H K₀ : ℝ, 0 < B ∧ 0 ≤ H ∧ ∀ J : Instance, K₀ ≤ K J →
    ∀ u v : ℕ, 0 < u → 0 < v → (J.D.q:ℝ)^2*((u:ℝ)*v) ≤ K J ^ (1-η) →
    ∃ I : SaddleSum.Triple → ℂ,
      SaddleSum.Rank.Expansion J j l B H (individual (Transform.datum J))
        (individual (Transform.datum J)) u v I (RankHyperbola.raw J j l u v)

/-- **§21.1 supplies the differentiated expansion.** -/
theorem expansion_at (hη : 0 < η) (H : StationaryPhase.Rank.Inputs) (j l : ℕ) :
    ExpansionAt j l η := by
  obtain ⟨B,G,K₀,hB,hG,h⟩ := StationaryPhase.Rank.expansion hη H j l
  refine ⟨B,G,K₀,hB,hG,?_⟩
  intro J hk u v hu hv hr
  have hul : (u:ℝ) ≤ K J := by
    have hq : (1:ℝ) ≤ (J.D.q:ℝ)^2 := one_le_pow₀ (by exact_mod_cast J.D.positive)
    have hv' : (1:ℝ) ≤ (v:ℝ) := by exact_mod_cast hv
    have hu' : (0:ℝ) ≤ (u:ℝ) := Nat.cast_nonneg u
    have hp := zero_lt_one.trans (weight_gt J)
    have h₂ : (u:ℝ)*1 ≤ (u:ℝ)*v := mul_le_mul_of_nonneg_left hv' hu'
    have h₃ : 1*((u:ℝ)*v) ≤ (J.D.q:ℝ)^2*((u:ℝ)*v) :=
      mul_le_mul_of_nonneg_right hq (by positivity)
    have h₁ : (u:ℝ) ≤ (J.D.q:ℝ)^2*((u:ℝ)*v) := by linarith
    exact h₁.trans (hr.trans ((Real.rpow_le_rpow_of_exponent_le (weight_gt J).le
      (by linarith : 1-η ≤ 1)).trans_eq (Real.rpow_one _)))
  exact h J hk J.D.q (Transform.datum J) (Transform.datum J)
    (individual (Transform.datum J)) (individual (Transform.datum J)) rfl rfl
    (Gauss.nat_value J.D) (Gauss.nat_value J.D) u v hu hul hv
    (StationaryPhase.insertion (η := η) J J.D.q u v hu hr)

/-- **What the differentiated saddle analysis leaves to the arithmetic
summation**: each normalized entry of the residual saves `K^(-3/2+δ)`. -/
theorem remainder_estimate_of_expansion (hη : 0 < η) (hd : 0 < δ)
    (h : Cost.DivisorBound) (hs : ExpansionAt j l η) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J →
      ∀ u v : ℕ, 0 < u → 0 < v → (J.D.q:ℝ)^2*((u:ℝ)*v) ≤ K J ^ (1-η) →
      |RankHyperbola.residual J j l u v| ≤
        (C*K J^δ) * K J ^ (-(3/2:ℝ)) * (J.D.q:ℝ)^2 * (√(v:ℝ)/u) := by
  obtain ⟨B,H,K₁,hB,hH,hh⟩ := hs
  obtain ⟨C,hC,hc⟩ := SaddleSum.Rank.entry_bound h hd hB hH
  refine ⟨C,max 2 K₁,hC,?_⟩
  intro J hj u v hu hv hr
  have ht := max_le_iff.mp hj
  have hphase : ‖Hyperbola.phase J‖ = 1 := by simp [Hyperbola.phase]
  obtain ⟨I,hI⟩ := hh J ht.2 u v hu hv hr
  have he := hc J ht.1 J.D.q u v hu hv (Reduction.range hη J hu hr)
    (individual (Transform.datum J)) (individual (Transform.datum J)) j l I
    (RankHyperbola.raw J j l u v) (J.D.value u) (Hyperbola.phase J)
    (J.D.χ.norm_le_one _) hphase hI
  have ham : SaddleSum.amp J.D.q (Transform.datum J) (Transform.datum J) = 1 :=
    Reduction.amp J
  rw [ham,mul_one] at he
  exact he

/-- **The differentiated residual estimate.** -/
theorem remainder_estimate (hη : 0 < η) (hd : 0 < δ) (h : Cost.DivisorBound)
    (Hi : StationaryPhase.Rank.Inputs) (j l : ℕ) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J →
      ∀ u v : ℕ, 0 < u → 0 < v → (J.D.q:ℝ)^2*((u:ℝ)*v) ≤ K J ^ (1-η) →
      |RankHyperbola.residual J j l u v| ≤
        (C*K J^δ) * K J ^ (-(3/2:ℝ)) * (J.D.q:ℝ)^2 * (√(v:ℝ)/u) :=
  remainder_estimate_of_expansion hη hd h (expansion_at hη Hi j l)

end QuadraticTwists.Arithmetic.RankReduction
