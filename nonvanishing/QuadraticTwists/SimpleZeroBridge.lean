import QuadraticTwists.SimpleZeroPair
import QuadraticTwists.SimpleZeroGenerating

/-! §21.1. The four remaining proof obligations are explicit:
two unmollified trace estimates and the two unshifted coefficient
limits. The statements below are conditional on those obligations. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve Filter Topology DiffTrace

variable (J : ℕ → Instance)

def FirstTrace (n : ℕ) :=
  ∀ j ∈ Rank.indices n, FirstBound J (fun k r =>
    traceSingle (J k) (derivativeStat J j k) r - firstDiagonal (J k) j r)

def MixedTrace (n : ℕ) :=
  ∀ j ∈ Rank.indices n, ∀ i ∈ Rank.indices n, TraceBound J (fun k r =>
    tracePair (J k) (derivativeStat J j k) (derivativeStat J i k) r - mixedDiagonal (J k) j i r)

def FirstCoefficients (δ : ℝ) :=
  ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) →
    ∀ a, 0 < a → a < Residue.length δ → ∀ g, Rank.Test a g →
      converges (fun k => singleMoment (boxAt (J k) P a) (extension a g)) (sourceTest a g)

def MixedCoefficients (δ : ℝ) :=
  ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) →
    ∀ a, 0 < a → a < Residue.length δ →
    ∀ g, Rank.Test a g → ∀ f, Rank.Test a f → ∀ u v,
      Tendsto (fun k => pairFunctional (boxAt (J k) P a) (extension a g)
        (extension a f) (power u v)) atTop (𝓝 (coeffTest a g f u v))

variable (R : Transfer.Inputs (fun k => (J k).F)) (E : PrimeEstimates)
    (H : Petersson.Inputs) (Hh : SecondStart.Hecke) (D : Transfer.Ramanujan)
    (st : StirlingRatio) {δ m : ℝ} (hd : 0 ≤ δ) (hm : 0 < m)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ m*K (J k)^δ)
    (n : ℕ) (b : ℕ → ℝ) (hb : Tendsto b atTop atTop)
    (tr : FirstTrace J n) (tr₂ : MixedTrace J n)
    (co : FirstCoefficients J δ) (co₂ : MixedCoefficients J δ)

include E Hh st hd hm hw hq tr tr₂ co co₂

theorem harmonic_modes (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    {a : ℝ} (ha : 0 < a) (ha' : a < Residue.length δ) : TestData J P a n := by
  constructor
  · intro j hj g hg
    exact first_from_coefficients J P E hp hd hm hw hq ha ha' Hh st j hg
      (tr j hj) (co P hp a ha ha' g hg)
  · intro j hj g hg i hi f hf
    exact mixed_from_coefficients J P hw E hp hd hm hq ha ha' Hh st j i hg hf
      (tr₂ j hj i hi) (co₂ P hp a ha ha' g hg f hf)

include H D hb

theorem clips_from_four : allClips J R n b δ :=
  clips_of_modes J R E H Hh D hd hm hw hq b hb n fun N _ _ ha ha' =>
    harmonic_modes J E Hh st hd hm hw hq n tr tr₂ co co₂
      _ (Transfer.places_prime N) ha ha'

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
