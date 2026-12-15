import QuadraticTwists.SimpleZeroProfile
import QuadraticTwists.SimpleZeroCounting
import QuadraticTwists.SimpleZeroModes
import QuadraticTwists.HarmonicSmoothing

/-! §21.1. The outstanding input here concerns unnormalized harmonic
sums against individual local Hecke modes, at the actual conductor-dependent
length. The exceptional sets and the clipped moment limits are deductions. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve TraceError Filter Topology Finset Rank Rank.Twists Instance
open scoped Classical

variable (X : ℕ → Instance) (P : Finset ℕ) (a : ℝ)

def mollifier (g : ℝ → ℝ) : Stat X := fun k => M (X k) P a (extension a g)

def Y (j : ℕ) (g : ℝ → ℝ) : Stat X :=
  fun k i => (normalized X k i j).re * mollifier X P a g k i

/-- Monomial cases of the two harmonic limits before the residue
identities. This is an intermediate proof obligation, not a literature input. -/
structure TestData (n : ℕ) : Prop where
  first : ∀ j ∈ Rank.indices n, ∀ g, Test a g →
    Modes X P (Y X P a j g) (∫ x in (0:ℝ)..a, g x + j * Rank.J a g x)
  mixed : ∀ j ∈ Rank.indices n, ∀ g, Test a g → ∀ i ∈ Rank.indices n, ∀ f, Test a f →
    Modes X P (fun k l => Y X P a j g k l * Y X P a i f k l) (Residue.action a j i g f)

variable {a} (R : Transfer.Inputs (fun k => (X k).F)) (E : PrimeEstimates)
    (H : Petersson.Inputs) (Hh : SecondStart.Hecke) (D : Transfer.Ramanujan)
    {δ m : ℝ} (hd : 0 ≤ δ) (hm : 0 < m)
    (hw : Tendsto (fun k => K (X k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((X k).D.q:ℝ) ≤ m*K (X k)^δ)
    (b : ℕ → ℝ) (hb : Tendsto b atTop atTop)

include E H Hh D hd hm hw hq hb

theorem clipped_coefficients {N n : ℕ} (hN : 0 < N) (ha : 0 < a) (ha' : a < Residue.length δ)
    (h : TestData X (Transfer.places N) a n) :
    Residue.CoefficientLimits X (fun k => Transfer.tilted (X k).F N (R.pos k))
      n a (fun k => (X k).scale (b k)) (mollifier X (Transfer.places N) a) := by
  refine ⟨?_,?_,?_⟩
  · intro j hj g hg
    exact clip_linear hN R H Hh D hw (h.first j hj g hg) (h.mixed j hj g hg j hj g hg)
  · intro j hj g hg i hi f hf
    exact clip_bilinear hN R H Hh D hw (h.mixed j hj g hg i hi f hf)
      (h.mixed j hj g hg j hj g hg) (h.mixed i hi f hf i hi f hf)
  · intro g hg
    obtain ⟨C,hC,hrare⟩ := typical X (Transfer.places N) hd hm ha ha' hw hq E
      (Transfer.places_prime N) D R.pos H Hh b hb g hg
    refine ⟨C,hC,?_⟩
    obtain ⟨A,_,hA⟩ := clip_domination X Hh D R hN
    apply negligible_subset (A := fun k => univ.filter fun i =>
      C k < |mollifier X (Transfer.places N) a g k i|)
    · have ht := Filter.Tendsto.const_mul A hrare
      rw [mul_zero] at ht
      apply squeeze_zero' (Eventually.of_forall fun k => Law.mass_nonneg _ _) _ ht
      filter_upwards [hA] with k hk
      unfold Law.mass
      rw [mul_sum]
      exact sum_le_sum fun i _ => hk i
    · exact Eventually.of_forall fun k i hi => mem_filter.mpr ⟨mem_univ _, hi⟩

theorem clips_of_modes (n : ℕ)
    (h : ∀ N : ℕ, 0 < N → ∀ a, 0 < a → a < Residue.length δ →
      TestData X (Transfer.places N) a n) :
    allClips X R n b δ := by
  intro N hN a ha ha'
  exact ⟨_,clipped_coefficients X R E H Hh D hd hm hw hq b hb hN ha ha' (h N hN a ha ha')⟩

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
