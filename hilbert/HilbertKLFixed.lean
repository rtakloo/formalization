import HilbertRangeRestriction
import HilbertTraceIntegral
import HilbertFiniteLevel

/-! Knightly–Li, §§3.2–3.3, (7)–(8), (15)–(16), Proposition 4.1.

The trivial central character is built into the scalar quotients
at all places. In particular the conductor divides every nonzero
level, and even k = n+1 gives the required sign character. The
projective finite maximal compact has volume one. In the KL
realization ν is the quotient Haar family of §3.2 (Lebesgue dn,
multiplicative dx/|x| on each diagonal entry, probability dk),
with formal degree n/(4π). Both ν and the test of (16) are fixed
independently of any list of representations, even an empty list.
No additive Fourier measure occurs in (15).

W designates the cuspidal lowest-weight subspace at all real
places before imposing a finite level. Its identification, and
that of the projective quotient with the trivial-central-character
automorphic model, remain part of the relative realization.
KLOperatorLaw states the literature input for all levels and all
smooth finite tests, without any packet or Hecke data. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right

variable {F : Type} [Field F] [NumberField F]

def KLLevelSet (N : Ideal (𝓞 F)) : Set (FinitePGL F) :=
  {u | ∀ w, u w ∈ kOneImage w (localExponent N w)}

def KLBiLevel (N : Ideal (𝓞 F)) (f : FinitePGL F → ℂ) : Prop :=
  ∀ a ∈ KLLevelSet N, ∀ b ∈ KLLevelSet N, ∀ g, f (a*g*b) = f g

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

variable [IsTotallyReal F] [Countable F]
    (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "R" => traceRight (finitePGLHaar F) ν
variable (W : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν))) (N : Ideal (𝓞 F))

def KLFixed : Submodule ℂ H where
  carrier := {v | v ∈ W ∧ ∀ u ∈ KLLevelSet N, R (u,1) v = v}
  zero_mem' := ⟨W.zero_mem,fun _ _ => map_zero _⟩
  add_mem' := by
    rintro v w ⟨hv,hv'⟩ ⟨hw,hw'⟩
    exact ⟨W.add_mem hv hw,fun u hu => by rw [map_add,hv' u hu,hw' u hu]⟩
  smul_mem' := by
    rintro c v ⟨hv,hv'⟩
    exact ⟨W.smul_mem c hv,fun u hu => by rw [map_smul,hv' u hu]⟩

theorem KLFixed_mem (v : H) :
    v ∈ KLFixed ν W N ↔ v ∈ W ∧ ∀ u ∈ KLLevelSet N, R (u,1) v = v := Iff.rfl

def KLOperatorLaw (n : InfinitePlace F → ℕ) (even : ∀ j, Even (n j+1)) : Prop :=
  (∀ j, 2 < n j + 1) →
  ∀ (N : Ideal (𝓞 F)), N ≠ 0 →
  ∀ (f : FinitePGL F → ℂ) (hf : IsLocallyConstant f) (hc : HasCompactSupport f),
  KLBiLevel N f →
  ∀ (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (ν j)),
    let T := traceIntegral (finitePGLHaar F) ν f hf.continuous hc n even kl
    LinearMap.range T ≤ KLFixed ν W N ∧ (KLFixed ν W N)ᗮ ≤ LinearMap.ker T

end QuadraticTwists.Hilbert.Hecke
