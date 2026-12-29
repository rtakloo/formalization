import HilbertFrickeMatrix

/-! §23. Actions of the cutoff and signed level-one operators on
a single representation. The r=1 operator uses the density correction.
For a family, the same inverse uniformizer is to be used throughout. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField LinearMap
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
  {τ : fieldAt w → ℂ} {d : ℕ} (M : KirillovModel (F:=F) w τ d)
  {t : LocalTests F} (R : TestRealization w M t)
  {σ : M.P.Ω} {c : ℕ} (L : LevelTable w M R σ c)
  {ε : ℂ} (B : FrickeData w M R L ε)
local notation "X" => M.P.X σ
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)

/-- Common operator data. Schmidt's dimension formula, the action
of normalized compact averaging on invariants, and the shell action
are exposed separately. -/
structure CutoffData (x : ℂ) where
  U : X →ₗ[ℂ] X
  E : ℕ → X →ₗ[ℂ] X
  mask : UnitMask L.table U
  us : IsSymmetric U
  es : ∀ r, IsSymmetric (E r)
  [finite : ∀ r, FiniteDimensional ℂ (range (E r))]
  dim : ∀ r, Module.finrank ℂ (range (E r)) = r+1-c
  fixed : ∀ r v, (∀ m, levelRep w r m → M.P.ρ σ (realizedRep w M R m) v = v) → E r v = v
  satake : c = 0 → L.table.b = (1+(L.table.q:ℂ)⁻¹) * x
  special : c = 1 → L.table.b^2 = ((L.table.q:ℂ)⁻¹)^2

attribute [instance] CutoffData.finite
variable {x : ℂ} (C : CutoffData w M R L x)

def cutoffOp (r : ℕ) : X →ₗ[ℂ] X :=
  (if r = 1 then (levelDensity q)⁻¹ else 1) • C.U.comp ((C.E r).comp C.U)

def signedOne : X →ₗ[ℂ] X :=
  (levelDensity q)⁻¹ • C.U.comp ((frickeAction w M R L B 1).comp ((C.E 1).comp C.U))

theorem matrix_one (hu : localUnitary M.P) (v : X) :
    cutoffOp w M R L C 1 v = (if c ≤ 1 then inner (𝕜:=ℂ) (M.P.h σ) v • M.P.h σ else 0) ∧
    signedOne w M R L B C v =
      frickeScalar c x ε • (inner (𝕜:=ℂ) (M.P.h σ) v • M.P.h σ) := by
  have hq : 1 < L.table.q := by
    rw [L.residue]
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  let H := unitLevelOfDim L.table C.U (C.E 1) C.mask (M.P.unit σ) C.us (C.es 1)
    (C.dim 1) (translate_fixed w M R σ L (C.E 1) (C.fixed 1))
  have ht := level_one_actions L.table C.U (C.E 1) H
    (matrix_level_fricke w M R L B hu x C.satake C.special) hq v
  rw [L.residue] at ht
  exact ht

include B in
theorem cutoff_action (hu : localUnitary M.P) (r : ℕ) (hr : 1 ≤ r) (v : X) :
    cutoffOp w M R L C r v = if c ≤ r then inner (𝕜:=ℂ) (M.P.h σ) v • M.P.h σ else 0 := by
  by_cases h : r = 1
  · subst r
    exact (matrix_one w M R L B C hu v).1
  rw [cutoffOp,if_neg h,one_smul]
  exact exact_cutoff w M R σ L r (by omega) C.U (C.E r) C.mask C.us (C.es r)
    (C.dim r) (C.fixed r) v

theorem fricke_deep (hc : 2 ≤ c) :
    frickeAction w M R L B c (M.P.h σ) = ε • M.P.h σ := by
  have hh : M.P.h σ = oldVector L.table 0 := by
    simpa [oldFirst,oldSecond,show ¬ c ≤ 1 by omega,show c ≠ 0 by omega]
      using shell_expansion L.table
  exact (congrArg (frickeAction w M R L B c) hh).trans
    (B.eigen.trans (congrArg (ε • ·) hh.symm))

end QuadraticTwists.Hilbert.Hecke
