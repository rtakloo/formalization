import HilbertWhittakerAction
import HilbertPowerShell

/-! §24. Identify the translated shell with an actual packet vector
before evaluating the Whittaker functional. Neither a fixed subspace
nor its continuous representatives need be translation invariant. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right traceVolume_openPos

set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 200000

variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {S : Set (Ideal (𝓞 F))} {K : ℝ} {r₀ : Places S K → ℕ} {x : ι → Places S K → ℝ}
    {ν : InfinitePlace F → Measure RealPGL} [∀ j, (ν j).IsHaarMeasure]
    {n : InfinitePlace F → ℕ}
    (P : PacketModel E τ L component l r₀ x ν n (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))
    (A : TraceLevels E τ L component l)
    (he : P.ρ = traceRight (finitePGLHaar F) ν)
    (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    {W : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν))}
    (low : ∀ i u, P.fixedVector A i u ∈ W)

local notation "V" => KLFixed ν W (wwLevelIdeal E A.R)
local notation "Ω" => traceVolume (finitePGLHaar F) ν

def includedRight (D : Submodule ℂ (Lp ℂ 2 Ω)) (k : ContinuousReps (Y:=TraceQuotient F) (μ:=Ω) D)
    (u : D) (g : TraceGroup F) : continuousClasses Ω :=
  continuousRight (finitePGLHaar F) ν g (continuousClasses_inclusion (m:=Ω) D k u)

theorem includedRight_val (D : Submodule ℂ (Lp ℂ 2 Ω)) (k : ContinuousReps (Y:=TraceQuotient F) (μ:=Ω) D)
    (u : D) (g : TraceGroup F) :
    (includedRight (F:=F) (ν:=ν) D k u g).val = traceRight (F:=F) (finitePGLHaar F) ν g u.val := rfl

def packetShellTranslate (reps : ContinuousReps V) (i : ι) (g : TraceGroup F) : continuousClasses Ω :=
  includedRight (F:=F) (ν:=ν) _ reps (P.shellIn A he bad low i) g

theorem packetShellTranslate_val (reps : ContinuousReps V) (i : ι) (hi : i ∈ l) (g : TraceGroup F) :
    (packetShellTranslate (F:=F) (ν:=ν) (W:=W) P A he bad low reps i g).val =
      P.ρ g (P.vector ⟨i,hi⟩ (fun w => (L w.val w.property).h (component w.val w.property i))) := by
  rw [packetShellTranslate,includedRight_val]
  rw [P.shellIn_val A he bad low i hi,he]

theorem packetShellTranslate_independent (reps : ContinuousReps V) (i : ι) (hi : i ∈ l) (g : TraceGroup F)
    (D : Submodule ℂ (Lp ℂ 2 Ω)) (k : ContinuousReps (Y:=TraceQuotient F) (μ:=Ω) D) (u : D)
    (hu : u.val = P.vector ⟨i,hi⟩ (fun w => (L w.val w.property).h (component w.val w.property i))) :
    packetShellTranslate (F:=F) (ν:=ν) (W:=W) P A he bad low reps i g =
      includedRight (F:=F) (ν:=ν) D k u g := by
  apply Subtype.ext
  rw [packetShellTranslate_val P A he bad low reps i hi,includedRight_val,he]
  exact congrArg (traceRight (F:=F) (finitePGLHaar F) ν g) hu.symm

theorem packetShell_unit (i : ι) (hi : i ∈ l) :
    ⟪(P.shellIn A he bad low i).val,(P.shellIn A he bad low i).val⟫_ℂ = 1 := by
  rw [P.shellIn_val A he bad low i hi,P.vector_pair]
  apply Finset.prod_eq_one
  intro w _
  simp [inner_self_eq_norm_sq_to_K,(L w.val w.property).H.unit]

attribute [local instance] adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
  localMeas localBorel localProper hHaar
variable (v : InfinitePlace F)
    (hc : ∀ w, BallConductor (F:=F) w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (hbad : ∀ w ∉ E, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (ψ : AdeleRing (𝓞 F) F → ℂ)
    (hpψ : ∀ b : F, ψ (algebraMap F (AdeleRing (𝓞 F) F) b) = 1)
    (productψ : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) *
      ∏ j, charOne (archCoord j (y.1 j)))
    (μ : Measure (AdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s μ)

variable [μ.Regular] (vol : (μ.restrict s).real Set.univ = 1)

local notation "J" => whittakerLinear v E τ L hc hbad ψ hpψ productψ μ s axis vol Ω

theorem packetShellTranslate_period (reps : ContinuousReps V) (i : ι) :
    J (packetShellTranslate (F:=F) (ν:=ν) (W:=W) P A he bad low reps i (axisDelta E τ L)) =
      ∫ z in s, (conj (ψ z) • evaluation (Y:=TraceQuotient F) (μ:=Ω) V reps (traceAxis E τ L z)) (P.shellIn A he bad low i) ∂μ :=
  whittakerLinear_delta (F:=F) (finitePGLHaar F) ν v E τ L hc hbad ψ hpψ productψ μ s axis vol V reps (P.shellIn A he bad low i)

variable (Q : PacketModel E τ L component l (fun _ => 0) x ν n (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))
    (hq : Q.ρ = traceRight (finitePGLHaar F) ν)
    (qlow : ∀ i u, Q.fixedVector A i u ∈ W)
    (powers : Q.AllPowers) (r : Places S K → ℕ)

theorem packetShellTranslate_powers (reps : ContinuousReps V) (i : ι) (g : TraceGroup F) :
    packetShellTranslate (F:=F) (ν:=ν) (W:=W) (Q.atPowers powers r) A hq bad qlow reps i g =
      packetShellTranslate (F:=F) (ν:=ν) (W:=W) Q A hq bad qlow reps i g := rfl

theorem packetShellTranslate_period_powers (reps : ContinuousReps V) (i : ι) :
    J (packetShellTranslate (F:=F) (ν:=ν) (W:=W) (Q.atPowers powers r) A hq bad qlow reps i (axisDelta E τ L)) =
      ∫ z in s, (conj (ψ z) • evaluation (Y:=TraceQuotient F) (μ:=Ω) V reps (traceAxis E τ L z)) (Q.shellIn A hq bad qlow i) ∂μ := by
  rw [packetShellTranslate_powers,packetShellTranslate_period]

end QuadraticTwists.Hilbert.Hecke
