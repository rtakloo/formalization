import HilbertHarmonicBlockDisk
import HilbertHarmonicArchAdmission

/-! §24, lines 5516–5519. Extract local slices at the admitted weight itself.
Every finite list of requested slots shares one reference tensor. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset
open scoped ContDiff
attribute [local instance] localMeas localBorel localProper hHaar
  projMeas projBorel localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] trace_product_haar trace_product_right
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
variable (E : Finset (FinitePlace F))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    {ι : Type}
local notation "S₀" => mixedPrimeSet E
local notation "m" => finitePGLHaar F
local notation "Ω" => traceVolume m η
local notation "C" => continuousClasses Ω
local notation "H₀" => Lp ℂ 2 Ω
variable (Y : ∀ w : FinitePlace F, HarmonicKirillovData w)
    (x : ∀ w, ι → (harmonicKirillovPlace w (Y w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (D₀ : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y w)))
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
local notation "M₀" => (fun w => harmonicKirillovPlace w (Y w))

local notation "R" => traceRight m η

/-- The singleton packet uses only this block. Its common reference vector
has a bounded continuous representative. -/
theorem harmonic_block_reference (k : ℕ) (i : ι)
    (away : ∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0)
    (tensor : harmonicBlockDisk E η Y x H D₀ Q k i) :
    ∃ z ∈ Q i, ‖z‖ = 1 ∧
      (∃ φ : TraceQuotient F → ℂ, Continuous φ ∧ ⇑z =ᵐ[Ω] φ ∧ ∃ b : ℝ, ∀ y, ‖φ y‖ ≤ b) ∧
      ∀ w ∈ E, ∃ A : (M₀ w).D.X (x w i) →ₗᵢ[ℂ] H₀,
        A ((M₀ w).h (x w i)) = z ∧ (∀ v, A v ∈ Q i) ∧
        ∀ g v, A ((M₀ w).D.ρ (x w i) ((M₀ w).H.e (projAt w g)) v) =
          R (harmonicInsert w g) (A v) := by
  let xp := fun w (_ : Unit) => x w i
  let qp := fun _ : Unit => Q i
  let p : Finset Unit := univ
  let a : ↥p := ⟨(),mem_univ _⟩
  obtain ⟨M,hr,_,inc,_,low,_⟩ := harmonic_block_disk_packet E η Y xp H D₀ qp k
    (fun j l h => (h (Subsingleton.elim j l)).elim) p (fun _ _ => away) (fun _ _ => tensor)
  let u := fun w : ↥E => (M₀ w.val).h (x w.val i)
  have unit (w : ↥E) : ‖u w‖ = 1 := (M₀ w.val).H.unit _
  refine ⟨M.vector a u,inc a u,?_,low a,?_⟩
  · have h : ⟪M.vector a u,M.vector a u⟫_ℂ = 1 := by
      rw [M.vector_pair]
      refine prod_eq_one fun w _ => ?_
      rw [inner_self_eq_norm_sq_to_K,unit w]
      simp
    have sq : ‖M.vector a u‖ ^ 2 = (1:ℝ) := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ),h]
      simp
    nlinarith [norm_nonneg (M.vector a u)]
  intro w hw
  let j : ↥E := ⟨w,hw⟩
  obtain ⟨A,hA,tr⟩ := harmonic_packet_slice M a u j
    (fun v hv => ⟨v,hv,rfl⟩) (fun v _ => unit v) m LinearIsometry.id (by simp [hr])
  refine ⟨A,?_,?_,fun g v => tr v g⟩
  · change A (u j) = _
    rw [hA,Function.update_eq_self]
    rfl
  intro v
  rw [hA]
  exact inc a _

variable (ram : ∀ k i, harmonicArchAdmission η (Q i) (H k) →
    {w | ((D₀ w).label (x w i)).1 ≠ 0}.Finite)
    (tensor : ∀ T : Finset (FinitePlace F), E ⊆ T → ∀ k i, harmonicArchAdmission η (Q i) (H k) →
      (∀ w ∉ T, ((D₀ w).label (x w i)).1 = 0) → harmonicBlockDisk T η Y x H D₀ Q k i)

include ram tensor in
theorem harmonic_block_slices :
    (∀ w i k, harmonicArchAdmission η (Q i) (H k) →
      harmonicHasSlice w (M₀ w) m η (Q i) (x w i)) ∧
    ∀ k i, harmonicArchAdmission η (Q i) (H k) → ∀ S : Finset P,
      ∃ z ∈ Q i, ‖z‖ = 1 ∧ z ∈ C ∧
      ∀ w ∈ S, ∃ A : (M₀ w).D.X (x w i) →ₗᵢ[ℂ] H₀, A ((M₀ w).h (x w i)) = z ∧
        (∀ v, A v ∈ Q i) ∧ ∀ g v, A ((M₀ w).D.ρ (x w i) ((M₀ w).H.e (projAt w g)) v) =
          R (harmonicInsert w g) (A v) := by
  suffices h : ∀ k i, harmonicArchAdmission η (Q i) (H k) → ∀ S : Finset P,
      ∃ z ∈ Q i, ‖z‖ = 1 ∧ z ∈ C ∧
      ∀ w ∈ S, ∃ A : (M₀ w).D.X (x w i) →ₗᵢ[ℂ] H₀, A ((M₀ w).h (x w i)) = z ∧
        (∀ v, A v ∈ Q i) ∧ ∀ g v, A ((M₀ w).D.ρ (x w i) ((M₀ w).H.e (projAt w g)) v) =
          R (harmonicInsert w g) (A v) by
    refine ⟨?_,h⟩
    intro w i k hi
    obtain ⟨_,_,_,_,sl⟩ := h k i hi {w}
    obtain ⟨A,_,mem,act⟩ := sl w (mem_singleton_self _)
    exact ⟨A,mem,act⟩
  intro k i hi S
  let f := ram k i hi
  let T := E ∪ S ∪ f.toFinset
  have sub : E ⊆ T := Subset.trans subset_union_left subset_union_left
  have req : S ⊆ T := Subset.trans subset_union_right subset_union_left
  have out (w) (hw : w ∉ T) : ((D₀ w).label (x w i)).1 = 0 := by
    by_contra ne
    exact hw (mem_union_right _ (f.mem_toFinset.mpr ne))
  obtain ⟨z,hz,unit,⟨φ,hφ,eq,_⟩,sl⟩ := harmonic_block_reference T η Y x H D₀ Q k i out
    (tensor T sub k i hi out)
  exact ⟨z,hz,unit,⟨φ,hφ,eq⟩,fun w hw => sl w (req hw)⟩

end QuadraticTwists.Hilbert.Hecke
