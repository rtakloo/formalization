import HilbertMixedIdeleBorel
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "A" => AdeleRing (𝓞 F) F
variable (T : Finset (FinitePlace F))
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] localMeas localBorel localProper mixedUnitBorel mixedUnitCountable
  mixedIdeleMeas mixedIdeleBorel

def mixedIdeleWindow : Set ((∀ w : T, (fieldAt w.val)ˣ) × (V → ℝˣ)) :=
  (Set.univ.pi fun w : T => Units.val ⁻¹' unitShell w.val) ×ˢ
    (Set.univ.pi fun _ : V => Units.val ⁻¹' Set.Ioo (1:ℝ) 2)

omit [IsTotallyReal F] in
theorem mixed_window_open : IsOpen (mixedIdeleWindow T) := by
  apply IsOpen.prod
  · apply isOpen_set_pi Set.finite_univ
    intro w _
    apply IsOpen.preimage Units.continuous_val
    rw [shell_diff]
    exact (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).sdiff Metric.isClosed_closedBall
  exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo.preimage Units.continuous_val)

def mixedIdeleStd (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    Set (AdeleRing (𝓞 F) F)ˣ :=
  {z | (∀ w : FinitePlace F, ‖(mellinFiniteUnit w z).val‖ = 1) ∧
    ∀ v : InfinitePlace F, (mellinRealUnit v z).val ∈ Set.Ioo (1:ℝ) 2}

theorem mixed_window_preimage :
    mixedIdeleProj T ⁻¹' mixedIdeleWindow T ∩ (mixedCylinder T : Set Aˣ) = mixedIdeleStd F := by
  ext z
  constructor
  · rintro ⟨⟨hf,hr⟩,hc⟩
    refine ⟨fun w => ?_, fun v => hr v (Set.mem_univ _)⟩
    by_cases hw : w ∈ T
    · exact hf ⟨w,hw⟩ (Set.mem_univ _)
    exact hc w hw
  rintro ⟨hf,hr⟩
  exact ⟨⟨fun w _ => hf w.val,fun v _ => hr v⟩,fun w _ => hf w⟩

end QuadraticTwists.Hilbert.Hecke
