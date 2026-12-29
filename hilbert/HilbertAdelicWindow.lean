import HilbertAdelicCoordinates
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The reference cylinder uses the same integral condition at all finite
places. Its image has product volume one, independently of the truncation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory
open scoped Classical
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
attribute [local instance] localMeas localBorel localProper hHaar

def stdBox (F : Type) [Field F] [NumberField F] [IsTotallyReal F] : Set (AdeleRing (𝓞 F) F) :=
  {z | (∀ v, z.2 v ∈ v.adicCompletionIntegers F) ∧
    ∀ j, archCoord j (z.1 j) ∈ Set.Ioo (0:ℝ) 1}

def intPair (w : P) : Set (pairAt w) :=
  let o := (w.maximalIdeal.adicCompletionIntegers F : Set (fieldAt w))
  o ×ˢ o

def projBox (T : Finset P) : Set ((∀ w : T, pairAt w.val) × (V → ℝ × ℝ)) :=
  (Set.univ.pi fun w : T => intPair w.val) ×ˢ
  (Set.univ.pi fun _ : V => Set.Ioo (0:ℝ) 1 ×ˢ Set.Ioo (0:ℝ) 1)

omit [IsTotallyReal F] in
theorem box_open (T : Finset P) : IsOpen (projBox T) := by
  apply IsOpen.prod
  · apply isOpen_set_pi Set.finite_univ
    intro w _
    have he : IsOpen (w.val.maximalIdeal.adicCompletionIntegers F : Set (fieldAt w.val)) := by
      rw [integral_ball]
      exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
    exact he.prod he
  · exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo.prod isOpen_Ioo)

theorem box_preimage (T : Finset P) :
    adeleProj T ⁻¹' projBox T ∩ ((cylinder T).prod (cylinder T) : Set (A × A)) =
      stdBox F ×ˢ stdBox F := by
  ext z
  constructor
  · rintro ⟨⟨hf,hr⟩,ha,hb⟩
    have H (v : HeightOneSpectrum (𝓞 F)) :
        z.1.2 v ∈ v.adicCompletionIntegers F ∧ z.2.2 v ∈ v.adicCompletionIntegers F := by
      by_cases h : FinitePlace.mk v ∈ T
      · have hh := hf ⟨_,h⟩ (Set.mem_univ _)
        change z.1.2 (FinitePlace.mk v).maximalIdeal ∈ (FinitePlace.mk v).maximalIdeal.adicCompletionIntegers F ∧
          z.2.2 (FinitePlace.mk v).maximalIdeal ∈ (FinitePlace.mk v).maximalIdeal.adicCompletionIntegers F at hh
        exact Eq.mp (congrArg (fun u : HeightOneSpectrum (𝓞 F) =>
          z.1.2 u ∈ u.adicCompletionIntegers F ∧ z.2.2 u ∈ u.adicCompletionIntegers F)
          (FinitePlace.maximalIdeal_mk v)) hh
      exact ⟨ha v h,hb v h⟩
    exact ⟨⟨fun v => (H v).1,fun j => (hr j (Set.mem_univ _)).1⟩,
      ⟨fun v => (H v).2,fun j => (hr j (Set.mem_univ _)).2⟩⟩
  · rintro ⟨⟨ha,hx⟩,hb,hy⟩
    exact ⟨⟨fun w _ => ⟨ha w.val.maximalIdeal,hb w.val.maximalIdeal⟩,
      fun j _ => ⟨hx j,hy j⟩⟩,fun v _ => ha v,fun v _ => hb v⟩

def pairHaar (w : P) : Measure (pairAt w) :=
  (localHaar w.maximalIdeal).prod (localHaar w.maximalIdeal)

local instance pairSigma (w : P) : SigmaFinite (pairHaar w) := by
  unfold pairHaar; infer_instance
local instance pairInv (w : P) : (pairHaar w).IsAddLeftInvariant := by
  unfold pairHaar; infer_instance

def productHaar (T : Finset P) : Measure ((∀ w : T, pairAt w.val) × (V → ℝ × ℝ)) :=
  (Measure.pi (fun w : T => pairHaar w.val)).prod volume

omit [IsTotallyReal F] in
theorem box_volume (T : Finset P) : productHaar T (projBox T) = 1 := by
  have hi (w : P) : pairHaar w (intPair w) = 1 := by
    unfold pairHaar intPair
    rw [Measure.prod_prod,unit_mass,one_mul]
  unfold productHaar projBox
  rw [Measure.prod_prod,Measure.pi_pi,volume_pi,Measure.pi_pi]
  simp [hi,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo]

end QuadraticTwists.Hilbert.Hecke
