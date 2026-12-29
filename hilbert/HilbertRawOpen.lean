import HilbertMatrixScale
import HilbertProjectorPhase
import HilbertGeometricSplit
import HilbertIndexRange

/-! §25. From the unnormalized Euler product to matrixData. The full
test is already conjugated at the finite different. Coordinates below
are the unsigned open cell, before the reflection in the kernel split. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation
open scoped Classical
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "ι" => algebraMap F U
local notation "M₂" => Matrix (Fin 2) (Fin 2) U
attribute [local instance] adelicMeas adelicBorel
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}

def archPair (z : U × U) (j : V) := (archCoord j (z.1.1 j),archCoord j (z.2.1 j))

def openFinite (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F)
    (χ : ∀ w : P, pairAt w → ℂ) (x : Fˣ) (w : P) : pairAt w → ℂ :=
  if w ∈ E then fun z => χ w z * t.test w (projAt w (openRep w x z))
  else if h : ∃ q : Places S K, goodPlace q = w then
    fun z => χ w z * shellTest w x (r h.choose) z
  else fun z => χ w z * shellTest w x 0 z

def rawOpen (n : V → ℕ) (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F)
    (χ : ∀ w : P, pairAt w → ℂ) (x : Fˣ) (z : U × U) :=
  (∏ᶠ w, openFinite r E t χ x w (localPair z w)) *
    ∏ j, charOne ((archPair z j).1 + (archPair z j).2) *
      realProjector (n j) (cell (archPair z j).1 (archPair z j).2
        (arch IsTotallyReal.isReal (x:F) j))

def openDivisor (n : V → ℕ) (D ZS : ℝ) : ℂ :=
  ↑(Real.sqrt D * ZS * (∏ j, projMass (n j)) *
    Real.exp (-2*Real.pi*Fintype.card V) * Real.exp (-2*Real.pi*Fintype.card V))

set_option maxHeartbeats 1600000 in
theorem raw_to_matrix (μ : Measure U) (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F)
    (hE : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (χ : ∀ w : P, pairAt w → ℂ)
    (hχ : ∀ w, Continuous (χ w) ∧ ∀ z, ‖χ w z‖ = 1)
    (hc : ∀ w ∉ E, ∀ z, integralPair w z → χ w z = 1)
    (ψ : U → ℂ) (test : M₂ → ℂ) {D ZS : ℝ} (hd : 1 ≤ D) (hz : 1 ≤ ZS)
    (x : Fˣ)
    (raw : ∀ᵐ z ∂μ.prod μ, ψ (z.1+z.2) * test (openMatrix z.1 z.2 (ι (x:F))) =
      rawOpen n r E t χ x z)
    (nonzero : ¬ (openOrbital ψ test (openDivisor n D ZS) x =ᵐ[μ.prod μ] fun _ => 0)) :
    (∀ j, 0 < coords x j) ∧
    matrixData μ n r E t.fixed x (openOrbital ψ test (openDivisor n D ZS) x) := by
  let b := arch IsTotallyReal.isReal (x:F)
  have hb (j) : 0 < b j := by
    by_contra h
    apply nonzero
    filter_upwards [raw] with z he
    unfold openOrbital
    rw [he,rawOpen,prod_eq_zero (mem_univ j) (by
      rw [realProjector,cell_det,if_neg h,mul_zero]),mul_zero,zero_div]
  have he : coords x = fun j => (b j)⁻¹ := by
    funext j
    unfold coords arch
    exact map_inv₀ _ _
  refine ⟨by rw [he]; exact fun j => inv_pos.mpr (hb j),?_⟩
  let a := openFinite r E t χ x
  let u := fun z => (∏ᶠ w, a w (localPair z w)) * archPacket n (coords x) (archPair z)
  have hp : testPacket μ n r E t x u := by
    refine all_places_packet μ n r E t x u χ a hχ hc ?_ ?_ (Filter.Eventually.of_forall fun _ => rfl)
    · intro q
      have hw : goodPlace q ∉ E := fun h => Finset.disjoint_left.mp (good_disjoint E hE K)
        h (mem_image_of_mem _ (mem_univ q))
      have hh : ∃ j : Places S K, goodPlace j = goodPlace q := ⟨q,rfl⟩
      unfold a openFinite
      rw [if_neg hw,dif_pos hh,good_inj hh.choose_spec]
    intro w hw
    have hh : ¬ ∃ j : Places S K, goodPlace j = w :=
      fun h => hw (mem_image.mpr ⟨h.choose,mem_univ _,h.choose_spec⟩)
    unfold a openFinite
    rw [dif_neg hh]
  have ee := scale_matrix (test_packet hp) (phase_le n hd hz)
  obtain ⟨T,g,heT,hu,ht,hq,hg,hb'⟩ := ee
  refine ⟨T,g,heT,?_,ht,hq,hg,hb'⟩
  apply Filter.EventuallyEq.trans _ hu
  filter_upwards [raw] with z hw
  unfold openOrbital u
  rw [hw,he]
  exact projector_division n (fun j => le_trans (by decide) (hn j)) D ZS b hb (archPair z) _

end QuadraticTwists.Hilbert.Hecke
