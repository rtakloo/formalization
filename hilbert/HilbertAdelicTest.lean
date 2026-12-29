import HilbertWeightedHaar
import HilbertWWLocalPacket

/-! Spherical majorants on the actual local planes. Only a determinant
and pointwise matrix support are used, before integration. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Real Finset
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
attribute [local instance] localMeas localBorel localProper hHaar pairSigma pairInv

def sphericalLift (w : P) (x : Fˣ) (r : ℕ) (a : pairAt w → ℂ) : Prop :=
  let v := w.maximalIdeal
  let q := (Ideal.absNorm v.asIdeal:ℝ)
  let b := FinitePlace.embedding v (x:F)
  let ι := algebraMap (v.adicCompletionIntegers F) (fieldAt w)
  ∃ (p : v.adicCompletionIntegers F) (j : ℕ) (f : pairAt w → ℂ) (α : ℂ),
    Valued.v (ι p) = Multiplicative.ofAdd (-1:ℤ) ∧
    ‖ι (p^j)‖^2 * ‖b‖ = q^(-(r:ℝ)) ∧
    AEStronglyMeasurable f (pairHaar w) ∧ (∀ z, ‖f z‖ ≤ 1) ∧
    (∀ z, f z ≠ 0 → ∀ i l, ι (p^j) * cell z.1 z.2 b i l ∈ v.adicCompletionIntegers F) ∧
    ‖α‖ = q^(-(r:ℝ)/2) ∧ a = fun z => α * f z

theorem lift_mass (w : P) (x : Fˣ) (r : ℕ) (a : pairAt w → ℂ)
    (h : sphericalLift w x r a) (c : P → ℝ≥0∞) (hc : c w ≤ 1) :
    Integrable a (scaledPlane c w) ∧
    massIntegral (scaledPlane c w) a ≤ ((r:ℝ)+1)*√(w (x:F)) := by
  obtain ⟨p,j,f,α,hp,hd,hf,hb,hs,hα,rfl⟩ := h
  obtain ⟨hi,hm⟩ := completed_orbital w.maximalIdeal p hp r j _ hd f hf hb hs α hα
  rw [FinitePlace.norm_embedding_eq] at hm
  have hu := mul_le_one₀ hc (zero_le _) hc
  have ht := (hu.trans_lt ENNReal.one_lt_top).ne
  refine ⟨hi.smul_measure ht,le_trans ?_ hm⟩
  unfold massIntegral scaledPlane
  rw [integral_smul_measure,smul_eq_mul]
  exact mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _)
    (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hu)

theorem lift_det (w : P) (x : Fˣ) (r : ℕ) (a : pairAt w → ℂ)
    (h : sphericalLift w x r a) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ d^2 * w (x:F) =
      (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^(-(r:ℝ)) := by
  obtain ⟨p,j,f,α,hp,hd,_⟩ := h
  rw [FinitePlace.norm_embedding_eq] at hd
  exact ⟨_,norm_nonneg _,(completion_le w.maximalIdeal _).mpr
    ((completion_integers w.maximalIdeal).map_le_one (p^j)),hd⟩

def planeSpace (c : P → ℝ≥0∞) (w : P) : MeasureSpace (pairAt w) :=
  { toMeasurableSpace := inferInstance, volume := scaledPlane c w }

end QuadraticTwists.Hilbert.Hecke
