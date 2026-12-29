import HilbertWWTensor
import HilbertWWFiniteProduct

/-! §25. Separate arithmetic support and local measure data from
the two global conclusions. All test factors include the normalization
from (divisions). Phases of modulus one may enter the finite packet. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Real Finset Oscillation
open scoped Classical
variable {F U : Type} [Field F] [NumberField F] [IsTotallyReal F] [MeasurableSpace U]
local notation "V" => InfinitePlace F
local notation "P" => FinitePlace F

def coords (x : Fˣ) := arch IsTotallyReal.isReal (x:F)⁻¹

variable {S : Set (Ideal (𝓞 F))} {K : ℝ}
  (Y : FinitePlace F → Type) [∀ w, MeasureSpace (Y w)] [∀ w, SigmaFinite (volume : Measure (Y w))]

def finPacket (T : Finset P) (a : ∀ w, Y w → ℂ) (z : ∀ w : T, Y w.val) :=
  ∏ w : T, a w.val (z w)

def Presentation (μ : Measure U) (n : V → ℕ) (r : Places S K → ℕ)
    (v : Places S K → P) (C : ℝ) (x : Fˣ) (u : U → ℂ) : Prop :=
  ∃ (T : Finset P) (a : ∀ w, Y w → ℂ) (d : P → ℝ) (s : Set U)
    (p : U → (∀ w : T, Y w.val) × (V → ℝ × ℝ)),
    MeasurableSet s ∧ MeasurePreserving p (μ.restrict s) volume ∧
    u =ᵐ[μ] s.indicator (fun z => finPacket Y T a (p z).1 * archPacket n (coords x) (p z).2) ∧
    (∀ w : P, w ∉ T → w (x:F) = 1) ∧ (∀ q, v q ∈ T) ∧
    (∀ w ∈ T, Integrable (a w)) ∧
    (∀ q, massIntegral volume (a (v q)) ≤ ((r q:ℝ)+1)*√(v q (x:F))) ∧
    (∀ w ∈ T \ univ.image v, massIntegral volume (a w) ≤ d w * √(w (x:F))) ∧
    (∏ w ∈ T \ univ.image v, d w) ≤ C

omit [IsTotallyReal F] in
theorem fin_packet (T : Finset P) (a : ∀ w, Y w → ℂ) (hi : ∀ w ∈ T, Integrable (a w)) :
    Integrable (finPacket Y T a) ∧
    massIntegral volume (finPacket Y T a) = ∏ w ∈ T, massIntegral volume (a w) := by
  letI : ∀ w : T, SigmaFinite (volume : Measure (Y w.val)) := fun w => by infer_instance
  obtain ⟨h,_,e⟩ := tensor_integral (Y := fun w : T => Y w.val)
    (fun w => a w.val) (fun w => hi w.val w.property)
  exact ⟨h,e.trans (prod_coe_sort T (fun w => massIntegral volume (a w)))⟩

def absCost (n : V → ℕ) (A : ℝ) := A * ∏ j, archLoss (n j)

theorem cylinder_bound {μ : Measure U} (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    (r : Places S K → ℕ) (v : Places S K → P) (hv : Function.Injective v)
    {C e : ℝ} (hc : 0 ≤ C) (he : 0 < e) (x : Fˣ) (ht : ∀ j, 0 < coords x j)
    (u : U → ℂ) (H : Presentation Y μ n r v C x u) :
    let A := (C*divisorCost F e)*(Ideal.absNorm (idealIndex r):ℝ)^e
    Integrable u μ ∧
    massIntegral μ u ≤ absCost n A * ∏ j, min 1 (coords x j^(-3/2:ℝ)) ∧
    ∃ g : ℂ, (∫ z, u z ∂μ) = g * (∏ j, realFactor (n j) (1/√(coords x j))) ∧
      ‖g‖ ≤ A * ∏ j, √(coords x j) := by
  intro A
  obtain ⟨T,a,d,s,p,hs,hp,hu,hsup,hvT,hi,good,bad,cost⟩ := H
  letI : ∀ w : T, SigmaFinite (volume : Measure (Y w.val)) := fun w => by infer_instance
  obtain ⟨hf,hf'⟩ := fin_packet Y T a hi
  obtain ⟨ha,ha',hma⟩ := arch_packet n hn _ ht
  obtain ⟨h,e',m⟩ := product_cylinder hs p hp _ _ hf ha u hu
  have hmf : massIntegral volume (finPacket Y T a) ≤ A * ∏ j, √(coords x j) := by
    rw [hf']
    exact finite_product he r x T hsup ht v hv hvT (fun w => massIntegral volume (a w)) d
      (fun w _ => integral_nonneg fun _ => norm_nonneg _) good bad cost hc
  refine ⟨h,?_,∫ y, finPacket Y T a y,e'.trans (by rw [ha']),
    (norm_integral_le_integral_norm _).trans hmf⟩
  rw [m]
  refine (mul_le_mul_of_nonneg_right hmf (show 0 ≤ massIntegral volume _ from
    integral_nonneg fun _ => norm_nonneg _)).trans ?_
  rw [absCost,mul_assoc A (∏ j, √(coords x j)),mul_assoc A (∏ j, archLoss (n j))]
  apply mul_le_mul_of_nonneg_left hma
  unfold A divisorCost lossBase
  positivity

end QuadraticTwists.Hilbert.Hecke
