import HilbertWWCylinder
import HilbertWWExceptional
import HilbertWWIndexSupport

/-! §25. The same exceptional set and costs must work for every orbit.
The spherical cover and the cylinder may vary with the determinant. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Real Finset
open scoped Classical
variable {F U : Type} [Field F] [NumberField F] [IsTotallyReal F] [MeasurableSpace U]
local notation "V" => InfinitePlace F
local notation "P" => FinitePlace F
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}
  (Y : FinitePlace F → Type) [∀ w, MeasureSpace (Y w)]

def localPacket (μ : Measure U) (n : V → ℕ) (r : Places S K → ℕ)
    (E : Finset P) (d : P → ℝ) (x : Fˣ) (u : U → ℂ) : Prop :=
  ∃ (T : Finset P) (a : ∀ w, Y w → ℂ) (s : Set U)
    (p : U → (∀ w : T, Y w.val) × (V → ℝ × ℝ)),
    MeasurableSet s ∧ MeasurePreserving p (μ.restrict s) volume ∧
    u =ᵐ[μ] s.indicator (fun z => finPacket Y T a (p z).1 * archPacket n (coords x) (p z).2) ∧
    (∀ w : P, w ∉ T → w (x:F) = 1) ∧ (∀ q : Places S K, goodPlace q ∈ T) ∧
    (∀ q, Integrable (a (goodPlace q)) ∧
      massIntegral volume (a (goodPlace q)) ≤ ((r q:ℝ)+1)*√(goodPlace q (x:F))) ∧
    (∀ w ∈ T \ univ.image (goodPlace (S:=S) (K:=K)),
      AEStronglyMeasurable (a w) volume ∧
      ∃ (l : Finset ℕ) (c : ℕ → ℝ) (g : ℕ → Y w → ℂ),
        (∀ i ∈ l, 0 ≤ c i) ∧
        (∀ i ∈ l, Integrable (g i) ∧ massIntegral volume (g i) ≤ ((i:ℝ)+1)*√(w (x:F))) ∧
        (∀ᵐ z ∂volume, ‖a w z‖ ≤ ∑ i ∈ l, c i * ‖g i z‖) ∧
        (∑ i ∈ l, c i * ((i:ℝ)+1)) ≤ if w ∈ E then d w else 1)

theorem present_local {μ : Measure U} {n : V → ℕ} {r : Places S K → ℕ}
    {E : Finset P} {d : P → ℝ} {x : Fˣ} {u : U → ℂ}
    (h : localPacket Y μ n r E d x u) :
    Presentation Y μ n r goodPlace (∏ w ∈ E, max 1 (d w)) x u := by
  obtain ⟨T,a,s,p,hs,hp,hu,ht,hq,good,bad⟩ := h
  let D := fun w => if w ∈ E then max 1 (d w) else 1
  let v := goodPlace (S:=S) (K:=K)
  have aux (w) (hw : w ∈ T \ univ.image v) :
      Integrable (a w) ∧ massIntegral volume (a w) ≤ D w * √(w (x:F)) := by
    obtain ⟨ha,l,c,g,hc,hg,hm,he⟩ := bad w hw
    obtain ⟨hi,hb⟩ := exceptional_mass l id c (w (x:F)) (a w) g ha hc hg hm
    refine ⟨hi,hb.trans (mul_le_mul_of_nonneg_right (he.trans ?_) (sqrt_nonneg _))⟩
    unfold D
    split <;> simp
  refine ⟨T,a,D,s,p,hs,hp,hu,ht,hq,?_,fun q => (good q).2,fun w hw => (aux w hw).2,?_⟩
  · intro w hw
    by_cases he : w ∈ univ.image v
    · obtain ⟨q,_,rfl⟩ := mem_image.mp he
      exact (good q).1
    exact (aux w (mem_sdiff.mpr ⟨hw,he⟩)).1
  · refine (exceptional_budget _ E D (fun w _ => ?_) (fun w _ hw => by simp [D,hw])).trans_eq ?_
    · unfold D
      split <;> positivity
    exact prod_congr rfl fun w hw => by simp [D,hw]

end QuadraticTwists.Hilbert.Hecke
