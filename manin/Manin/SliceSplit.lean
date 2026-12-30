import Manin.SliceAveraging
import Manin.CylinderPartition

/-! Proposition 6.1, Step 2. One-place splitting of the sampling measure
and a replacement identity for a list of operators at distinct places. -/

namespace Manin
open MeasureTheory
open scoped Classical

variable {ι E D X : Type*} {Y : ι → Type*} [MeasurableSpace D]
    {ν : Measure D} {x : D → X} {y : D → (∀ v, Y v)} {eval : E → X → ℂ}
    {A : ∀ v, Y v → E → E} {P : Finset ι → E → Prop} {Φ : E}
    {B bad : Finset ι} {φ : (∀ v, Y v) → ℂ}

/-- Local data for integration. The chart d and weight w split the measure
against arbitrary integrable functions. Only the selected coordinate may
vary in the chart. The action is prescribed on admissible vectors. -/
def SliceSplit (ν : Measure D) (x : D → X) (y : D → (∀ v, Y v))
    (eval : E → X → ℂ) (A : ∀ v, Y v → E → E) (P : Finset ι → E → Prop) (v : ι) : Prop :=
  ∃ (Z G : Type) (_ : MeasurableSpace Z) (_ : MeasurableSpace G)
    (m : Measure Z) (μv : Measure G) (d : Z → G → D) (w : Z → G → ℂ) (U : Z → Set G),
    SFinite m ∧ SFinite μv ∧
    (∀ F : D → ℂ, Integrable F ν →
      Integrable (fun p : Z × G => w p.1 p.2 * F (d p.1 p.2)) (m.prod μv) ∧
      (∫ r, F r ∂ν) = ∫ p : Z × G, w p.1 p.2 * F (d p.1 p.2) ∂m.prod μv) ∧
    (∀ z, MeasurableSet (U z)) ∧ (∀ z, μv (U z) ≠ ⊤) ∧
    (∀ z, ∀ g ∈ U z, ∀ t ∈ U z, w z g = w z t) ∧
    (∀ z g t j, j ≠ v → y (d z g) j = y (d z t) j) ∧
    ∀ S : Finset ι, v ∉ S → ∀ e, P S e → ∀ z g,
      (g ∉ U z → A v (y (d z g) v) e = e) ∧
      (g ∈ U z → eval (A v (y (d z g) v) e) (x (d z g)) =
        (μv.real (U z))⁻¹ • ∫ t in U z, eval e (x (d z t)) ∂μv)

/-- For a tail independent of coordinate v, its value and the test are
constant while averaging in v. This is independence of the complex test. -/
theorem slice_integral_cons {v : ι} {L : List ι}
    (hs : SliceSplit ν x y eval A P v)
    (hφ : DependsOn φ (↑B : Set ι)) (hv : v ∉ B) (hL : v ∉ L.toFinset)
    (hp : ∀ a, P L.toFinset (sliceProduct A L a Φ))
    (hf : Integrable (fun r => eval (sliceProduct A L (y r) Φ) (x r) * φ (y r)) ν)
    (hg : Integrable (fun r => eval (sliceProduct A (v :: L) (y r) Φ) (x r) * φ (y r)) ν) :
    (∫ r, eval (sliceProduct A L (y r) Φ) (x r) * φ (y r) ∂ν) =
      ∫ r, eval (sliceProduct A (v :: L) (y r) Φ) (x r) * φ (y r) ∂ν := by
  obtain ⟨Z,G,_,_,m,μv,d,w,U,_,_,hsplit,hm,hfin,hw,hy,ha⟩ := hs
  obtain ⟨h₁,e₁⟩ := hsplit _ hf
  obtain ⟨h₂,e₂⟩ := hsplit _ hg
  rw [e₁,e₂]
  let b (z : Z) (g : G) := sliceProduct A L (y (d z g)) Φ
  have he (z g t) : b z t = b z g :=
    sliceProduct_eq_of_local (fun j hj =>
      congrArg (A j) (hy z t g j (fun hjv => hL (hjv ▸ List.mem_toFinset.mpr hj)))) Φ
  have ht (z g t) : φ (y (d z t)) = φ (y (d z g)) :=
    hφ fun j hj => hy z t g j (fun e => hv (e ▸ hj))
  refine integral_prod_weighted_slice_replace
    (f := fun z g => eval (b z g) (x (d z g)) * φ (y (d z g)))
    (g := fun z g => eval (A v (y (d z g) v) (b z g)) (x (d z g)) * φ (y (d z g)))
    hm hfin h₁ h₂ ?_ ?_ hw
  · intro z g h
    dsimp only
    rw [(ha _ hL (b z g) (hp _) z g).1 h]
  · intro z g h
    dsimp only
    rw [(ha _ hL (b z g) (hp _) z g).2 h, smul_mul_assoc, ← integral_mul_const]
    refine congrArg (fun u : ℂ => (μv.real (U z))⁻¹ • u) ?_
    refine setIntegral_congr_fun (hm z) (fun t _ => ?_)
    rw [he z g t,ht z g t]

end Manin
