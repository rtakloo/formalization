import Manin.LocalExtend
import Manin.LocalModelMass

/-! Lemma 6.2. The metric comparison on the intrinsic residue disk
suffices. The formula does not depend on how a parametrization is
extended outside the disk. -/
namespace Manin
open MeasureTheory Set
open scoped ENNReal

variable {D X : Type*} [MeasurableSpace D] [MeasurableSpace X]
    {U : Set D} {V : Set X} {σ : Measure D} {μ : Measure X}

theorem local_disk_transport (hU : MeasurableSet U) {c : D → X}
    (hc : Measurable c) (E : U → V) (he : ∀ q : U, c q = (E q : X))
    {ρ : U → ℝ≥0∞} (hρ : ∀ q, ρ q = 1)
    (hlaw : ((σ.comap (Subtype.val : U → D)).withDensity ρ).map
      (fun q => (E q : X)) = μ.restrict V) :
    (σ.restrict U).map c = μ.restrict V := by
  have h : ρ = 1 := funext hρ
  rw [h,withDensity_one] at hlaw
  rw [← map_comap_subtype_coe hU, Measure.map_map hc measurable_subtype_coe]
  exact (congrArg (fun f => (σ.comap (Subtype.val : U → D)).map f) (funext he)).trans hlaw

variable {O k Z J B : Type*} [CommRing O] [MeasurableSpace O]
    [Field k] {r : O →+* k} {π : O} {d : ℕ} {ν : Measure O}
    {z : X → Z} {a : Z → J} {w : Z → B} {e : J → B} {i : J}

noncomputable def localDiskProduct (ν : Measure O) (d : ℕ) :
    Measure ((Fin (d - 1) → O) × O) :=
  (Measure.pi fun _ => ν).prod ν

theorem local_model_disk_of_equiv
    [TopologicalSpace O] [SecondCountableTopology O] [BorelSpace O]
    [TopologicalSpace X] [BorelSpace X]
    (h₀ : MeasurableSet {x | r x = 0}) (hV : MeasurableSet {x | a (z x) = i})
    (E : ↥(localDiskDomain r d) ≃ₜ ↥{x | a (z x) = i})
    (h₂ : ∀ q, w (z (E q)) = e i ↔ π ^ 2 ∣ q.val.2)
    {ρ : ↥(localDiskDomain r d) → ℝ≥0∞} (hρ : ∀ q, ρ q = 1)
    (hlaw : (((localDiskProduct ν d).comap
        (Subtype.val : ↥(localDiskDomain r d) → _)).withDensity ρ).map
        (fun q => (E q : X)) = μ.restrict {x | a (z x) = i}) :
    LocalModelDisk ν r π d μ z a w e i := by
  have hU : MeasurableSet (localDiskDomain r d) :=
    (MeasurableSet.univ_pi fun _ => h₀).prod h₀
  have hne : (localDiskDomain r d).Nonempty :=
    ⟨(fun _ => 0,0),fun _ _ => map_zero r,map_zero r⟩
  obtain ⟨c,_,hc,_,_,_,he,_⟩ := exists_local_extension hU hV hne E
  refine ⟨c,1,hc,?_,fun _ _ => rfl,?_⟩
  · rw [withDensity_one]
    exact local_disk_transport hU hc E he hρ hlaw
  · intro q hq
    rw [show c q = (E ⟨q,hq⟩ : X) from he ⟨q,hq⟩]
    exact ⟨(E ⟨q,hq⟩).property,h₂ ⟨q,hq⟩⟩
end Manin
