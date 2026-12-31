import Manin.LocalGluing
import Manin.LocalDiskTransport

/-! Lemma 6.2. Assemble the individual geometric fibers without
postulating a separate ambient reduction or ambient parametrization. -/
namespace Manin
open MeasureTheory Set
open scoped ENNReal

variable {X J : Type*} [TopologicalSpace X] {V : J → Set X} {Z : J → Type*}
    {z : ∀ i, ↥(V i) → Z i} {f : X → Option (Σ i, Z i)}

def localExceptional (bad : ∀ i, Z i → Prop) (s : Option (Σ i, Z i)) : Prop :=
  s.elim False fun t => bad t.1 t.2

def localContacts (V : J → Set X) (z : ∀ i, ↥(V i) → Z i) (bad : ∀ i, Z i → Prop) :
    Set X := {x | ∃ i, ∃ h : x ∈ V i, ¬ bad i (z i ⟨x,h⟩)}

noncomputable def localTags (J : Type*) [Fintype J] : Finset (Option J) :=
  Finset.univ.map ⟨some,Option.some_injective J⟩

omit [TopologicalSpace X] in
theorem local_contacts_eq [Fintype J]
    (hmem : ∀ i (x : V i), f x = some ⟨i, z i x⟩)
    (hout : ∀ x, f x = none ↔ ∀ i, x ∉ V i) (bad : ∀ i, Z i → Prop) :
    localContacts V z bad =
      contactTube f (Option.map Sigma.fst) (localExceptional bad) (fun _ => True) (localTags J) := by
  ext x
  constructor
  · rintro ⟨i,hx,hn⟩
    have h : f x = some ⟨i,z i ⟨x,hx⟩⟩ := hmem i ⟨x,hx⟩
    refine ⟨?_,?_⟩
    · rw [h]
      exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    · rw [h]
      exact fun he => hn (he.mpr trivial)
  · rintro ⟨ht,hn⟩
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp ht
    have hx := (local_gluing_tag hmem hout i x).mp hi.symm
    have h : f x = some ⟨i,z i ⟨x,hx⟩⟩ := hmem i ⟨x,hx⟩
    refine ⟨i,hx,fun hb => hn ?_⟩
    rw [h]
    exact eq_true hb

variable {O k : Type*} [CommRing O] [MeasurableSpace O] [Field k]
    [TopologicalSpace O] [SecondCountableTopology O] [BorelSpace O]
    [MeasurableSpace X] [BorelSpace X]
    {r : O →+* k} {π : O} {d : ℕ} {ν : Measure O} {μ : Measure X}

theorem local_disk_of_tag (h₀ : MeasurableSet {x | r x = 0})
    (hmem : ∀ i (x : V i), f x = some ⟨i, z i x⟩)
    (hout : ∀ x, f x = none ↔ ∀ i, x ∉ V i)
    (bad : ∀ i, Z i → Prop) (i : J) (hV : MeasurableSet (V i))
    (E : ↥(localDiskDomain r d) ≃ₜ ↥(V i))
    (h₂ : ∀ q, bad i (z i (E q)) ↔ π ^ 2 ∣ q.val.2)
    {ρ : ↥(localDiskDomain r d) → ℝ≥0∞} (hρ : ∀ q, ρ q = 1)
    (hlaw : (((localDiskProduct ν d).comap
        (Subtype.val : ↥(localDiskDomain r d) → _)).withDensity ρ).map
        (fun q => (E q : X)) = μ.restrict (V i)) :
    LocalModelDisk ν r π d μ f (Option.map Sigma.fst) (localExceptional bad)
      (fun _ => True) (some i) := by
  have hv : {x | (f x).map Sigma.fst = some i} = V i := Set.ext (local_gluing_tag hmem hout i)
  let E' := E.trans (Homeomorph.setCongr hv.symm)
  refine local_model_disk_of_equiv h₀ (hv.symm ▸ hV) E' ?_ hρ ?_
  · intro q
    change localExceptional bad (f (E q)) = True ↔ _
    rw [hmem]
    exact ⟨fun he => (h₂ q).mp (he.mpr trivial),fun hq => eq_true ((h₂ q).mpr hq)⟩
  · exact hlaw.trans (congrArg (fun s => μ.restrict s) hv.symm)

end Manin
