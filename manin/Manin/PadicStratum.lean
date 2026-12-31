import Manin.Stratum
import Manin.PadicDisk

/-! Lemma 6.3. Pull the stratum partition back along the orbit map.
The contact condition is tested in the disk of the first reduction. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsLocalRing Set

variable {p : ℕ} [Fact p.Prime] {X U D : Scheme.{0}}
    (s : X ⟶ Spec (.of ℤ_[p])) [IsProper s] (u : U ⟶ X)
    {T Y : Type*} (η : T → ScalarPoint s (algebraMap ℤ_[p] ℚ_[p]))

theorem padic_stratum_disjoint [Mono u] :
    Pairwise (fun a b => Disjoint (η ⁻¹' stratumFiber ℚ_[p] s u a)
      (η ⁻¹' stratumFiber ℚ_[p] s u b)) := by
  intro a b hab
  exact (stratum_disjoint ℚ_[p] s u hab).preimage η

theorem padic_stratum_contacts (i : D ⟶ X)
    (l : StratumPoint s u → T → Y × ℤ_[p])
    (h : ∀ a t, η t ∈ stratumFiber ℚ_[p] s u a →
      (η t ∈ schemeContact ℚ_[p] s u i ↔ (l a t).2 ∈ padicOrderOne p)) :
    η ⁻¹' schemeContact ℚ_[p] s u i =
      ⋃ a, padicContact (η ⁻¹' stratumFiber ℚ_[p] s u a) (l a) := by
  ext t
  rw [mem_preimage,mem_iUnion]
  constructor
  · intro ht
    obtain ⟨a,ha⟩ := (stratum_coverage ℚ_[p] s u (η t)).mp ht.1
    exact ⟨a,ha,(h a t ha).mp ht⟩
  · rintro ⟨a,ha,hz⟩
    exact (h a t ha).mpr hz

end Manin
