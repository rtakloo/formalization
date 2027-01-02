import Mathlib.Data.ZMod.Basic
import Mathlib.RepresentationTheory.GroupCohomology.LowDegree

/-! Remark 39.2 (v1 lines 9098–9107). First cohomology of the sign lattice
for the quadratic quotient. The geometric Picard identification and the
comparison with continuous Galois cohomology are separate inputs. -/

namespace Manin

open groupCohomology

variable {G : Type} [Group G] (A : Rep ℤ G) (s : G) (hs : s ≠ 1)
    (hG : ∀ g : G, g = 1 ∨ g = s) (e : A ≃ₗ[ℤ] ℤ) (he : ∀ m : A, e (A.ρ s m) = -e m)

include hs hG he in
private lemma sign_cocycle_exists_aux (n : ℤ) :
    ∃ c : oneCocycles A, e (c s) = n := by
  classical
  have hss : s * s = 1 := by
    rcases hG (s * s) with h | h
    · exact h
    · exact (hs (mul_left_cancel (h.trans (mul_one s).symm))).elim
  let f : G → A := fun g ↦ if g = 1 then 0 else e.symm n
  have hf : f ∈ oneCocycles A := by
    apply (mem_oneCocycles_iff _).mpr
    intro g h
    rcases hG g with rfl | rfl
    · simp only [one_mul, map_one, Module.End.one_apply, f, if_true, add_zero]
    rcases hG h with rfl | rfl
    · simp only [mul_one, f, if_true, map_zero, zero_add]
    · apply e.injective
      simp [hss, f, hs, he]
  exact ⟨⟨f, hf⟩, by simp [f, hs]⟩

include hG he in
private lemma sign_coboundary_iff_aux (c : oneCocycles A) :
    H1π A c = 0 ↔ (e (c s) : ZMod 2) = 0 := by
  rw [H1π_eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat]
  constructor
  · rintro ⟨m, hm⟩
    have h := congrFun hm s
    change A.ρ s m - m = c s at h
    rw [← h, map_sub, he]
    exact ⟨-e m, by omega⟩
  · rintro ⟨k, hk⟩
    -- The coboundary has coordinate −2e(m) at s.
    refine ⟨e.symm (-k), ?_⟩
    funext g
    rcases hG g with rfl | rfl
    · simp only [dZero_apply, map_one, Module.End.one_apply, sub_self, oneCocycles_map_one]
    · apply e.injective
      rw [dZero_apply, map_sub, he, e.apply_symm_apply, hk]
      omega

include hs hG he in
/-- Evaluating at the nonidentity element modulo two identifies the first
cohomology of a rank-one sign lattice with `ZMod 2`. -/
theorem unitary_sign_lattice_h1 :
    ∃ φ : H1 A ≃+ ZMod 2, ∀ c : oneCocycles A, φ (H1π A c) = (e (c s) : ZMod 2) := by
  let p : oneCocycles A →+ H1 A := AddMonoidHom.mk' (H1π A) (map_add (H1π A).hom)
  let ev : oneCocycles A →+ ZMod 2 := AddMonoidHom.mk' (fun c ↦ (e (c s) : ZMod 2))
    (fun c d ↦ by
      change (e (c s + d s) : ZMod 2) = _
      rw [map_add, Int.cast_add])
  have hp : Function.Surjective p := (ModuleCat.epi_iff_surjective (H1π A)).mp inferInstance
  have hker (c : oneCocycles A) : p c = 0 ↔ ev c = 0 :=
    sign_coboundary_iff_aux A s hG e he c
  have hle : p.ker ≤ ev.ker := fun c ↦ (hker c).mp
  let d := p.liftOfSurjective hp ⟨ev, hle⟩
  have hd (c : oneCocycles A) : d (p c) = ev c :=
    p.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hp) ⟨ev, hle⟩ c
  have hi : Function.Injective d := by
    apply (injective_iff_map_eq_zero d).mpr
    intro x hx
    obtain ⟨c, rfl⟩ := hp x
    exact (hker c).mpr ((hd c).symm.trans hx)
  have hsurj : Function.Surjective d := by
    intro z
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
    obtain ⟨c, hc⟩ := sign_cocycle_exists_aux A s hs hG e he n
    exact ⟨p c, (hd c).trans (congrArg (fun m : ℤ ↦ (m : ZMod 2)) hc)⟩
  exact ⟨AddEquiv.ofBijective d ⟨hi, hsurj⟩, hd⟩

end Manin
