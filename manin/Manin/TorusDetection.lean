import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-! Lemma 8.2. The diagram of restriction, pullback and evaluation
gives a surjection onto the characters killed by boundary pullback.
The kernel is identified with the kernel of evaluation on the torus. -/

namespace Manin

variable {B C D L M : Type*} [AddGroup B] [AddGroup C] [AddGroup D] [AddGroup L] [AddGroup M]

/-- The known positive cardinality of the source also rules out an
infinite kernel, whose natural cardinality would be zero. -/
theorem torus_range_eq_kernel [Finite B] (j : B →+ C) (r : C →+ D)
    (hjr : ∀ b, r (j b) = 0) (hj : Function.Injective j) (hcard : Nat.card B = Nat.card r.ker) :
    j.range = r.ker := by
  haveI : Finite r.ker := Nat.finite_of_card_ne_zero (by rw [← hcard]; exact Nat.card_pos.ne')
  let f : B → r.ker := fun b => ⟨j b, hjr b⟩
  have hin : Function.Injective f := fun _ _ h => hj (congrArg Subtype.val h)
  have hsur := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hin, hcard⟩).2
  apply AddSubgroup.ext
  intro c
  constructor
  · rintro ⟨b, rfl⟩
    exact hjr b
  · intro hc
    obtain ⟨b, hb⟩ := hsur ⟨c, hc⟩
    exact ⟨b, congrArg Subtype.val hb⟩

variable (j : B →+ C) (r : C →+ D) (e : C →+ L) (t : D →+ M) (u : L →+ M)
    (hjr : ∀ b, r (j b) = 0) (hs : ∀ c, t (r c) = u (e c))

/-- Evaluation on the classes extending to the compactification. -/
noncomputable def torusDetect : B →+ u.ker where
  toFun b := ⟨e (j b), by
    change u (e (j b)) = 0
    rw [← hs, hjr, map_zero]⟩
  map_zero' := by
    apply Subtype.ext
    change e (j 0) = 0
    rw [map_zero, map_zero]
  map_add' a b := by
    apply Subtype.ext
    change e (j (a + b)) = e (j a) + e (j b)
    rw [map_add, map_add]

@[simp]
theorem torusDetect_apply (b : B) : (torusDetect j r e t u hjr hs b).val = e (j b) := rfl

variable [Finite B] (hj : Function.Injective j) (hcard : Nat.card B = Nat.card r.ker)
    (ht : Function.Injective t)

include hjr hs hj hcard ht in
theorem torus_detect_lift {c : C} (hc : u (e c) = 0) : ∃ b, j b = c := by
  apply AddMonoidHom.mem_range.mp
  rw [torus_range_eq_kernel j r hjr hj hcard]
  change r c = 0
  apply ht
  rw [hs, hc, map_zero]

include hj hcard ht in
theorem torusDetect_surjective
    (hlift : ∀ (x : L) (n : ℕ), 0 < n → n • x = 0 → ∃ c, e c = x)
    (hkill : ∃ n : ℕ, 0 < n ∧ ∀ x : u.ker, n • x.val = 0) :
    Function.Surjective (torusDetect j r e t u hjr hs) := by
  obtain ⟨n, hn, hu⟩ := hkill
  intro x
  obtain ⟨c, hc⟩ := hlift x.val n hn (hu x)
  have he : u (e c) = 0 := by rw [hc]; exact x.property
  obtain ⟨b, hb⟩ := torus_detect_lift j r e t u hjr hs hj hcard ht he
  refine ⟨b, Subtype.ext ?_⟩
  rw [torusDetect_apply, hb, hc]

/-- Restriction identifies the two kernels even without the torsion
surjectivity or annihilator inputs. -/
noncomputable def torusDetectKernelEquiv : (torusDetect j r e t u hjr hs).ker ≃+ e.ker := by
  let f : (torusDetect j r e t u hjr hs).ker →+ e.ker :=
    { toFun := fun b => ⟨j b.val, by
        have hb : torusDetect j r e t u hjr hs b.val = 0 := b.property
        exact congrArg Subtype.val hb⟩
      map_zero' := Subtype.ext (map_zero j)
      map_add' := fun a b => Subtype.ext (map_add j a.val b.val) }
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    exact Subtype.ext (hj (congrArg Subtype.val h))
  · intro c
    have hc : e c.val = 0 := c.property
    have he : u (e c.val) = 0 := by rw [hc, map_zero]
    obtain ⟨b, hb⟩ := torus_detect_lift j r e t u hjr hs hj hcard ht he
    have h0 : torusDetect j r e t u hjr hs b = 0 := by
      apply Subtype.ext
      change e (j b) = 0
      rw [hb, hc]
    exact ⟨⟨b, h0⟩, Subtype.ext hb⟩

include hj hcard ht in
theorem torusDetect_kernel_card :
    Nat.card (torusDetect j r e t u hjr hs).ker = Nat.card e.ker :=
  Nat.card_congr (torusDetectKernelEquiv j r e t u hjr hs hj hcard ht).toEquiv

end Manin
