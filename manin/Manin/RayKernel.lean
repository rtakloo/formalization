import Manin.RayDiagonal

/-! Identify the kernel of the map from the modulus subgroup to
the full idèle quotient. The generated local subgroup is already
closed under multiplication and inversion. -/
namespace Manin
open NumberField IsDedekindDomain
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

noncomputable def rayAlignedGroup (q : (Ideal (𝓞 K))⁰) : Subgroup (NarrowIdele K) where
  carrier := {x | RayAligned q x}
  one_mem' := ray_aligned_one q
  mul_mem' := ray_aligned_mul
  inv_mem' := ray_aligned_inv

noncomputable def rayUnitGroup (q : (Ideal (𝓞 K))⁰) : Subgroup (NarrowIdele K) where
  carrier := {x | NarrowLocalUnits q x}
  one_mem' := ray_local_units_iff.mpr ⟨ray_aligned_one q, fun v => map_one (Valued.v : Valuation (v.adicCompletion K) _)⟩
  mul_mem' := by
    intro x y hx hy
    obtain ⟨ha,hu⟩ := ray_local_units_iff.mp hx
    obtain ⟨hb,hv⟩ := ray_local_units_iff.mp hy
    refine ray_local_units_iff.mpr ⟨ray_aligned_mul ha hb,fun v => ?_⟩
    change Valued.v (x.val.2 v * y.val.2 v) = 1
    rw [map_mul,hu,hv,mul_one]
  inv_mem' := by
    intro x hx
    obtain ⟨ha,hu⟩ := ray_local_units_iff.mp hx
    refine ray_local_units_iff.mpr ⟨ray_aligned_inv ha,fun v => ?_⟩
    have he : x.val.2 v * x.inv.2 v = 1 :=
      congrArg (fun z : AdeleRing (𝓞 K) K => z.2 v) x.val_inv
    change Valued.v (x.inv.2 v) = 1
    calc
      Valued.v (x.inv.2 v) = Valued.v (x.val.2 v) * Valued.v (x.inv.2 v) := by rw [hu v,one_mul]
      _ = 1 := by rw [← map_mul,he,map_one]

theorem ray_unit_closure (q : (Ideal (𝓞 K))⁰) :
    Subgroup.closure {x | NarrowLocalUnits q x} = rayUnitGroup q :=
  le_antisymm ((Subgroup.closure_le _).mpr fun _ hx => hx)
    (fun _ hx => Subgroup.subset_closure hx)

theorem ray_kernel_iff {x : NarrowIdele K} (hx : RayAligned q x) :
    x ∈ narrowKernel q ↔
      ∃ a : Kˣ, NarrowLocal q a ∧ ∃ z, NarrowLocalUnits q z ∧ narrowDiagonal K a * z = x := by
  rw [narrowKernel,ray_unit_closure,Subgroup.mem_sup]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,z,hz,rfl⟩
    have h := ray_aligned_mul hx (ray_aligned_inv (ray_local_units_iff.mp hz).1)
    rw [mul_inv_cancel_right] at h
    exact ⟨a,(ray_diagonal_iff a).mp h,z,hz,rfl⟩
  · rintro ⟨a,_,z,hz,rfl⟩
    exact ⟨_,⟨a,rfl⟩,z,hz,rfl⟩

end Manin
