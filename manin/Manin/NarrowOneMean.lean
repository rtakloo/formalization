import Manin.NarrowOneClasses

/-! Degree-one cancellation on the original norm windows. The reduced
residue of the positive generator maps onto the actual narrow quotient. -/

namespace Manin

open Filter Topology
open scoped NumberField nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

/-- Every unit has a positive lift, even when the ring modulo q is trivial. -/
private theorem residue_surjective (hK : Module.finrank ℚ K = 1) (q : (Ideal (𝓞 K))⁰) :
    Function.Surjective (coprimeClass (Ideal.absNorm q.val) ∘ degreeOneIdealEquiv hK q) := by
  let m := Ideal.absNorm q.val
  have hm : 0 < m := Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors q)
  letI : NeZero m := ⟨hm.ne'⟩
  intro u
  let n := (u.val : ZMod m).val + m
  have he : (n : ZMod m) = u.val := by
    rw [show n = (u.val : ZMod m).val + m from rfl, Nat.cast_add,
      ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
  have hc : n.Coprime m := (ZMod.isUnit_iff_coprime n m).mp (he.symm ▸ u.isUnit)
  obtain ⟨I, hI⟩ := (degreeOneIdealEquiv hK q).surjective
    ⟨n, by unfold n; omega, hc⟩
  refine ⟨I, ?_⟩
  rw [Function.comp_apply, hI]
  apply Units.ext
  rw [coprimeClass, ZMod.coe_unitOfCoprime]
  exact he

/-- A character of narrow classes pulls back to a nontrivial character
of the residue units, with pointwise equality on every admissible ideal. -/
theorem narrowOne_pullback (hK : Module.finrank ℚ K = 1)
    {ψ : NarrowClass q →* ℂ} (hψ : ψ ≠ 1) :
    ∃ φ : (ZMod (Ideal.absNorm q.val))ˣ →* ℂ, φ ≠ 1 ∧
      ∀ I : PrimeToIdeal q, φ (coprimeClass _ (degreeOneIdealEquiv hK q I)) = ψ (narrowClass I) := by
  let c := coprimeClass (Ideal.absNorm q.val) ∘ degreeOneIdealEquiv hK q
  choose s hs using (show ∀ u, ∃ I, c I = u from residue_surjective hK q)
  have hm (I J : PrimeToIdeal q) : c (narrowMul I J) = c I * c J := by
    apply Units.ext
    simp only [c, Function.comp_apply, coprimeClass, ZMod.coe_unitOfCoprime,
      Units.val_mul, degreeOneIdealEquiv_val, narrowMul, map_mul, Nat.cast_mul]
  let e : PrimeToIdeal q := ⟨1, one_ne_zero, isCoprime_one_left⟩
  have he : c e = 1 := by
    apply Units.ext
    simp only [c, Function.comp_apply, coprimeClass, ZMod.coe_unitOfCoprime,
      degreeOneIdealEquiv_val, e, map_one, Nat.cast_one, Units.val_one]
  let f : (ZMod (Ideal.absNorm q.val))ˣ →* NarrowClass q :=
    { toFun := fun u => narrowClass (s u)
      map_one' := narrowOne_class_eq hK ((hs 1).trans he.symm)
      map_mul' := fun u v => by
        change narrowClass (s (u * v)) = narrowClass (narrowMul (s u) (s v))
        apply narrowOne_class_eq hK
        change c _ = c _
        rw [hs, hm, hs, hs] }
  have hf (I : PrimeToIdeal q) : f (c I) = narrowClass I := narrowOne_class_eq hK (hs (c I))
  refine ⟨ψ.comp f, ?_, fun I => congrArg ψ (hf I)⟩
  intro h
  apply hψ
  ext C
  obtain ⟨I, rfl⟩ := narrowClass_surjective q C
  rw [← hf I]
  exact DFunLike.congr_fun h (c I)

theorem narrowOne_character_mean (hK : Module.finrank ℚ K = 1)
    {ψ : NarrowClass q →* ℂ} (hψ : ψ ≠ 1) :
    Tendsto (fun X : ℝ => (∑ I ∈ normWindow q X, ψ (narrowClass I)) / (X : ℂ))
      atTop (𝓝 0) := by
  letI : NeZero (Ideal.absNorm q.val) := ⟨Ideal.absNorm_ne_zero_of_nonZeroDivisors q⟩
  obtain ⟨φ, hφ, he⟩ := narrowOne_pullback hK hψ
  simpa only [Function.comp_apply, he] using
    tendsto_ray_class_nontrivial (degreeOne_rayClassCount hK q) hφ

end Manin
