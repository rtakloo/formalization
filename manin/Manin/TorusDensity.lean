import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! Proposition 8.4. Approximation on a compact logarithmic window by finite
linear combinations of characters times continuous functions on the full vector space. -/

namespace Manin

open scoped ComplexConjugate

variable {L : Type*} [NormedAddCommGroup L]

noncomputable def torusModes (C : Type*) [CommGroup C] [TopologicalSpace C] (K : Set L) :
    Set (ContinuousMap (C × ↥K) ℂ) :=
  {f | ∃ (χ : C →ₜ* Circle) (g : L → ℂ), Continuous g ∧
    ∀ z, f z = (χ z.1 : ℂ) * g z.2.val}

variable {C : Type*} [CommGroup C] [TopologicalSpace C] {K : Set L}

theorem torus_modes_one : (1 : ContinuousMap (C × ↥K) ℂ) ∈ torusModes C K := by
  refine ⟨1, fun _ => 1, continuous_const, fun z => ?_⟩
  change (1 : ℂ) = ((1 : Circle) : ℂ) * 1
  rw [Circle.coe_one, mul_one]

theorem torus_modes_mul {f g : ContinuousMap (C × ↥K) ℂ}
    (hf : f ∈ torusModes C K) (hg : g ∈ torusModes C K) : f * g ∈ torusModes C K := by
  obtain ⟨χ, a, ha, hf⟩ := hf
  obtain ⟨θ, b, hb, hg⟩ := hg
  refine ⟨χ * θ, fun l => a l * b l, ha.mul hb, fun z => ?_⟩
  rw [ContinuousMap.mul_apply, hf, hg]
  exact mul_mul_mul_comm (χ z.1 : ℂ) (a z.2.val) (θ z.1 : ℂ) (b z.2.val)

theorem torus_modes_star {f : ContinuousMap (C × ↥K) ℂ} (hf : f ∈ torusModes C K) :
    star f ∈ torusModes C K := by
  obtain ⟨χ, a, ha, hf⟩ := hf
  refine ⟨χ⁻¹, fun l => conj (a l), Complex.continuous_conj.comp ha, fun z => ?_⟩
  rw [ContinuousMap.star_apply, hf, Complex.star_def, map_mul]
  exact congrArg (fun v : ℂ => v * conj (a z.2.val)) (Circle.coe_inv_eq_conj (χ z.1)).symm

theorem torus_modes_separate
    (hsep : ∀ x y : C, x ≠ y → ∃ χ : C →ₜ* Circle, χ x ≠ χ y)
    (x y : C × ↥K) (hxy : x ≠ y) : ∃ f ∈ torusModes C K, f x ≠ f y := by
  by_cases he : x.1 = y.1
  · have hne : y.2.val ≠ x.2.val :=
      fun h => hxy (Prod.ext he (Subtype.ext h.symm))
    let g : L → ℂ := fun l => (dist l x.2.val : ℂ)
    have hg : Continuous g := Complex.continuous_ofReal.comp (continuous_id.dist continuous_const)
    let f : ContinuousMap (C × ↥K) ℂ :=
      ⟨fun z => g z.2.val, hg.comp (continuous_subtype_val.comp continuous_snd)⟩
    refine ⟨f, ⟨1, g, hg, fun z => ?_⟩, ?_⟩
    · change g z.2.val = ((1 : Circle) : ℂ) * g z.2.val
      rw [Circle.coe_one, one_mul]
    · change (dist x.2.val x.2.val : ℂ) ≠ (dist y.2.val x.2.val : ℂ)
      rw [dist_self]
      exact Complex.ofReal_injective.ne (dist_ne_zero.mpr hne).symm
  obtain ⟨χ, hχ⟩ := hsep x.1 y.1 he
  have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  let f : ContinuousMap (C × ↥K) ℂ :=
    ⟨fun z => (χ z.1 : ℂ), hc.comp ((map_continuous χ).comp continuous_fst)⟩
  exact ⟨f, ⟨χ, fun _ => 1, continuous_const, fun z => (mul_one (χ z.1 : ℂ)).symm⟩,
    Circle.coe_injective.ne hχ⟩

theorem torus_modes_dense [T2Space C] [CompactSpace C] (K : Set L) [CompactSpace ↥K]
    (hsep : ∀ x y : C, x ≠ y → ∃ χ : C →ₜ* Circle, χ x ≠ χ y) :
    Dense (Submodule.span ℂ (torusModes C K) : Set (ContinuousMap (C × ↥K) ℂ)) := by
  let A : StarSubalgebra ℂ (ContinuousMap (C × ↥K) ℂ) :=
    { toSubalgebra := Algebra.adjoin ℂ (torusModes C K)
      star_mem' := by
        show Algebra.adjoin ℂ (torusModes C K) ≤ star (Algebra.adjoin ℂ (torusModes C K))
        exact Algebra.adjoin_le fun _ h => Algebra.subset_adjoin (torus_modes_star h) }
  have hspan : A.toSubalgebra.toSubmodule = Submodule.span ℂ (torusModes C K) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine Set.Subset.trans ?_ Submodule.subset_span
    intro f hf
    exact Submonoid.closure_induction (fun _ h => h) torus_modes_one
      (fun _ _ _ _ h k => torus_modes_mul h k) hf
  have hs : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨f, hf, he⟩ := torus_modes_separate hsep x y hxy
    exact ⟨_, ⟨f, Algebra.subset_adjoin hf, rfl⟩, he⟩
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← hspan]
  exact congrArg (fun B : StarSubalgebra ℂ (ContinuousMap (C × ↥K) ℂ) => B.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hs)

theorem exists_torus_mode_approximation [T2Space C] [CompactSpace C] (K : Set L) [CompactSpace ↥K]
    (hsep : ∀ x y : C, x ≠ y → ∃ χ : C →ₜ* Circle, χ x ≠ χ y)
    (F : ContinuousMap (C × ↥K) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ G ∈ Submodule.span ℂ (torusModes C K), ∀ z, ‖F z - G z‖ < ε := by
  obtain ⟨G, hd, hG⟩ := Metric.dense_iff.mp (torus_modes_dense K hsep) F ε hε
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hd
  exact ⟨G, hG, fun z => ((F-G).norm_coe_le_norm z).trans_lt hd⟩

end Manin
