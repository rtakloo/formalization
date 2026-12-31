import Manin.UnitaryExampleTrace
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-! Example 9.4. Splitting the abelianization and its trace pairing over an
extension containing a chosen copy of the quadratic field. -/
namespace Manin

open scoped TensorProduct

variable {F K L : Type*} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]

noncomputable def unitaryExampleSplitMap (σ : K ≃ₐ[F] K) (e : K →ₐ[F] L) :
    (L ⊗[F] K) →ₐ[L] L × L :=
  (Algebra.TensorProduct.lift (AlgHom.id L L) e (fun _ _ => Commute.all _ _)).prod
    (Algebra.TensorProduct.lift (AlgHom.id L L) (e.comp σ.toAlgHom)
      (fun _ _ => Commute.all _ _))

theorem unitary_example_split_map_tmul (σ : K ≃ₐ[F] K) (e : K →ₐ[F] L) (a : L) (x : K) :
    unitaryExampleSplitMap σ e (a ⊗ₜ[F] x) = (a * e x, a * e (σ x)) := rfl

theorem unitary_example_split_surjective (σ : K ≃ₐ[F] K) (hσ : σ ≠ 1) (e : K →ₐ[F] L) :
    Function.Surjective (unitaryExampleSplitMap σ e) := by
  obtain ⟨x,hx⟩ := DFunLike.exists_ne hσ
  change σ x ≠ x at hx
  have hn : e x - e (σ x) ≠ 0 := sub_ne_zero.mpr (e.injective.ne hx.symm)
  rintro ⟨u,v⟩
  let b := (u - v) / (e x - e (σ x))
  have hb : b * (e x - e (σ x)) = u - v := div_mul_cancel₀ _ hn
  refine ⟨((v - b * e (σ x)) ⊗ₜ[F] (1 : K)) + (b ⊗ₜ[F] x), ?_⟩
  rw [map_add,unitary_example_split_map_tmul,unitary_example_split_map_tmul]
  simp only [map_one,mul_one]
  apply Prod.ext
  · change v - b * e (σ x) + b * e x = u
    calc
      _ = v + b * (e x - e (σ x)) := by ring
      _ = u := by rw [hb]; ring
  · change v - b * e (σ x) + b * e (σ x) = v
    ring

variable [Algebra.IsQuadraticExtension F K]

noncomputable def unitaryExampleSplit (σ : K ≃ₐ[F] K) (hσ : σ ≠ 1) (e : K →ₐ[F] L) :
    (L ⊗[F] K) ≃ₐ[L] L × L := by
  have hd : Module.finrank L (L ⊗[F] K) = Module.finrank L (L × L) := by
    rw [Module.finrank_baseChange,Algebra.IsQuadraticExtension.finrank_eq_two,
      Module.finrank_prod,Module.finrank_self]
  have hs := unitary_example_split_surjective σ hσ e
  exact AlgEquiv.ofBijective (unitaryExampleSplitMap σ e)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
      (f := (unitaryExampleSplitMap σ e).toLinearMap)).mpr hs,hs⟩

theorem unitary_example_split_tmul (σ : K ≃ₐ[F] K) (hσ : σ ≠ 1) (e : K →ₐ[F] L)
    (a : L) (x : K) :
    unitaryExampleSplit σ hσ e (a ⊗ₜ[F] x) = (a * e x, a * e (σ x)) := rfl

variable [CharZero F]

theorem unitary_example_split_trace (σ : K ≃ₐ[F] K) (hσ : σ ≠ 1) (e : K →ₐ[F] L)
    (c x : K) :
    algebraMap F L (Algebra.trace F K (c*x)) = e c * e x + e (σ c) * e (σ x) := by
  rw [← e.commutes,unitary_example_trace_sum σ hσ]
  simp only [map_add,map_mul]

variable (F L) in
noncomputable def unitaryExampleTraceBaseChange (c : K) : (L ⊗[F] K) →ₗ[L] L :=
  (Algebra.TensorProduct.rid F L L).toLinearEquiv.toLinearMap.comp
    (((Algebra.trace F K).comp (LinearMap.mul F K c)).baseChange L)

theorem unitary_example_split_form (σ : K ≃ₐ[F] K) (hσ : σ ≠ 1) (e : K →ₐ[F] L)
    (c : K) (z : L ⊗[F] K) :
    unitaryExampleTraceBaseChange F L c z =
      e c * (unitaryExampleSplit σ hσ e z).1 + e (σ c) * (unitaryExampleSplit σ hσ e z).2 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    rw [unitary_example_split_tmul]
    change (Algebra.trace F K (c*x)) • a = e c * (a * e x) + e (σ c) * (a * e (σ x))
    rw [Algebra.smul_def,unitary_example_split_trace σ hσ e]
    ring
  | add z w hz hw =>
    simp only [map_add,Prod.fst_add,Prod.snd_add,hz,hw]
    ring

theorem unitary_example_split_coefficients (σ : K ≃ₐ[F] K) (hσ : σ ≠ 1) (e : K →ₐ[F] L)
    {c : K} (hc : c ≠ 0) :
    e c ≠ 0 ∧ e (σ c) ≠ 0 ∧ ∀ x y : L,
      unitaryExampleTraceBaseChange F L c ((unitaryExampleSplit σ hσ e).symm (x,y)) =
        e c * x + e (σ c) * y := by
  refine ⟨(map_ne_zero_iff e e.injective).mpr hc,
    (map_ne_zero_iff e e.injective).mpr ((map_ne_zero_iff σ σ.injective).mpr hc),?_⟩
  intro x y
  rw [unitary_example_split_form σ hσ e,AlgEquiv.apply_symm_apply]

end Manin
