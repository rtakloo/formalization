import HilbertScalarResidual
import HilbertDiagonalPGL
import Mathlib.NumberTheory.NumberField.ProductFormula

/-! §24. The product formula excludes any nonzero rational residual
that is integral at every finite place and small at every real place. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
theorem small_at_all_places {F : Type} [Field F] [NumberField F] {x : F}
    (hf : ∀ w : FinitePlace F, w x ≤ 1)
    (ha : ∀ v : InfinitePlace F, v x < 1) : x = 0 := by
  classical
  by_contra hx
  have hp (v : InfinitePlace F) : 0 < v x := v.1.pos_iff.mpr hx
  have hr : (∏ v : InfinitePlace F, v x ^ v.mult) < 1 := by
    simpa using prod_lt_prod_of_nonempty (f:=fun v : InfinitePlace F => v x ^ v.mult)
      (g:=fun _ => 1) (fun v _ => pow_pos (hp v) _)
      (fun v _ => pow_lt_one₀ (hp v).le (ha v) InfinitePlace.mult_pos.ne') univ_nonempty
  have hi : (∏ᶠ w : FinitePlace F, w x) ≤ 1 := by
    have hs := FinitePlace.mulSupport_finite hx
    rw [finprod_eq_prod_of_mulSupport_subset _ (s:=hs.toFinset) (by simp)]
    exact prod_le_one (fun w _ => (FinitePlace.pos_iff.mpr hx).le) (fun w _ => hf w)
  have he := mul_le_mul_of_nonneg_left hi (prod_nonneg (s:=univ)
    (fun v _ => (pow_pos (hp v) v.mult).le))
  rw [prod_abs_eq_one hx,mul_one] at he
  exact not_le.mpr hr he

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem diagonal_isolation (x : LocalPGL F)
    (hf : ∀ w, finiteDiagonal F x w ∈ unitAt w)
    (hr : ∀ v i j, ‖projectiveResidual (realDiagonalPGL F x v) i j‖ < 1) : x = 1 := by
  apply residual_zero
  intro i j
  apply small_at_all_places
  · intro w
    have h := residual_integral (L:=fieldAt w) (x:=pglMap (finiteEmbedding w) x) (hf w) i j
    rw [residual_map] at h
    exact (FinitePlace.norm_embedding_eq w _).symm.le.trans h
  · intro v
    have h : ‖projectiveResidual (pglMap (realEmbedding v) x) i j‖ < 1 := hr v i j
    rw [residual_map] at h
    exact lt_of_eq_of_lt
      (InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal v) _).symm h

end QuadraticTwists.Hilbert.Hecke
