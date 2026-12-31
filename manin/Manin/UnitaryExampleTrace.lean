import Manin.UnitaryExampleChart
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Galois.Basic

/-! Example 9.4. The nonidentity automorphism of a quadratic extension
gives the trace-zero central coordinate. The trace pairing identifies the
dual of the abelianization with the quadratic field itself. -/
namespace Manin

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

theorem unitary_example_trace_pairing [FiniteDimensional F K] [Algebra.IsSeparable F K]
    (f : K →ₗ[F] F) : ∃! c : K, ∀ x, f x = Algebra.trace F K (c*x) := by
  let E := (Algebra.traceForm F K).toDual (traceForm_nondegenerate F K)
  have h (c x : K) : E c x = Algebra.trace F K (c*x) := rfl
  refine ⟨E.symm f,fun x => ?_,fun c hc => ?_⟩
  · rw [← h,E.apply_symm_apply]
  · apply E.injective
    rw [E.apply_symm_apply]
    exact LinearMap.ext fun x => (h c x).trans (hc x).symm

variable [Algebra.IsQuadraticExtension F K] [CharZero F] (σ : K ≃ₐ[F] K) (hσ : σ ≠ 1)

include hσ

theorem unitary_example_trace_sum (x : K) :
    algebraMap F K (Algebra.trace F K x) = x + σ x := by
  classical
  have hu : ({1,σ} : Finset (K ≃ₐ[F] K)) = Finset.univ := by
    apply (Finset.card_eq_iff_eq_univ _).mp
    rw [IsGalois.card_aut_eq_finrank,Algebra.IsQuadraticExtension.finrank_eq_two]
    simp [Ne.symm hσ]
  rw [trace_eq_sum_automorphisms,← hu,Finset.sum_insert (by simpa using Ne.symm hσ),
    Finset.sum_singleton,AlgEquiv.one_apply]

theorem unitary_example_involution : Function.Involutive σ.toRingEquiv := by
  intro x
  have ht := unitary_example_trace_sum σ hσ x
  have he := congrArg σ ht
  rw [σ.commutes,ht,map_add,add_comm x] at he
  exact add_left_cancel he.symm

theorem unitary_example_trace_zero (u : K) :
    Algebra.trace F K u = 0 ↔ σ u = -u := by
  rw [← (algebraMap F K).injective.eq_iff,map_zero,unitary_example_trace_sum σ hσ,
    add_comm,← eq_neg_iff_add_eq_zero]

theorem unitary_example_trace_chart [CharZero K] (x r t : K) :
    UnitaryExampleSpecial σ.toRingEquiv !![1,x,r;0,1,t;0,0,1] ↔
    ∃! u, Algebra.trace F K u = 0 ∧
      !![1,x,r;0,1,t;0,0,1] = unitaryExampleExp σ.toRingEquiv x u := by
  simpa only [unitary_example_trace_zero σ hσ] using
    unitary_example_coordinates σ.toRingEquiv (unitary_example_involution σ hσ) x r t

theorem unitary_example_trace_classify
    (f : (K × ↥(LinearMap.ker (Algebra.trace F K))) →ₗ[F] F) (hf : f ≠ 0)
    (hbr : ∀ (x y : K) (u : LinearMap.ker (Algebra.trace F K)),
      u.val = y * σ x - x * σ y → f (0,u) = 0) :
    ∃! c : K, c ≠ 0 ∧ ∀ p, f p = Algebra.trace F K (c*p.1) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let l := f.comp (LinearMap.inl F K ↥(LinearMap.ker (Algebra.trace F K)))
  have hz (u : LinearMap.ker (Algebra.trace F K)) : f (0,u) = 0 := by
    obtain ⟨x,y,h⟩ := (unitary_example_bracket_range σ.toRingEquiv
      (unitary_example_involution σ hσ) u.val).mpr
      ((unitary_example_trace_zero σ hσ u.val).mp u.property)
    exact hbr x y u h.symm
  obtain ⟨c,hc,hu⟩ := unitary_example_trace_pairing l
  have he (p : K × ↥(LinearMap.ker (Algebra.trace F K))) :
      f p = Algebra.trace F K (c*p.1) := by
    obtain ⟨x,u⟩ := p
    calc
      f (x,u) = f ((x,0) + (0,u)) := by simp
      _ = f (x,0) := by rw [map_add,hz,add_zero]
      _ = _ := hc x
  refine ⟨c,⟨?_,he⟩,fun d hd => hu d (fun x => hd.2 (x,0))⟩
  intro h
  apply hf
  exact LinearMap.ext fun p => by rw [he,h,zero_mul,map_zero,LinearMap.zero_apply]

end Manin
