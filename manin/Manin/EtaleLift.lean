import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-! Lemma 6.2. Formal smoothness lifts residue points over an adically
complete base. Each step is across a square-zero kernel. -/
namespace Manin
universe u
variable {R A O : Type u} [CommRing R] [CommRing A] [CommRing O]
  [Algebra R A] [Algebra R O] (I : Ideal O)

theorem formally_smooth_step [Algebra.FormallySmooth R A] (n : ℕ)
    (g : A →ₐ[R] O ⧸ I ^ (n + 1)) :
    ∃ f : A →ₐ[R] O ⧸ I ^ (n + 2), ∀ x,
      Ideal.Quotient.factorPowSucc I (n + 1) (f x) = g x := by
  let q : (O ⧸ I ^ (n + 2)) →ₐ[R] O ⧸ I ^ (n + 1) :=
    { Ideal.Quotient.factorPowSucc I (n + 1) with commutes' := fun _ => rfl }
  have hq : Function.Surjective q :=
    Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))
  have hk : IsNilpotent (RingHom.ker q.toRingHom) := by
    change IsNilpotent (RingHom.ker (Ideal.Quotient.factorPowSucc I (n + 1)))
    unfold Ideal.Quotient.factorPowSucc Ideal.Quotient.factorPow
    rw [Ideal.Quotient.factor_ker]
    refine ⟨2, ?_⟩
    rw [← Ideal.map_pow, ← pow_mul]
    exact Ideal.map_mk_eq_bot_of_le (Ideal.pow_le_pow_right (by omega))
  exact ⟨_, Algebra.FormallySmooth.liftOfSurjective_apply g q hq hk⟩

theorem adic_successive_limit [IsPrecomplete I O] (b : ∀ n : ℕ, O ⧸ I ^ (n + 1))
    (hb : ∀ n, Ideal.Quotient.factorPowSucc I (n + 1) (b (n + 1)) = b n) :
    ∃ y : O, ∀ n, Ideal.Quotient.mk (I ^ (n + 1)) y = b n := by
  choose a ha using fun n => Ideal.Quotient.mk_surjective (b n)
  have hstep (n : ℕ) : a n - a (n + 1) ∈ I ^ (n + 1) := by
    apply Ideal.Quotient.eq.mp
    rw [ha, ← hb n, ← ha (n + 1)]
    rfl
  have hc : ∀ {m n : ℕ}, m ≤ n → a m ≡ a n [SMOD I ^ m • (⊤ : Submodule O O)] := by
    intro m n h
    rw [SModEq.sub_mem, Algebra.id.smul_eq_mul, Ideal.mul_top]
    induction h with
    | refl => rw [sub_self]; exact (I ^ m).zero_mem
    | @step n h ih =>
      rw [← sub_add_sub_cancel (a m) (a n)]
      exact (I ^ m).add_mem ih (Ideal.pow_le_pow_right (Nat.le.step h) (hstep n))
  obtain ⟨y,hy⟩ := IsPrecomplete.prec (I := I) inferInstance hc
  refine ⟨y, fun n => ?_⟩
  have h := hy (n + 1)
  rw [SModEq.sub_mem, Algebra.id.smul_eq_mul, Ideal.mul_top] at h
  rw [← ha n]
  symm
  apply Ideal.Quotient.eq.mpr
  rw [← sub_add_sub_cancel (a n) (a (n + 1))]
  exact (I ^ (n + 1)).add_mem (hstep n) h

theorem adic_successive_ext [IsHausdorff I O] {x y : O}
    (h : ∀ n : ℕ, Ideal.Quotient.mk (I ^ (n + 1)) x =
      Ideal.Quotient.mk (I ^ (n + 1)) y) : x = y := by
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  intro n
  rw [SModEq.sub_mem, Algebra.id.smul_eq_mul, Ideal.mul_top]
  exact Ideal.pow_le_pow_right (Nat.le_succ n) (Ideal.Quotient.eq.mp (h n))

theorem adic_compatible_algebra_lift [IsAdicComplete I O]
    (g : ∀ n : ℕ, A →ₐ[R] O ⧸ I ^ (n + 1))
    (hg : ∀ n x, Ideal.Quotient.factorPowSucc I (n + 1) (g (n + 1) x) = g n x) :
    ∃ f : A →ₐ[R] O, ∀ n x, Ideal.Quotient.mk (I ^ (n + 1)) (f x) = g n x := by
  choose f hf using fun x => adic_successive_limit I (fun n => g n x) (fun n => hg n x)
  refine ⟨{ toFun := f
            map_one' := ?_
            map_zero' := ?_
            map_add' := ?_
            map_mul' := ?_
            commutes' := ?_ }, fun n x => hf x n⟩
  all_goals
    intros
    apply adic_successive_ext I
    intro n
    simp only [hf, map_one, map_zero, map_add, map_mul, AlgHom.commutes]
  rfl

theorem formally_smooth_adic_lift [Algebra.FormallySmooth R A] [IsAdicComplete I O]
    (g : A →ₐ[R] O ⧸ I) :
    ∃ f : A →ₐ[R] O, (Ideal.Quotient.mkₐ R I).comp f = g := by
  let liftable (J : Ideal O) : Prop := ∀ g₀ : A →ₐ[R] O ⧸ J,
    ∃ f : A →ₐ[R] O, (Ideal.Quotient.mkₐ R J).comp f = g₀
  suffices hh : liftable (I ^ (0 + 1)) by
    rw [show I ^ (0 + 1) = I from pow_one I] at hh
    exact hh g
  intro g₀
  let F : ∀ n : ℕ, A →ₐ[R] O ⧸ I ^ (n + 1) :=
    Nat.rec (motive := fun n => A →ₐ[R] O ⧸ I ^ (n + 1)) g₀
      (fun n f => (formally_smooth_step I n f).choose)
  have hF (n : ℕ) (x : A) :
      Ideal.Quotient.factorPowSucc I (n + 1) (F (n + 1) x) = F n x :=
    (formally_smooth_step I n (F n)).choose_spec x
  obtain ⟨f,hf⟩ := adic_compatible_algebra_lift I F hF
  exact ⟨f, AlgHom.ext (hf 0)⟩

end Manin
