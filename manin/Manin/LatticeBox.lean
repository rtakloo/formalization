import Manin.NormWindows
import Mathlib.NumberTheory.NumberField.Embeddings
import Mathlib.Tactic.Linarith

/-! §6. A translated box in the integral lattice gives many distinct
principal ideals, by comparing the norms of points and differences. -/

namespace Manin

open scoped NumberField nonZeroDivisors

variable {E : Type*} [Field E] [NumberField E]

noncomputable def latticeEmbedding (σ : E →ₐ[ℚ] ℂ) : 𝓞 E →+* ℂ :=
  σ.toRingHom.comp (algebraMap (𝓞 E) E)

theorem lattice_span_norm (x : 𝓞 E) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) = ∏ σ : E →ₐ[ℚ] ℂ, ‖latticeEmbedding σ x‖ := by
  rw [Ideal.absNorm_span_singleton, Int.cast_natAbs]
  change _ = ∏ σ : E →ₐ[ℚ] ℂ, ‖σ (x : E)‖
  rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings, ← Algebra.coe_norm_int, map_intCast,
    Complex.norm_intCast, Int.cast_abs]

theorem lattice_span_bounds (x : 𝓞 E) {l r : ℝ} (hl : 0 ≤ l)
    (h : ∀ σ : E →ₐ[ℚ] ℂ, l ≤ ‖latticeEmbedding σ x‖ ∧ ‖latticeEmbedding σ x‖ ≤ r) :
    l ^ Module.finrank ℚ E ≤ (Ideal.absNorm (Ideal.span {x}) : ℝ) ∧
      (Ideal.absNorm (Ideal.span {x}) : ℝ) ≤ r ^ Module.finrank ℚ E := by
  rw [lattice_span_norm]
  have hc (a : ℝ) : (∏ _ : E →ₐ[ℚ] ℂ, a) = a ^ Module.finrank ℚ E := by
    rw [Finset.prod_const, Finset.card_univ, AlgHom.card]
  rw [← hc l, ← hc r]
  exact ⟨Finset.prod_le_prod (fun _ _ => hl) (fun σ _ => (h σ).1),
    Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun σ _ => (h σ).2)⟩

variable {ι : Type*} [Fintype ι]

theorem lattice_vector_bound (b : Basis ι ℤ (𝓞 E)) {m : ℕ} (a : ι → Fin m)
    (σ : E →ₐ[ℚ] ℂ) :
    ‖latticeEmbedding σ (b.equivFun.symm (fun i => ((a i).val : ℤ)))‖ ≤
      (∑ i, ‖latticeEmbedding σ (b i)‖) * m := by
  rw [Basis.equivFun_symm_apply, map_sum, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [zsmul_eq_mul, map_mul, map_intCast, norm_mul, Complex.norm_intCast, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (a i).isLt.le) (norm_nonneg _)

theorem lattice_same_span {x y : 𝓞 E} (he : Ideal.span {x} = Ideal.span {y})
    (hlt : (Ideal.absNorm (Ideal.span {x - y}) : ℝ) < Ideal.absNorm (Ideal.span {x})) :
    x = y := by
  by_contra hxy
  have hn : Ideal.span {x - y} ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp (sub_ne_zero.mpr hxy)
  have hm : x - y ∈ Ideal.span {x} := by
    apply Ideal.sub_mem _ (Ideal.subset_span (Set.mem_singleton x))
    rw [he]
    exact Ideal.subset_span (Set.mem_singleton y)
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hm)
  have hp := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hn)
  exact not_le_of_gt hlt (by exact_mod_cast Nat.le_of_dvd hp hd)

/-- Translate by 4r. Points have norm at least (3r)^n whereas every
difference has norm at most (2r)^n. -/
theorem lattice_count_in_ball {r : ℕ} (hr : 0 < r) (v : ι → 𝓞 E)
    (hi : Function.Injective v)
    (hb : ∀ i, ∀ σ : E →ₐ[ℚ] ℂ, ‖latticeEmbedding σ (v i)‖ ≤ r) :
    Fintype.card ι ≤ (normWindow (1 : (Ideal (𝓞 E))⁰)
      ((5 * (r : ℝ)) ^ Module.finrank ℚ E)).card := by
  let c := ((4 * r : ℕ) : 𝓞 E)
  let x := fun i => c + v i
  have hp : 0 < (r : ℝ) := by exact_mod_cast hr
  have hp' : 0 < 3 * (r : ℝ) := by linarith
  have he (i : ι) : (3 * (r : ℝ)) ^ Module.finrank ℚ E ≤
      (Ideal.absNorm (Ideal.span {x i}) : ℝ) ∧
      (Ideal.absNorm (Ideal.span {x i}) : ℝ) ≤ (5 * (r : ℝ)) ^ Module.finrank ℚ E := by
    apply lattice_span_bounds _ hp'.le
    intro σ
    have hc : ‖latticeEmbedding σ c‖ = 4 * (r : ℝ) := by
      unfold c
      rw [map_natCast, Complex.norm_natCast, Nat.cast_mul, Nat.cast_ofNat]
    unfold x
    rw [map_add]
    have h₁ := norm_sub_norm_le (latticeEmbedding σ c) (-latticeEmbedding σ (v i))
    rw [norm_neg, sub_neg_eq_add] at h₁
    have h₂ := norm_add_le (latticeEmbedding σ c) (latticeEmbedding σ (v i))
    constructor <;> linarith only [h₁, h₂, hc, hb i σ]
  have hn (i : ι) : Ideal.span {x i} ≠ ⊥ := by
    intro h
    have hh := (pow_pos hp' _).trans_le (he i).1
    rw [Ideal.absNorm_eq_zero_iff.mpr h, Nat.cast_zero] at hh
    exact lt_irrefl _ hh
  let I (i : ι) : PrimeToIdeal (1 : (Ideal (𝓞 E))⁰) :=
    ⟨Ideal.span {x i}, hn i, isCoprime_one_right⟩
  let W := normWindow (1 : (Ideal (𝓞 E))⁰) ((5 * (r : ℝ)) ^ Module.finrank ℚ E)
  let f : ι → W := fun i => ⟨I i, (mem_normWindow _ _ _).mpr (he i).2⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hd : (Ideal.absNorm (Ideal.span {x i - x j}) : ℝ) ≤
        (2 * (r : ℝ)) ^ Module.finrank ℚ E := by
      refine (lattice_span_bounds _ le_rfl (l := 0) (r := 2 * (r : ℝ)) ?_).2
      intro σ
      refine ⟨norm_nonneg _, ?_⟩
      unfold x
      rw [add_sub_add_left_eq_sub, map_sub]
      exact (norm_sub_le _ _).trans (by linarith only [hb i σ, hb j σ])
    have hl : (2 * (r : ℝ)) ^ Module.finrank ℚ E < (3 * (r : ℝ)) ^ Module.finrank ℚ E :=
      pow_lt_pow_left₀ (by linarith) (by linarith) Module.finrank_pos.ne'
    have hh : Ideal.span {x i} = Ideal.span {x j} := congrArg (fun J : W => J.val.val) hij
    exact hi (add_left_cancel (lattice_same_span hh (hd.trans_lt (hl.trans_le (he i).1))))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

theorem lattice_box_count (E : Type*) [Field E] [NumberField E] :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ Module.finrank ℚ E ≤
      ((normWindow (1 : (Ideal (𝓞 E))⁰) (C * (m : ℝ) ^ Module.finrank ℚ E)).card : ℝ) := by
  classical
  let J := Module.Free.ChooseBasisIndex ℤ (𝓞 E)
  let b : Basis J ℤ (𝓞 E) := NumberField.RingOfIntegers.basis E
  let L (σ : E →ₐ[ℚ] ℂ) := ∑ i, ‖latticeEmbedding σ (b i)‖
  obtain ⟨B, hB⟩ := exists_nat_gt (∑ σ, L σ)
  have hL (σ : E →ₐ[ℚ] ℂ) : 0 ≤ L σ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hp : 0 < (B : ℝ) := lt_of_le_of_lt (Finset.sum_nonneg fun σ _ => hL σ) hB
  refine ⟨(5 * (B : ℝ)) ^ Module.finrank ℚ E, pow_pos (by linarith) _, ?_⟩
  intro m hm
  let v := fun a : J → Fin m => b.equivFun.symm (fun i => ((a i).val : ℤ))
  have hi : Function.Injective v := by
    intro a a' h
    have eq := b.equivFun.symm.injective h
    exact funext fun i => Fin.ext (by exact_mod_cast congrFun eq i)
  have hb (a : J → Fin m) (σ : E →ₐ[ℚ] ℂ) :
      ‖latticeEmbedding σ (v a)‖ ≤ ((B * m : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    refine (lattice_vector_bound b a σ).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact (Finset.single_le_sum (f := L) (fun i _ => hL i) (Finset.mem_univ σ)).trans hB.le
  have hc := lattice_count_in_ball (Nat.mul_pos (by exact_mod_cast hp) hm) v hi hb
  rw [Fintype.card_fun, Fintype.card_fin, ← Module.finrank_eq_card_basis b,
    NumberField.RingOfIntegers.rank, Nat.cast_mul, ← mul_assoc, mul_pow] at hc
  exact_mod_cast hc

end Manin
