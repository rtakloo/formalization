import Manin.PadicEtale
import Manin.EtaleHomeo
import Manin.EtaleCenter

/-! Lemma 6.3. The affine residue fiber is parametrized by the
centered tangents and the unscaled normal parameter in the zero disk. -/
namespace Manin
open IsLocalRing MvPolynomial Set

noncomputable def padicFiberCoords (p d : ℕ) [Fact p.Prime] :
    ↥((univ : Set (PadicTangents p d)) ×ˢ {x : ℤ_[p] | PadicInt.toZMod x = 0}) ≃ₜ
      (Option (Fin (d - 1)) → maximalIdeal ℤ_[p]) where
  toFun q i := ⟨i.elim q.val.2 (fun j => (q.val.1 j).val), by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
    cases i with
    | none => exact q.property.2
    | some j => exact (q.val.1 j).property⟩
  invFun y := ⟨(fun i => ⟨(y (some i)).val, by
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
      exact (y (some i)).property⟩, (y none).val), mem_univ _, by
      change PadicInt.toZMod (y none).val = 0
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
      exact (y none).property⟩
  left_inv _ := rfl
  right_inv y := by
    funext i
    cases i <;> rfl
  continuous_toFun := by
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    cases i with
    | none => exact continuous_subtype_val.snd
    | some j => exact continuous_subtype_val.comp ((continuous_apply j).comp continuous_subtype_val.fst)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      apply Continuous.subtype_mk
      exact continuous_subtype_val.comp (continuous_apply (some i))
    · exact continuous_subtype_val.comp (continuous_apply none)

variable {p d : ℕ} [Fact p.Prime] {A : Type} [CommRing A]
    [Algebra (PadicChartRing p d) A] [Algebra.FormallyEtale (PadicChartRing p d) A]

theorem padic_etale_fiber (g : A →+* ℤ_[p] ⧸ maximalIdeal ℤ_[p])
    (hg : ∀ r : ℤ_[p], g (algebraMap (PadicChartRing p d) A (C r)) =
      Ideal.Quotient.mk (maximalIdeal ℤ_[p]) r)
    (h₀ : g (algebraMap (PadicChartRing p d) A (X none)) = 0) :
    ∃ (b : Fin (d - 1) → ℤ_[p])
      (L : ↥((univ : Set (PadicTangents p d)) ×ˢ {x : ℤ_[p] | PadicInt.toZMod x = 0}) ≃ₜ
        EtalePoint (Option (Fin (d - 1))) g),
      (∀ P : PadicChartRing p d, g (algebraMap (PadicChartRing p d) A P) =
        Ideal.Quotient.mk (maximalIdeal ℤ_[p])
          (eval (fun i : Option (Fin (d - 1)) => i.elim 0 b) P)) ∧
      ∀ q P, (L q).hom (algebraMap (PadicChartRing p d) A P) =
        padicTranslatedEval P b q.val.1 q.val.2 := by
  have hI : IsClosed (maximalIdeal ℤ_[p] : Set ℤ_[p]) := by
    have h : (maximalIdeal ℤ_[p] : Set ℤ_[p]) =
        range (fun x : ℤ_[p] => (p : ℤ_[p]) * x) := by
      ext x
      rw [SetLike.mem_coe, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
      exact ⟨fun ⟨y,hy⟩ => ⟨y,hy.symm⟩, fun ⟨y,hy⟩ => ⟨y,hy.symm⟩⟩
    rw [h]
    exact (isCompact_range (continuous_const.mul continuous_id)).isClosed
  obtain ⟨c,hc,hg'⟩ := etale_center_exists (ι := Option (Fin (d - 1))) g hg
  let b : Fin (d - 1) → ℤ_[p] := fun i => c (some i)
  have he : c = fun i : Option (Fin (d - 1)) => i.elim 0 b := by
    funext i
    cases i with
    | none => exact hc none h₀
    | some _ => rfl
  rw [he] at hg'
  obtain ⟨E,hE⟩ := etale_homeomorph hI g (fun i : Option (Fin (d - 1)) => i.elim 0 b) hg'
  refine ⟨b,(padicFiberCoords p d).trans E,hg',?_⟩
  intro q P
  rw [Homeomorph.trans_apply,hE]
  unfold padicTranslatedEval
  apply congrArg (fun f : Option (Fin (d - 1)) → ℤ_[p] => eval f P)
  funext i
  cases i with
  | none => exact zero_add _
  | some _ => rfl

end Manin
