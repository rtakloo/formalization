import Manin.ScalarAffine
import Manin.ScalarEstimate

/-! The additive open orbit contributes the full main term of the
point count. Bound only the projective boundary to control the total
normalization in Lemma 6.2. -/
namespace Manin
open AlgebraicGeometry CategoryTheory

theorem affine_volume_estimate {q A M N : ℝ} {d : ℕ}
    (hq : 2 ≤ q) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hn : q ^ d + M = N) (hb : M ≤ A * (projectivePoints q d - q ^ d)) :
    1 ≤ N / q ^ d ∧ |N / q ^ d - 1| ≤ 2 * A * q⁻¹ := by
  have hp : 0 < q := by linarith
  have hd := pow_pos hp d
  have he : N / q ^ d = 1 + M / q ^ d := by
    rw [← hn,add_div,div_self hd.ne']
  have hm := div_nonneg hM hd.le
  rw [he,add_sub_cancel_left,abs_of_nonneg hm]
  refine ⟨le_add_of_nonneg_right hm,(div_le_iff₀ hd).mpr ?_⟩
  calc
    M ≤ A * (2 * (q ^ d / q)) := hb.trans (mul_le_mul_of_nonneg_left (projectivePoints_tail hq d).2 hA)
    _ = _ := by rw [div_eq_mul_inv]; ring

universe u
variable {O k : Type u} [CommRing O] [Field k] {X G Z : Scheme.{u}}

theorem scalar_orbit_estimate (p : X ⟶ Spec (.of O)) (f : O →+* k)
    [Finite (ScalarPoint p f)] (j : G ⟶ X) [IsOpenImmersion j]
    (i : Z ⟶ X) [IsClosedImmersion i] (h : Set.range j.base = (Set.range i.base)ᶜ)
    {d : ℕ} (e : G ≅ Spec (.of (MvPolynomial (Fin d) O)))
    (he : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap O (MvPolynomial (Fin d) O))) = j ≫ p)
    {q A : ℝ} (hqk : (Nat.card k : ℝ) = q) (hq : 2 ≤ q) (hA : 0 ≤ A)
    (hZ : (Nat.card (ScalarPoint (i ≫ p) f) : ℝ) ≤ A * (projectivePoints q d - q ^ d)) :
    1 ≤ (Nat.card (ScalarPoint p f) : ℝ) / q ^ d ∧
    |(Nat.card (ScalarPoint p f) : ℝ) / q ^ d - 1| ≤ 2 * A * q⁻¹ := by
  refine affine_volume_estimate hq hA (Nat.cast_nonneg _) ?_ hZ
  have hcount := scalar_complement_card p f j i h
  rw [scalar_affine_card_of_iso _ _ _ e he] at hcount
  rw [← hcount,Nat.cast_add,Nat.cast_pow,hqk]

end Manin
