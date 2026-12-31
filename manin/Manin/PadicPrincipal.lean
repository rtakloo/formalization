import Manin.PadicEtale
import Manin.PadicDisk

/-! Lemma 6.3. A regular principal numerator with nonzero value at
the residue point supplies the good-cell hypothesis of the character
estimate. The model points on the contact locus may be supplied
independently of the chosen étale lifts. -/
namespace Manin
open IsLocalRing

variable {p d m : ℕ} [Fact p.Prime] {A D : Type} [CommRing A]
    [Algebra (PadicChartRing p d) A] [Algebra.FormallyEtale (PadicChartRing p d) A]

theorem padic_etale_principal_part (g : A →+* ZMod p) (b : Fin (d - 1) → ℤ_[p])
    (hg : ∀ P : PadicChartRing p d, g (algebraMap (PadicChartRing p d) A P) =
      PadicInt.toZMod (MvPolynomial.eval (fun i : Option (Fin (d - 1)) => i.elim 0 b) P))
    (a : A) (ha : g a ≠ 0) {U : Set D} {L : D → PadicTangents p d × ℤ_[p]}
    {f : D → ℚ_[p]}
    (h : ∀ t ∈ padicContact U L, ∃ u : A →+* ℤ_[p],
      (∀ b, PadicInt.toZMod (u b) = g b) ∧
      (∀ P : PadicChartRing p d, u (algebraMap (PadicChartRing p d) A P) =
        padicTranslatedEval P b (L t).1 (L t).2) ∧
      f t = (u a : ℚ_[p]) / ((L t).2 : ℚ_[p]) ^ m) :
    ∃ (B : PadicTangents p d → ℤ_[p] → ℤ_[p]) (z : ZMod p), z ≠ 0 ∧
      (∀ y, PadicNumerator (B y)) ∧ (∀ y, PadicInt.toZMod (B y 0) = z) ∧
      ∀ t ∈ padicContact U L, f t =
        (B (L t).1 (L t).2 : ℚ_[p]) / ((L t).2 : ℚ_[p]) ^ m := by
  obtain ⟨F,hr,hc⟩ := padic_etale_lifts g b hg
  refine ⟨fun y x => F y x a,g a,ha,padic_etale_numerator g b hr hc a,fun y => hr y 0 a,?_⟩
  intro t ht
  obtain ⟨u,hu,he,hf⟩ := h t ht
  have eq : u = F (L t).1 (L t).2 := by
    apply unramified_fiber_injective (I := maximalIdeal ℤ_[p]) (R := PadicChartRing p d)
    · intro b
      rw [← PadicInt.ker_toZMod,RingHom.mem_ker,map_sub,hu,hr,sub_self]
    · intro P
      exact (he P).trans (hc _ _ ht.2.1 P).symm
  rw [hf,eq]

end Manin
