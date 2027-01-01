import Manin.BigQuotient

/-! Section 12. Describe the open cell on rational points in terms
of a stabilizer and a factorization of the right parabolic. -/
namespace Manin
open Set

variable {G : Type*} [Group G] (P Q : Subgroup G) (w : G)

/-- If conjugating the smaller Weyl subgroup puts it in the larger
one, its right action does not enlarge the orbit. -/
theorem schubert_weyl (hc : ∀ q ∈ Q, w * q * w⁻¹ ∈ P) :
    {x | ∃ p ∈ P, ∃ q ∈ Q, x = p * w * q} = {x | ∃ p ∈ P, x = p * w} := by
  ext x
  constructor
  · rintro ⟨p,hp,q,hq,rfl⟩
    exact ⟨p * (w * q * w⁻¹),P.mul_mem hp (hc q hq),by simp only [mul_assoc,inv_mul_cancel,mul_one]⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,hp,1,Q.one_mem,(mul_one _).symm⟩

def schubertCell : Set (BigQuotient P) :=
  {x | ∃ q ∈ Q, x = bigProjection P (w*q)}

variable (N : Subgroup G)

theorem schubert_cell_injective (hst : ∀ n ∈ N, w*n*w⁻¹ ∈ P → n = 1) :
    Function.Injective (fun n : N => bigProjection P (w*n.val)) := by
  intro n m he
  have h := (big_projection_eq P _ _).mp he
  rw [mul_inv_rev] at h
  have hm := hst (m.val*n.val⁻¹) (N.mul_mem m.property (N.inv_mem n.property))
    (by simpa only [mul_assoc] using h)
  exact Subtype.ext (mul_inv_eq_one.mp hm).symm

theorem schubert_cell_range (hn : N ≤ Q)
    (hf : ∀ q ∈ Q, ∃ n ∈ N, w*(q*n⁻¹)*w⁻¹ ∈ P) :
    range (fun n : N => bigProjection P (w*n.val)) = schubertCell P Q w := by
  ext x
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨n.val,hn n.property,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨n,hn',he⟩ := hf q hq
    refine ⟨⟨n,hn'⟩,(big_projection_eq P (w*n) (w*q)).mpr ?_⟩
    simpa only [mul_inv_rev,mul_assoc] using he

noncomputable def schubertCellEquiv (hn : N ≤ Q)
    (hst : ∀ n ∈ N, w*n*w⁻¹ ∈ P → n = 1)
    (hf : ∀ q ∈ Q, ∃ n ∈ N, w*(q*n⁻¹)*w⁻¹ ∈ P) :
    N ≃ ↥(schubertCell P Q w) :=
  (Equiv.ofInjective _ (schubert_cell_injective P w N hst)).trans
    (Equiv.setCongr (schubert_cell_range P Q w N hn hf))

end Manin
