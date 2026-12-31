import Manin.PeyreTests

/-! Corollary 6.4. The place set and the Artin correction are fixed
as the set of exceptional finite places varies with the test. -/
namespace Manin
open MeasureTheory IsDedekindDomain
open scoped NumberField NNReal

variable {K : Type} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}
    {V : ℕ → HeightOneSpectrum (𝓞 K)} {I T : Type} [Fintype I]
    (hV : Function.Injective V) (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)

def nilPlaceIndex (V : ℕ → HeightOneSpectrum (𝓞 K)) :
    ((↥S ⊕ T) ⊕ ℕ) → (HeightOneSpectrum (𝓞 K) ⊕ T) :=
  Sum.elim (Sum.elim (fun v => .inl v.val) Sum.inr) (fun n => .inl (V n))

omit [NumberField K] in
include hV hcov in
theorem nilPlaceIndex_bijective :
    Function.Bijective (nilPlaceIndex (S := S) (T := T) V) := by
  constructor
  · have hnot : ∀ n, V n ∉ S := fun n => (hcov _).mpr ⟨n,rfl⟩
    rintro ((v|t)|n) ((w|t')|m) h <;> simp only [nilPlaceIndex, Sum.elim_inl,
      Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢
    · exact Subtype.ext h
    · exact (hnot m (h ▸ v.property)).elim
    · exact h
    · exact (hnot n (h.symm ▸ w.property)).elim
    · exact hV h
  · rintro (v|t)
    · by_cases hv : v ∈ S
      · exact ⟨.inl (.inl ⟨v,hv⟩),rfl⟩
      obtain ⟨n,rfl⟩ := (hcov _).mp hv
      exact ⟨.inr n,rfl⟩
    · exact ⟨.inl (.inr t),rfl⟩

noncomputable def nilPlaceEquiv (T : Type) (hV : Function.Injective V)
    (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w) :
    ((↥S ⊕ T) ⊕ ℕ) ≃ (HeightOneSpectrum (𝓞 K) ⊕ T) :=
  Equiv.ofBijective _ (nilPlaceIndex_bijective hV hcov)

variable (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]

noncomputable def nilArtin : (HeightOneSpectrum (𝓞 K) ⊕ T) → ℝ≥0 :=
  Sum.elim (fun v => ⟨∏ j, extensionZeta (F j) v,
    (Finset.prod_pos fun j _ => extensionZeta_pos (F j) v).le⟩) (fun _ => 1)

theorem nilArtin_pos (v : HeightOneSpectrum (𝓞 K) ⊕ T) : 0 < nilArtin F v := by
  cases v with
  | inl v => exact Finset.prod_pos fun j _ => extensionZeta_pos (F j) v
  | inr t => exact zero_lt_one

theorem nilArtin_coe (i : ((↥S ⊕ T) ⊕ ℕ)) :
    (nilArtin F (nilPlaceEquiv T hV hcov i) : ℂ) = boundaryZeta (V := V) F i := by
  rcases i with ((v|t)|n)
  · change ((∏ j, extensionZeta (F j) v.val : ℝ) : ℂ) = ∏ j, (extensionZeta (F j) v.val : ℂ)
    exact Complex.ofReal_prod _ _
  · rw [boundaryZeta_arch]
    exact Complex.ofReal_one
  · change ((∏ j, extensionZeta (F j) (V n) : ℝ) : ℂ) = ∏ j, (extensionZeta (F j) (V n) : ℂ)
    exact Complex.ofReal_prod _ _

theorem nilArtin_inverse (i : ((↥S ⊕ T) ⊕ ℕ)) :
    (((nilArtin F (nilPlaceEquiv T hV hcov i))⁻¹ : ℝ≥0) : ℂ) =
      (boundaryZeta (V := V) F i)⁻¹ := by
  rw [← nilArtin_coe hV hcov F, NNReal.coe_inv, Complex.ofReal_inv]

end Manin
