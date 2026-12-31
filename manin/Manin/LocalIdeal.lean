import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.NumberTheory.NumberField.FinitePlaces

/-! Lemma 6.2. Pulling back the same principal ideal near a residue
point preserves every congruence order and the normalized absolute value. -/
namespace Manin
open IsLocalRing IsDedekindDomain
open scoped NumberField

variable {A B O S : Type*} [CommRing A] [CommRing B] [CommRing O] [CommRing S]
  [Algebra A S] {a s : A} {b : B}

theorem local_equation_span_of_localization (φ : B →+* A) (t : A →+* O)
    {M : Submonoid A} [IsLocalization M S] (hu : ∀ m : M, IsUnit (t m))
    (he : Ideal.span {algebraMap A S a} = Ideal.span {algebraMap A S (φ b)}) :
    Ideal.span {t a} = Ideal.span {t (φ b)} := by
  have h := congrArg (Ideal.map (IsLocalization.lift (S := S) hu)) he
  simpa only [Ideal.map_span, Set.image_singleton, IsLocalization.lift_eq] using h

theorem local_equation_span_of_away (φ : B →+* A) (t : A →+* O)
    [IsLocalization.Away s S] (hs : IsUnit (t s))
    (he : Ideal.span {algebraMap A S a} = Ideal.span {algebraMap A S (φ b)}) :
    Ideal.span {t a} = Ideal.span {t (φ b)} := by
  apply local_equation_span_of_localization (M := Submonoid.powers s) φ t _ he
  rintro ⟨m,n,rfl⟩
  change IsUnit (t (s ^ n))
  rw [map_pow]
  exact hs.pow n

theorem local_equation_span_at_residue [IsLocalRing O] (φ : B →+* A) (t : A →+* O)
    {g : A →+* O ⧸ maximalIdeal O} (ht : ∀ x, Ideal.Quotient.mk (maximalIdeal O) (t x) = g x)
    {M : Submonoid A} [IsLocalization M S] (hs : ∀ m : M, g m ≠ 0)
    (he : Ideal.span {algebraMap A S a} = Ideal.span {algebraMap A S (φ b)}) :
    Ideal.span {t a} = Ideal.span {t (φ b)} := by
  apply local_equation_span_of_localization (M := M) φ t _ he
  intro m
  exact (residue_ne_zero_iff_isUnit _).mp ((ht m).trans_ne (hs m))

theorem local_equation_mod_iff {x y : O} (he : Ideal.span {x} = Ideal.span {y}) (I : Ideal O) :
    Ideal.Quotient.mk I x = 0 ↔ Ideal.Quotient.mk I y = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem,
    ← Ideal.span_singleton_le_iff_mem, he, Ideal.span_singleton_le_iff_mem]

theorem local_equation_order_iff {x y : O} (he : Ideal.span {x} = Ideal.span {y})
    (I : Ideal O) (n : ℕ) :
    (x ∈ I ^ n ∧ x ∉ I ^ (n + 1)) ↔ (y ∈ I ^ n ∧ y ∉ I ^ (n + 1)) := by
  simp only [← Ideal.Quotient.eq_zero_iff_mem, local_equation_mod_iff he]

theorem local_equation_norm {L : Type*} [NormedField L] (i : O →+* L)
    (hi : ∀ z, ‖i z‖ ≤ 1) {x y : O} (he : Ideal.span {x} = Ideal.span {y}) :
    ‖i x‖ = ‖i y‖ := by
  have h {u w : O} (hw : Ideal.span {u} ≤ Ideal.span {w}) : ‖i u‖ ≤ ‖i w‖ := by
    obtain ⟨z,rfl⟩ := Ideal.span_singleton_le_span_singleton.mp hw
    rw [map_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hi z)
  exact le_antisymm (h he.le) (h he.ge)

theorem place_equation_pullback {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (φ : B →+* A) (t : A →+* v.adicCompletionIntegers K)
    {g : A →+* (v.adicCompletionIntegers K) ⧸ maximalIdeal (v.adicCompletionIntegers K)}
    (ht : ∀ x, Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers K)) (t x) = g x)
    [IsLocalization.Away s S] (hs : g s ≠ 0)
    (he : Ideal.span {algebraMap A S a} = Ideal.span {algebraMap A S (φ b)}) :
    (∀ I : Ideal (v.adicCompletionIntegers K),
      Ideal.Quotient.mk I (t a) = 0 ↔ Ideal.Quotient.mk I (t (φ b)) = 0) ∧
    ‖(t a : v.adicCompletion K)‖ = ‖(t (φ b) : v.adicCompletion K)‖ := by
  have hu : IsUnit (t s) := (residue_ne_zero_iff_isUnit _).mp ((ht s).trans_ne hs)
  have h := local_equation_span_of_away φ t hu he
  exact ⟨local_equation_mod_iff h, local_equation_norm (v.adicCompletionIntegers K).subtype
    (fun z => Valued.toNormedField.norm_le_one_iff.mpr z.property) h⟩

end Manin
