import Manin.LocalIdeal

/-! Lemma 6.2. An action need only map the principal open containing
the residue point into the target chart. Its pullback therefore takes
values in the localized source ring. -/
namespace Manin
open IsLocalRing IsDedekindDomain
open scoped NumberField

variable {A B O : Type*} [CommRing A] [CommRing B] [CommRing O]
    {a s : A} {b : B}

section Evaluation
variable [IsLocalRing O] (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (t : A →+* O) {g : A →+* O ⧸ maximalIdeal O}
    (ht : ∀ x, Ideal.Quotient.mk (maximalIdeal O) (t x) = g x) (hs : g s ≠ 0)

noncomputable def localPullbackEval : S →+* O :=
  IsLocalization.Away.lift s
    (show IsUnit (t s) from (residue_ne_zero_iff_isUnit _).mp ((ht s).trans_ne hs))

theorem local_pullback_eval_comp :
    (localPullbackEval S t ht hs).comp (algebraMap A S) = t :=
  IsLocalization.Away.lift_comp _ _

theorem local_pullback_eval_unique (u : S →+* O) (hu : u.comp (algebraMap A S) = t) :
    u = localPullbackEval S t ht hs :=
  IsLocalization.ringHom_ext (Submonoid.powers s)
    (hu.trans (local_pullback_eval_comp S t ht hs).symm)

end Evaluation

variable {S : Type*} [CommRing S] [Algebra A S]

theorem local_pullback_span_of_extension (φ : B →+* S) (t : A →+* O)
    (u : S →+* O) (hu : u.comp (algebraMap A S) = t)
    (he : Ideal.span {algebraMap A S a} = Ideal.span {φ b}) :
    Ideal.span {t a} = Ideal.span {u (φ b)} := by
  have h := congrArg (Ideal.map u) he
  rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
    ← RingHom.comp_apply, hu] at h
  exact h

theorem local_pullback_span [IsLocalRing O] [IsLocalization.Away s S]
    (φ : B →+* S) (t : A →+* O) {g : A →+* O ⧸ maximalIdeal O}
    (ht : ∀ x, Ideal.Quotient.mk (maximalIdeal O) (t x) = g x) (hs : g s ≠ 0)
    (he : Ideal.span {algebraMap A S a} = Ideal.span {φ b}) :
    Ideal.span {t a} = Ideal.span {localPullbackEval S t ht hs (φ b)} :=
  local_pullback_span_of_extension φ t _ (local_pullback_eval_comp S t ht hs) he

theorem place_local_norm_of_span {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {x y : v.adicCompletionIntegers K}
    (h : Ideal.span {x} = Ideal.span {y}) :
    ‖(x : v.adicCompletion K)‖ = ‖(y : v.adicCompletion K)‖ :=
  local_equation_norm (v.adicCompletionIntegers K).subtype
    (fun z => Valued.toNormedField.norm_le_one_iff.mpr z.property) h

theorem place_local_pullback {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) [IsLocalization.Away s S] (φ : B →+* S)
    (t : A →+* v.adicCompletionIntegers K)
    {g : A →+* (v.adicCompletionIntegers K) ⧸ maximalIdeal (v.adicCompletionIntegers K)}
    (ht : ∀ x, Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers K)) (t x) = g x)
    (hs : g s ≠ 0) (he : Ideal.span {algebraMap A S a} = Ideal.span {φ b}) :
    let y := localPullbackEval S t ht hs (φ b)
    (∀ I : Ideal (v.adicCompletionIntegers K),
      Ideal.Quotient.mk I (t a) = 0 ↔ Ideal.Quotient.mk I y = 0) ∧
    (∀ (I : Ideal (v.adicCompletionIntegers K)) (n : ℕ),
      (t a ∈ I ^ n ∧ t a ∉ I ^ (n + 1)) ↔ (y ∈ I ^ n ∧ y ∉ I ^ (n + 1))) ∧
    ‖(t a : v.adicCompletion K)‖ = ‖(y : v.adicCompletion K)‖ := by
  have h := local_pullback_span φ t ht hs he
  exact ⟨local_equation_mod_iff h, local_equation_order_iff h,
    place_local_norm_of_span v h⟩

end Manin
