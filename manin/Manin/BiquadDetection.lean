import Manin.BiquadRows
import Manin.TorusEvaluation

/-! Example 9.3. Specialize the evaluation diagram of Lemma 8.2.
Restriction of Brauer classes and the comparison with continuous
cochains are geometric and arithmetic inputs. The order of the
boundary kernel and the number of everywhere locally trivial
classes are computed by the cochain calculation. -/
namespace Manin
open scoped Classical

variable {B C D L M E : Type*} [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [AddCommGroup L] [AddCommGroup M] [AddCommGroup E]
    {S P : Type*} [MulAction (Multiplicative BiquadFour) S] [AddCommGroup P]
    [NoZeroSMulDivisors ℤ P] (A : BiquadSequence S P)
    (j : B →+ C) (r : C →+ D) (e : C →+ L) (t : D →+ M) (u : L →+ M)
    (hjr : ∀ b, r (j b) = 0) (hs : ∀ c, t (r c) = u (e c))
    (ht : Function.Injective t)
    {m n : ℕ} (w : C ≃ Quotient (biquadGaloisClasses (biquadRational m n)))
    (hr : ∀ c, r c = 0 ↔ w c ∈ biquadGaloisKernel (biquadRational m n) A)
    (he : ∀ c, e c = 0 ↔ ∀ i,
      biquadRestriction (biquadRational m n) (biquadPlaceRestriction i)
        (biquad_place_continuous i) (w c) =
      Quotient.mk (biquadGaloisClasses ((biquadRational m n).comp (biquadPlaceRestriction i)))
        (biquadZeroTwo ((biquadRational m n).comp (biquadPlaceRestriction i))))

omit [NoZeroSMulDivisors ℤ P] in
include hs ht hr he in
theorem biquad_evaluation_order :
    Nat.card e.ker = Nat.card (biquadVanishing (biquadRational m n) A
      biquadPlaceRestriction biquad_place_continuous) := by
  have hin (c : C) (hc : e c = 0) : r c = 0 := by
    apply ht
    rw [hs,hc,map_zero,map_zero]
  let f : e.ker → biquadVanishing (biquadRational m n) A
      biquadPlaceRestriction biquad_place_continuous :=
    fun c => ⟨⟨w c.val,(hr _).mp (hin _ c.property)⟩,(he _).mp c.property⟩
  apply Nat.card_eq_of_bijective f
  constructor
  · intro c d h
    exact Subtype.ext (w.injective (congrArg (fun z => z.val.val) h))
  · intro z
    obtain ⟨c,hc⟩ := w.surjective z.val.val
    have hz : e c = 0 := by
      apply (he c).mpr
      rw [hc]
      exact z.property
    exact ⟨⟨c,hz⟩,Subtype.ext (Subtype.ext hc)⟩

variable [Fintype B] (hj : Function.Injective j)
    (hβ : Nat.card B = Nat.card (Quotient (biquadContinuousClasses A (biquadRational m n))))
    (a : u.ker ≃+ E)
    (hlift : ∀ (x : L) (k : ℕ), 0 < k → k • x = 0 → ∃ c, e c = x)
    (hkill : ∃ k : ℕ, 0 < k ∧ ∀ x : u.ker, k • x.val = 0)

include hj ht hr he hβ hlift hkill in
theorem biquad_detection (hm : m.Prime) (hn : n.Prime) (hmn : m ≠ n) :
    Function.Surjective (torusEvaluation j r e t u hjr hs a) ∧
    Nat.card B = 2 ∧
    Nat.card (torusEvaluation j r e t u hjr hs a).ker =
      (if ∃ i, biquadPlaces m n i = ⊤ then 1 else 2) ∧
    Nat.card E = (if ∃ i, biquadPlaces m n i = ⊤ then 2 else 1) := by
  obtain ⟨hP,hG,hV⟩ := biquad_rational_rows A hm hn hmn
  have hb := hβ.trans hP
  let er : r.ker ≃ biquadGaloisKernel (biquadRational m n) A := w.subtypeEquiv hr
  have hc := hb.trans ((Nat.card_congr er).trans hG).symm
  have hp := torusEvaluation_surjective j r e t u hjr hs a hj hc ht hlift hkill
  have hk := (torusEvaluation_kernel_card j r e t u hjr hs a hj hc ht).trans
    ((biquad_evaluation_order A r e t u hs ht w hr he).trans hV)
  refine ⟨hp,hb,hk,?_⟩
  obtain ⟨s,hs'⟩ := hp.hasRightInverse
  have h := Nat.card_congr (torusFiberEquiv (torusEvaluation j r e t u hjr hs a) s hs')
  rw [Nat.card_prod,hb,hk] at h
  split <;> rename_i hcases
  · rw [if_pos hcases,mul_one] at h
    exact h.symm
  · rw [if_neg hcases] at h
    omega

end Manin
