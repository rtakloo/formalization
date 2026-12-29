import HilbertTTUnitPrecision

/-! §27, v1 lines 6003–6016 and 6112–6123. When A and B agree,
the quotient of two regular parameters is a unit. Congruence of
their unit parts can thus be tested without choosing a uniformizer. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsLocalRing MeasureTheory WithZeroMulInt
open NumberField.RingOfIntegers.HeightOneSpectrum
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "O" => w.maximalIdeal.adicCompletionIntegers F
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
attribute [local instance] localMeas localBorel

def ttRegularValue (f : ProjectiveAt w → ℂ) (t : K) (ht : t ≠ 1) (p : Kˣ × Kˣ) : ℂ :=
  f (projAt w ⟨ttRegularMatrix t p, by
    rw [ttRegularMatrix_det]
    exact mul_ne_zero (mul_ne_zero p.1.ne_zero p.2.ne_zero) (sub_ne_zero.mpr ht.symm)⟩)

theorem tt_fixed_orders (s t : K) (hs : s ≠ 1) (ht : t ≠ 1) (A B : ℤ)
    (ha : Valued.v (s/(1-s)) = ttVal A) (hb : Valued.v (1+s/(1-s)) = ttVal B)
    (ha' : Valued.v (t/(1-t)) = ttVal A) (hb' : Valued.v (1+t/(1-t)) = ttVal B) :
    ‖1-s‖ = ‖1-t‖ ∧ ‖s‖ = ‖t‖ := by
  have h (x y : K) (he : Valued.v x = Valued.v y) : ‖x‖ = ‖y‖ :=
    congrArg (fun u => ((toNNReal (absNorm_ne_zero w.maximalIdeal) u):ℝ)) he
  have hs' := sub_ne_zero.mpr hs.symm
  have ht' := sub_ne_zero.mpr ht.symm
  have h1 := h _ _ (hb.trans hb'.symm)
  rw [show 1+s/(1-s) = (1-s)⁻¹ by field_simp,
    show 1+t/(1-t) = (1-t)⁻¹ by field_simp,norm_inv,norm_inv,inv_inj] at h1
  have h2 := h _ _ (ha.trans ha'.symm)
  rw [norm_div,norm_div,h1] at h2
  exact ⟨h1,(div_left_inj' (norm_ne_zero_iff.mpr ht')).mp h2⟩

theorem tt_integral_precision (f : ProjectiveAt w → ℂ)
    (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    ∃ n : ℕ, 0 < n ∧ ∀ (s t : K) (_hs0 : s ≠ 0) (hs : s ≠ 1) (ht : t ≠ 1) (A B : ℤ),
      Valued.v (s/(1-s)) = ttVal A → Valued.v (1+s/(1-s)) = ttVal B →
      Valued.v (t/(1-t)) = ttVal A → Valued.v (1+t/(1-t)) = ttVal B →
      ‖1-t/s‖ ≤ (q^n)⁻¹ →
      ∀ ν : Measure Kˣ,
        (Integrable (ttRegularValue w f s hs) (ν.prod ν) ↔
         Integrable (ttRegularValue w f t ht) (ν.prod ν)) ∧
        (∫ p, ttRegularValue w f s hs p ∂ν.prod ν) =
        ∫ p, ttRegularValue w f t ht p ∂ν.prod ν := by
  obtain ⟨n,hn,hprec⟩ := tt_unit_precision w f hf hc
  refine ⟨n,hn,?_⟩
  intro s t hs0 hs ht A B ha hb ha' hb' hres ν
  obtain ⟨hd,he⟩ := tt_fixed_orders w s t hs ht A B ha hb ha' hb'
  have hu : ‖t/s‖ = 1 := by rw [norm_div,← he,div_self (norm_ne_zero_iff.mpr hs0)]
  let v : O := ⟨t/s,(completion_le _ _).mp hu.le⟩
  have hv : s*(v:K) = t := mul_div_cancel₀ t hs0
  obtain ⟨x,hx,ex⟩ := (level_congruence w n _).mp hres
  have eq : ttRegularValue w f s hs = ttRegularValue w f t ht := by
    funext p
    unfold ttRegularValue
    apply hprec s 1 v p
    · change ttRegularMatrix s p = ttRegularMatrix (s*1) p
      rw [mul_one]
    · rw [hv]
    · exact norm_one
    · exact hu
    · change ‖1-s*1‖ = _
      rw [mul_one,hv,hd]
    · exact Ideal.Quotient.eq.mpr ((show x = 1-v from Subtype.ext ex) ▸ hx)
  rw [eq]
  exact ⟨Iff.rfl,rfl⟩

end QuadraticTwists.Hilbert.Hecke
