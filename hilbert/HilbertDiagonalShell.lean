import HilbertPlaceMeas

/-! §25. The good upper cell at ratio one. Evenness of the exponent
and the precise radius are consequences of the scalar valuation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)

theorem diagonal_shell (x : K) (r : ℕ) :
    integralMatrix w (upperAt w 1 x) r ↔ ∃ i : ℕ, r = 2*i ∧ ‖x‖ ≤ q^i := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hp : 0 < q := zero_lt_one.trans hq
  have hd : (upperAt w 1 x).det = 1 := by simp [upperAt,Matrix.det_fin_two]
  have he (i : ℕ) : (q^(-(i:ℝ)))^2 = q^(-((2*i:ℕ):ℝ)) := by
    rw [← Real.rpow_mul_natCast hp.le]; push_cast; ring_nf
  constructor
  · rintro ⟨s,hs,hm⟩
    rw [hd,norm_one,mul_one] at hs
    have hn : s ≠ 0 := by
      intro e
      rw [e,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hs
      exact (Real.rpow_pos_of_pos hp _).ne hs
    obtain ⟨i,hi⟩ := integral_order w s (by simpa [upperAt] using hm 1 1) hn
    rw [hi,he] at hs
    have hmono : StrictMono (fun x : ℝ => q^x) := fun _ _ hl => Real.rpow_lt_rpow_of_exponent_lt hq hl
    have hn' := hmono.injective hs
    refine ⟨i,by exact_mod_cast (neg_injective hn').symm,?_⟩
    have hx : ‖s‖ * ‖x‖ ≤ 1 := by simpa [upperAt,norm_mul] using hm 0 1
    rwa [hi,Real.rpow_neg hp.le,Real.rpow_natCast,inv_mul_le_iff₀ (pow_pos hp _),mul_one] at hx
  rintro ⟨i,rfl,hx⟩
  obtain ⟨p,hp'⟩ := completion_generator w.maximalIdeal
  let s := (p:K)^i
  have hs : ‖s‖ = q^(-(i:ℝ)) := by
    unfold s
    rw [norm_pow,prime_norm _ _ hp',Real.rpow_neg hp.le,Real.rpow_natCast,inv_pow]
  refine ⟨s,by rw [hd,norm_one,mul_one,hs,he],?_⟩
  have hs1 : ‖s‖ ≤ 1 := by
    rw [hs]
    exact Real.rpow_le_one_of_one_le_of_nonpos hq.le (by simp)
  have hxy : ‖s‖ * ‖x‖ ≤ 1 := by
    rwa [hs,Real.rpow_neg hp.le,Real.rpow_natCast,inv_mul_le_iff₀ (pow_pos hp _),mul_one]
  intro a b
  fin_cases a <;> fin_cases b <;> simp [upperAt,norm_mul,hs1,hxy]

theorem diagonal_shift (x y : K) (i : ℕ) (hy : ‖y‖ ≤ q^i) :
    sphericalMatrix w (2*i) (upperAt w 1 (x+y)) =
      sphericalMatrix w (2*i) (upperAt w 1 x) := by
  have he : ‖x+y‖ ≤ q^i ↔ ‖x‖ ≤ q^i := by
    constructor
    · intro h
      have H := (IsUltrametricDist.norm_add_le_max (x+y) (-y)).trans
        (max_le h (by rwa [norm_neg]))
      simpa using H
    exact fun h => (IsUltrametricDist.norm_add_le_max x y).trans (max_le h hy)
  simp [sphericalMatrix,diagonal_shell,he]

end QuadraticTwists.Hilbert.Hecke
