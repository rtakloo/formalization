import Manin.HomLocalApprox
import Manin.HomLocalDual
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.NumberField.Norm

/-! Proposition 13.1, local measures. The additive character of the completion at a finite
place v attached to the trace from the number field to the rationals. On an element a of the
number field that is integral at every other finite place its value is exp(2πi Tr(a)). This
determines the character. The annihilator of the local integers is π^(-e) O_v, with e the
exponent of the different.

The comparison with the p-adic form of the character, the standard character of Q_p composed
with the local trace from K_v to Q_p, is not proved here. -/
namespace Manin
open IsDedekindDomain NumberField Multiplicative
open scoped NumberField Topology FourierTransform

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- The phase exp(2πi Tr(a)) of an element of the number field. -/
noncomputable def homLocalPhase (a : K) : Circle :=
  𝐞 ((Algebra.trace ℚ K a : ℚ) : ℝ)

/-- The phase is multiplicative in sums. -/
theorem hom_local_phase_add (a b : K) :
    homLocalPhase (a + b) = homLocalPhase a * homLocalPhase b := by
  rw [homLocalPhase, map_add, Rat.cast_add, AddChar.map_add_eq_mul]
  rfl

/-- The phase is one exactly when the trace is an integer. -/
theorem hom_local_phase_one (a : K) :
    homLocalPhase a = 1 ↔ ∃ n : ℤ, Algebra.trace ℚ K a = n := by
  rw [homLocalPhase, Real.fourierChar_apply', Circle.exp_eq_one]
  refine exists_congr fun n => ?_
  rw [mul_comm, mul_left_inj' Real.two_pi_pos.ne']
  exact_mod_cast Iff.rfl

/-- The phase of a global integer is one. -/
theorem hom_local_phase_integer (b : 𝓞 K) : homLocalPhase (b : K) = 1 :=
  (hom_local_phase_one _).mpr ⟨Algebra.trace ℤ (𝓞 K) b, (Algebra.coe_trace_int b).symm⟩

/-- Two elements integral away from v with integral difference at v have the same phase. -/
theorem hom_local_phase_congr {a b : K}
    (ha : ∀ w : HeightOneSpectrum (𝓞 K), w ≠ v → w.valuation K a ≤ 1)
    (hb : ∀ w : HeightOneSpectrum (𝓞 K), w ≠ v → w.valuation K b ≤ 1)
    (h : algebraMap K (v.adicCompletion K) a - algebraMap K (v.adicCompletion K) b ∈
      homLocalBall v 0) : homLocalPhase a = homLocalPhase b := by
  have hi : ∀ w : HeightOneSpectrum (𝓞 K), w.valuation K (a - b) ≤ 1 := by
    intro w
    by_cases hw : w = v
    · subst hw
      rw [← map_sub] at h
      exact (hom_local_valued w _).symm.trans_le h
    · exact Valuation.map_sub_le _ (ha w hw) (hb w hw)
  obtain ⟨c, hc⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K _ hi
  have h1 : homLocalPhase (a - b) = 1 := by
    rw [← hc]
    exact hom_local_phase_integer c
  rw [← sub_add_cancel a b, hom_local_phase_add, h1, one_mul]

/-- The additive character of the completion at v given by the global trace. -/
noncomputable def homLocalCharacter : AddChar (v.adicCompletion K) Circle where
  toFun := fun x => homLocalPhase (hom_local_approx v x).choose
  map_zero_eq_one' := by
    have h := (hom_local_approx v 0).choose_spec
    have h1 : homLocalPhase (0 : K) = 1 := by
      simpa using hom_local_phase_integer (0 : 𝓞 K)
    rw [← h1]
    refine hom_local_phase_congr v h.1 (fun w _ => by rw [map_zero]; exact zero_le_one) ?_
    have h2 := (homLocalBall v 0).neg_mem h.2
    rwa [neg_sub, sub_zero, ← sub_zero (algebraMap K (v.adicCompletion K) _),
      ← map_zero (algebraMap K (v.adicCompletion K))] at h2
  map_add_eq_mul' := fun x y => by
    have hx := (hom_local_approx v x).choose_spec
    have hy := (hom_local_approx v y).choose_spec
    have hz := (hom_local_approx v (x + y)).choose_spec
    rw [← hom_local_phase_add]
    refine hom_local_phase_congr v hz.1
      (fun w hw => Valuation.map_add_le _ (hx.1 w hw) (hy.1 w hw)) ?_
    have h := (homLocalBall v 0).sub_mem ((homLocalBall v 0).add_mem hx.2 hy.2) hz.2
    convert h using 1
    rw [map_add]
    abel

/-- The character depends on x only through an approximation integral away from v. -/
theorem hom_local_character_of_approx {x : v.adicCompletion K} {a : K}
    (ha : ∀ w : HeightOneSpectrum (𝓞 K), w ≠ v → w.valuation K a ≤ 1)
    (h : x - algebraMap K (v.adicCompletion K) a ∈ homLocalBall v 0) :
    homLocalCharacter v x = homLocalPhase a := by
  have hx := (hom_local_approx v x).choose_spec
  refine hom_local_phase_congr v hx.1 ha ?_
  have h1 := (homLocalBall v 0).sub_mem h hx.2
  rwa [sub_sub_sub_cancel_left] at h1

/-- On an element of the number field integral at all other finite places the character has
value exp(2πi Tr(a)). -/
theorem hom_local_character_apply {a : K}
    (ha : ∀ w : HeightOneSpectrum (𝓞 K), w ≠ v → w.valuation K a ≤ 1) :
    homLocalCharacter v (algebraMap K (v.adicCompletion K) a) =
      𝐞 ((Algebra.trace ℚ K a : ℚ) : ℝ) :=
  hom_local_character_of_approx v ha (by rw [sub_self]; exact (homLocalBall v 0).zero_mem)

/-- The character is trivial on the local integers. -/
theorem hom_local_character_integer {x : v.adicCompletion K} (hx : x ∈ homLocalBall v 0) :
    homLocalCharacter v x = 1 := by
  rw [hom_local_character_of_approx v (a := ((0 : 𝓞 K) : K)) (fun w _ => w.valuation_le_one 0)]
  · exact hom_local_phase_integer 0
  · simpa using hx

/-- The character is continuous. -/
theorem hom_local_character_continuous : Continuous (homLocalCharacter v) := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_)
  have hu : {y : v.adicCompletion K | y - x ∈ homLocalBall v 0} ∈ 𝓝 x := by
    refine ((hom_local_ball_open v 0).preimage
      (continuous_id.sub continuous_const)).mem_nhds ?_
    change x - x ∈ homLocalBall v 0
    rw [sub_self]
    exact (homLocalBall v 0).zero_mem
  filter_upwards [hu] with y hy
  rw [← sub_add_cancel y x, AddChar.map_add_eq_mul, hom_local_character_integer v hy, one_mul]

/-- The fractional modules are nested. -/
theorem hom_local_ball_mono {m n : ℤ} (h : m ≤ n) : homLocalBall v m ≤ homLocalBall v n :=
  fun _ hx => le_trans hx (WithZero.coe_le_coe.mpr (ofAdd_le.mpr h))

/-- The fractional modules multiply by adding the indices. -/
theorem hom_local_ball_mul {m n : ℤ} {x y : v.adicCompletion K} (hx : x ∈ homLocalBall v m)
    (hy : y ∈ homLocalBall v n) : x * y ∈ homLocalBall v (m + n) := by
  rw [hom_local_mem_ball, map_mul, ofAdd_add, WithZero.coe_mul]
  exact mul_le_mul' hx hy

/-- The fractional modules with negative index form a basis of neighborhoods. -/
theorem hom_local_ball_basis {x : v.adicCompletion K} {s : Set (v.adicCompletion K)}
    (hs : s ∈ 𝓝 x) : ∃ m : ℕ, ∀ y, y - x ∈ homLocalBall v (-(m : ℤ)) → y ∈ s := by
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp hs
  obtain ⟨k, hk⟩ : ∃ k : Multiplicative ℤ, (k : WithZero (Multiplicative ℤ)) = γ :=
    WithZero.ne_zero_iff_exists.mp γ.ne_zero
  refine ⟨(1 - k.toAdd).toNat, fun y hy => hγ ?_⟩
  change Valued.v (y - x) < (γ : WithZero (Multiplicative ℤ))
  refine lt_of_le_of_lt hy ?_
  rw [← hk, WithZero.coe_lt_coe]
  change (-((1 - k.toAdd).toNat : ℤ)) < k.toAdd
  omega

/-- A continuous additive character with the values exp(2πi Tr(a)) on the elements of the
number field integral at all other finite places is the character constructed here. -/
theorem hom_local_character_unique (χ : AddChar (v.adicCompletion K) Circle)
    (hχ : Continuous χ) (h : ∀ a : K,
      (∀ w : HeightOneSpectrum (𝓞 K), w ≠ v → w.valuation K a ≤ 1) →
        χ (algebraMap K (v.adicCompletion K) a) = 𝐞 ((Algebra.trace ℚ K a : ℚ) : ℝ)) :
    χ = homLocalCharacter v := by
  have hc : IsClosed {x | χ x = homLocalCharacter v x} :=
    isClosed_eq hχ (hom_local_character_continuous v)
  ext1 x
  refine hc.closure_subset (mem_closure_iff_nhds.mpr fun s hs => ?_)
  obtain ⟨m, hm⟩ := hom_local_ball_basis v hs
  obtain ⟨a, ha, hxa⟩ := hom_local_approx v x
  obtain ⟨b, hb⟩ := hom_local_approx_integer v hxa m
  have hab : ∀ w : HeightOneSpectrum (𝓞 K), w ≠ v → w.valuation K (a + (b : K)) ≤ 1 :=
    fun w hw => Valuation.map_add_le _ (ha w hw) (w.valuation_le_one b)
  refine ⟨algebraMap K (v.adicCompletion K) (a + (b : K)), hm _ ?_, ?_⟩
  · have h1 := (homLocalBall v (-(m : ℤ))).neg_mem hb
    convert h1 using 1
    rw [map_add]
    abel
  · exact (h _ hab).trans (hom_local_character_apply v hab).symm

/-- The annihilator of the local integers under (x, y) ↦ ψ(xy) is π^(-e) O_v. -/
theorem hom_local_annihilator_integer (x : v.adicCompletion K) :
    (∀ y ∈ homLocalBall v 0, homLocalCharacter v (x * y) = 1) ↔
      x ∈ homLocalBall v (homLocalExponent v) := by
  have he : (0 : ℤ) ≤ homLocalExponent v := Int.natCast_nonneg _
  obtain ⟨a, ha, hxa⟩ := hom_local_approx v x
  have hab (b : 𝓞 K) (w : HeightOneSpectrum (𝓞 K)) (hw : w ≠ v) :
      w.valuation K (a * (b : K)) ≤ 1 := by
    rw [map_mul]
    exact mul_le_one' (ha w hw) (w.valuation_le_one b)
  have hb0 (b : 𝓞 K) : algebraMap K (v.adicCompletion K) (b : K) ∈ homLocalBall v 0 :=
    (hom_local_valued v _).trans_le (v.valuation_le_one b)
  have hdual : (∀ b : 𝓞 K, homLocalPhase (a * (b : K)) = 1) ↔
      x ∈ homLocalBall v (homLocalExponent v) := by
    simp only [hom_local_phase_one]
    rw [hom_local_trace_dual_iff]
    have hx : x ∈ homLocalBall v (homLocalExponent v) ↔
        algebraMap K (v.adicCompletion K) a ∈ homLocalBall v (homLocalExponent v) := by
      have h := hom_local_ball_mono v he hxa
      constructor
      · intro hx
        have h1 := (homLocalBall v _).sub_mem hx h
        rwa [sub_sub_cancel] at h1
      · intro hx
        have h1 := (homLocalBall v _).add_mem h hx
        rwa [sub_add_cancel] at h1
    rw [hx, hom_local_mem_ball, hom_local_valued]
    refine ⟨fun h => h v, fun h w => ?_⟩
    by_cases hw : w = v
    · subst hw
      exact h
    · refine (ha w hw).trans ?_
      rw [← WithZero.coe_one, WithZero.coe_le_coe]
      exact ofAdd_le.mpr (Int.natCast_nonneg (homLocalExponent w))
  rw [← hdual]
  constructor
  · intro h b
    rw [← h _ (hb0 b)]
    refine (hom_local_character_of_approx v (hab b) ?_).symm
    rw [map_mul, ← sub_mul]
    have h1 := hom_local_ball_mul v hxa (hb0 b)
    rwa [add_zero] at h1
  · intro h y hy
    obtain ⟨b, hb⟩ := hom_local_approx_integer v hy (homLocalExponent v)
    rw [hom_local_character_of_approx v (hab b)]
    · exact h b
    · have h1 := hom_local_ball_mul v (hdual.mp h) hb
      have h2 := hom_local_ball_mul v hxa (hb0 b)
      rw [add_neg_cancel] at h1
      rw [add_zero] at h2
      convert (homLocalBall v 0).add_mem h1 h2 using 1
      rw [map_mul]
      ring

/-- The annihilator of π^(-m) O_v under (x, y) ↦ ψ(xy) is π^(-(e-m)) O_v. -/
theorem hom_local_annihilator (m : ℤ) (x : v.adicCompletion K) :
    (∀ y ∈ homLocalBall v m, homLocalCharacter v (x * y) = 1) ↔
      x ∈ homLocalBall v (homLocalExponent v - m) := by
  obtain ⟨c, hc⟩ := hom_local_exists_scale v m
  have h0 : c ≠ 0 := (Valuation.ne_zero_iff _).mp (hc.trans_ne WithZero.coe_ne_zero)
  have h1 := hom_local_ball_scale v hc (homLocalExponent v - m) x
  rw [add_sub_cancel] at h1
  rw [← h1, ← hom_local_annihilator_integer]
  constructor
  · intro h y hy
    have h2 := (hom_local_ball_scale v hc 0 y).mpr hy
    rw [add_zero] at h2
    rw [mul_comm c x, mul_assoc]
    exact h _ h2
  · intro h y hy
    have h2 : c⁻¹ * y ∈ homLocalBall v 0 := by
      refine (hom_local_ball_scale v hc 0 _).mp ?_
      rwa [mul_inv_cancel_left₀ h0, add_zero]
    have h3 := h _ h2
    rwa [mul_comm c x, mul_assoc, mul_inv_cancel_left₀ h0] at h3

end Manin
