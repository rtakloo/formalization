import Manin.HomLocalBall

/-! Proposition 13.1, local measures. Approximation at one finite place by elements of the
number field that are integral at every other finite place. -/
namespace Manin
open IsDedekindDomain NumberField Multiplicative
open scoped NumberField Topology

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- A multiplier close to one at v that clears the part of a denominator away from v. -/
theorem hom_local_multiplier {s : 𝓞 K} (hs : s ≠ 0) (m : ℕ) : ∃ c : 𝓞 K,
    1 - c ∈ v.asIdeal ^ m ∧
    (∀ r : 𝓞 K, v.intValuationDef r ≤ v.intValuationDef s → s ∣ r * c) ∧
    ∀ w : HeightOneSpectrum (𝓞 K), w ≠ v → w.valuation K (c : K) ≤ w.valuation K (s : K) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℕ, v.intValuationDef s = ofAdd (-(n : ℤ)) :=
    ⟨_, v.intValuationDef_if_neg hs⟩
  obtain ⟨J, hJ⟩ := (v.intValuation_le_pow_iff_dvd s n).mp hn.le
  have hj : ¬ J ≤ v.asIdeal := by
    intro h
    have hd : v.asIdeal ^ (n + 1) ∣ Ideal.span {s} := by
      rw [hJ, pow_succ]
      exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr h)
    have hbad := (v.intValuation_le_pow_iff_dvd s (n + 1)).mpr hd
    rw [hn, WithZero.coe_le_coe, ofAdd_le] at hbad
    omega
  have ht : v.asIdeal ⊔ J = ⊤ :=
    v.isMaximal.out.2 _ (lt_of_le_of_ne le_sup_left (fun h => hj (le_sup_right.trans h.ge)))
  obtain ⟨t, ht', c, hc, htc⟩ := Submodule.mem_sup.mp
    ((Ideal.eq_top_iff_one _).mp (Ideal.pow_sup_eq_top (n := m) ht))
  have hmul {r : 𝓞 K} (hr : r ∈ v.asIdeal ^ n) : s ∣ r * c := by
    rw [← Ideal.mem_span_singleton, hJ]
    exact Ideal.mul_mem_mul hr hc
  refine ⟨c, by rw [← htc, add_sub_cancel_right]; exact ht', fun r hr => hmul ?_, ?_⟩
  · exact Ideal.dvd_span_singleton.mp ((v.intValuation_le_pow_iff_dvd r n).mp (hr.trans hn.le))
  · intro w hw
    have hnle : ¬ v.asIdeal ^ n ≤ w.asIdeal := by
      intro h
      haveI := w.isPrime
      have h1 := Ideal.IsPrime.le_of_pow_le h
      exact hw (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top h1).symm)
    obtain ⟨y, hy, hyw⟩ := SetLike.not_le_iff_exists.mp hnle
    obtain ⟨d, hd⟩ := hmul hy
    have hy1 : w.valuation K (y : K) = 1 := by
      refine le_antisymm (w.valuation_le_one y) (not_lt.mp fun h => hyw ?_)
      exact Ideal.dvd_span_singleton.mp ((w.valuation_lt_one_iff_dvd y).mp h)
    have h2 : w.valuation K (y : K) * w.valuation K (c : K) =
        w.valuation K (s : K) * w.valuation K (d : K) := by
      simpa only [map_mul] using
        congrArg (fun z : 𝓞 K => w.valuation K (algebraMap (𝓞 K) K z)) hd
    rw [hy1, one_mul] at h2
    rw [h2]
    exact mul_le_of_le_one_right' (w.valuation_le_one d)

/-- Elements of the number field are dense in the completion. -/
theorem hom_local_dense (x : v.adicCompletion K) (m : ℤ) :
    ∃ a : K, x - algebraMap K (v.adicCompletion K) a ∈ homLocalBall v m := by
  have hd : DenseRange (FinitePlace.embedding v) := UniformSpace.Completion.denseRange_coe
  have hu : {y : v.adicCompletion K | x - y ∈ homLocalBall v m} ∈ 𝓝 x := by
    refine ((hom_local_ball_open v m).preimage
      (continuous_const.sub continuous_id)).mem_nhds ?_
    change x - x ∈ homLocalBall v m
    rw [sub_self]
    exact (homLocalBall v m).zero_mem
  obtain ⟨a, ha⟩ := hd.mem_nhds hu
  exact ⟨a, ha⟩

/-- The valuation on the completion extends the valuation on the number field. -/
theorem hom_local_valued (a : K) :
    Valued.v (algebraMap K (v.adicCompletion K) a) = v.valuation K a :=
  v.valuedAdicCompletion_eq_valuation' a

/-- Every element of the completion is, modulo the local integers, an element of the
number field that is integral at every other finite place. -/
theorem hom_local_approx (x : v.adicCompletion K) : ∃ a : K,
    (∀ w : HeightOneSpectrum (𝓞 K), w ≠ v → w.valuation K a ≤ 1) ∧
      x - algebraMap K (v.adicCompletion K) a ∈ homLocalBall v 0 := by
  obtain ⟨a, ha⟩ := hom_local_dense v x 0
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) a
  have hs0 := nonZeroDivisors.ne_zero hs
  obtain ⟨n, hn⟩ : ∃ n : ℕ, v.intValuationDef s = ofAdd (-(n : ℤ)) :=
    ⟨_, v.intValuationDef_if_neg hs0⟩
  obtain ⟨c, hc, _, hw⟩ := hom_local_multiplier v hs0 n
  have hsw (w : HeightOneSpectrum (𝓞 K)) : 0 < w.valuation K (s : K) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]
    simpa using hs0
  refine ⟨(r : K) / (s : K) * (c : K), fun w hwv => ?_, ?_⟩
  · rw [map_mul, map_div₀, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_one' (w.valuation_le_one r) ((div_le_one₀ (hsw w)).mpr (hw w hwv))
  · have h1 : Valued.v (algebraMap K (v.adicCompletion K)
        ((r : K) / (s : K) * (1 - (c : K)))) ≤ 1 := by
      rw [hom_local_valued, map_mul, map_div₀, div_mul_eq_mul_div, mul_div_assoc]
      refine mul_le_one' (v.valuation_le_one r) ((div_le_one₀ (hsw v)).mpr ?_)
      have h2 : v.valuation K ((1 - c : 𝓞 K) : K) ≤ v.valuation K (s : K) := by
        refine ((v.valuation_eq_intValuationDef (1 - c)).trans_le ?_).trans_eq
          (v.valuation_eq_intValuationDef s).symm
        rw [hn, v.intValuation_le_pow_iff_dvd]
        exact Ideal.dvd_span_singleton.mpr hc
      simpa using h2
    have h3 := (homLocalBall v 0).add_mem ha h1
    convert h3 using 1
    rw [mul_sub, mul_one, map_sub]
    change _ = x - algebraMap K (v.adicCompletion K) ((r : K) / (s : K)) + _
    abel

/-- Global integers are dense in the local integers. -/
theorem hom_local_approx_integer {y : v.adicCompletion K} (hy : y ∈ homLocalBall v 0) (m : ℕ) :
    ∃ b : 𝓞 K, y - algebraMap K (v.adicCompletion K) (b : K) ∈ homLocalBall v (-(m : ℤ)) := by
  obtain ⟨a, ha⟩ := hom_local_dense v y (-(m : ℤ))
  have hle : homLocalBall v (-(m : ℤ)) ≤ homLocalBall v 0 := fun z hz =>
    le_trans hz (WithZero.coe_le_coe.mpr (ofAdd_le.mpr (by omega)))
  have ha1 : v.valuation K a ≤ 1 := by
    have h := (homLocalBall v 0).sub_mem hy (hle ha)
    rw [sub_sub_cancel] at h
    exact (hom_local_valued v a).symm.trans_le h
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) a
  have hs0 := nonZeroDivisors.ne_zero hs
  obtain ⟨c, hc, hdvd, _⟩ := hom_local_multiplier v hs0 m
  have hsv : 0 < v.valuation K (s : K) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]
    simpa using hs0
  have hrs : v.intValuationDef r ≤ v.intValuationDef s := by
    have h := ha1
    rw [map_div₀] at h
    exact (v.valuation_eq_intValuationDef r).symm.trans_le
      (((div_le_one₀ hsv).mp h).trans_eq (v.valuation_eq_intValuationDef s))
  obtain ⟨b, hb⟩ := hdvd r hrs
  refine ⟨b, ?_⟩
  have hsK : (s : K) ≠ 0 := by simpa using hs0
  have hbK : (b : K) = (r : K) / (s : K) * (c : K) := by
    rw [div_mul_eq_mul_div, eq_div_iff hsK, mul_comm]
    exact_mod_cast (congrArg (algebraMap (𝓞 K) K) hb).symm
  have h1 : algebraMap K (v.adicCompletion K) ((r : K) / (s : K) * (1 - (c : K))) ∈
      homLocalBall v (-(m : ℤ)) := by
    rw [hom_local_mem_ball, hom_local_valued, map_mul]
    refine (mul_le_of_le_one_left' ha1).trans ?_
    have h2 : v.valuation K ((1 - c : 𝓞 K) : K) ≤
        ((ofAdd (-(m : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
      refine (v.valuation_eq_intValuationDef (1 - c)).trans_le ?_
      rw [v.intValuation_le_pow_iff_dvd]
      exact Ideal.dvd_span_singleton.mpr hc
    simpa using h2
  have h3 := (homLocalBall v (-(m : ℤ))).add_mem ha h1
  convert h3 using 1
  rw [hbK, mul_sub, mul_one, map_sub]
  change _ = y - algebraMap K (v.adicCompletion K) ((r : K) / (s : K)) + _
  abel

end Manin
