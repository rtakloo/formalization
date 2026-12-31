import Mathlib.NumberTheory.NumberField.FinitePlaces
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! Lemma 6.2. At every finite place the completed local ring has a
principal maximal ideal and the same residue field as the global integers. -/
namespace Manin
open IsDedekindDomain Multiplicative IsLocalRing
open scoped NumberField Topology

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem place_uniformizer_valuation :
    ∃ π : v.adicCompletionIntegers K, π ≠ 0 ∧
      RingHom.ker (residue (v.adicCompletionIntegers K)) = Ideal.span {π} ∧
      Valued.v (π : v.adicCompletion K) = (↑(ofAdd (-1 : ℤ)) : ℤₘ₀) := by
  obtain ⟨r,hr⟩ := v.intValuation_exists_uniformizer
  let π := algebraMap (𝓞 K) (v.adicCompletionIntegers K) r
  have hπ : Valued.v (π : v.adicCompletion K) = (↑(ofAdd (-1 : ℤ)) : ℤₘ₀) :=
    (v.valuedAdicCompletion_eq_valuation (K := K) r).trans
      ((v.valuation_eq_intValuationDef (K := K) r).trans hr)
  have hn : (π : v.adicCompletion K) ≠ 0 :=
    (Valuation.ne_zero_iff _).mp (hπ.trans_ne WithZero.coe_ne_zero)
  refine ⟨π, fun h => hn (congrArg Subtype.val h), ?_, hπ⟩
  rw [ker_residue]
  apply le_antisymm
  · intro x hx
    have hlt : Valued.v (x : v.adicCompletion K) < 1 :=
      (Valuation.mem_maximalIdeal_iff (v.adicCompletion K) Valued.v (a := x)).mp hx
    have hle : Valued.v (x : v.adicCompletion K) ≤ Valued.v (π : v.adicCompletion K) := by
      rw [hπ]
      generalize Valued.v (x : v.adicCompletion K) = a at hlt ⊢
      revert hlt
      refine WithZero.cases_on a (fun _ => WithZero.zero_le _) fun b => ?_
      rw [← WithZero.coe_one, WithZero.coe_lt_coe, WithZero.coe_le_coe]
      change b.toAdd < (0 : ℤ) → b.toAdd ≤ -1
      omega
    have hd : (x : v.adicCompletion K) / (π : v.adicCompletion K) ∈
        v.adicCompletionIntegers K := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, Valuation.map_div,
        div_le_one₀ (by rw [hπ]; exact WithZero.zero_lt_coe _)]
      exact hle
    rw [Ideal.mem_span_singleton]
    refine ⟨⟨_,hd⟩, Subtype.ext ?_⟩
    exact (mul_div_cancel₀ _ hn).symm
  · rw [Ideal.span_singleton_le_iff_mem]
    apply (Valuation.mem_maximalIdeal_iff (v.adicCompletion K) Valued.v (a := π)).mpr
    rw [hπ, ← WithZero.coe_one, WithZero.coe_lt_coe]
    exact (show (-1 : ℤ) < 0 by decide)

theorem place_uniformizer :
    ∃ π : v.adicCompletionIntegers K, π ≠ 0 ∧
      RingHom.ker (residue (v.adicCompletionIntegers K)) = Ideal.span {π} := by
  obtain ⟨π,hn,hk,_⟩ := place_uniformizer_valuation v
  exact ⟨π,hn,hk⟩

theorem place_clear_denominator (x : K) (hx : v.valuation K x ≤ 1) :
    ∃ a c : 𝓞 K, 1 - c ∈ v.asIdeal ∧ (a : K) = x * (c : K) := by
  classical
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hb0 := nonZeroDivisors.ne_zero hb
  rw [Valuation.map_div, v.valuation_eq_intValuationDef, v.valuation_eq_intValuationDef,
    div_le_one₀ (v.intValuation_zero_le ⟨b,hb⟩)] at hx
  obtain ⟨n,hn⟩ : ∃ n : ℕ, v.intValuationDef b = ofAdd (-(n : ℤ)) :=
    ⟨_,v.intValuationDef_if_neg hb0⟩
  obtain ⟨J,hJ⟩ := (v.intValuation_le_pow_iff_dvd b n).mp hn.le
  have ha := Ideal.dvd_span_singleton.mp
    ((v.intValuation_le_pow_iff_dvd a n).mp (hx.trans hn.le))
  have hj : ¬ J ≤ v.asIdeal := by
    intro h
    have hd : v.asIdeal ^ (n+1) ∣ Ideal.span {b} := by
      rw [hJ, pow_succ]
      exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr h)
    have hbad := (v.intValuation_le_pow_iff_dvd b (n+1)).mpr hd
    rw [hn, WithZero.coe_le_coe, ofAdd_le] at hbad
    omega
  have ht : v.asIdeal ⊔ J = ⊤ :=
    v.isMaximal.out.2 _ (lt_of_le_of_ne le_sup_left (fun h => hj (le_sup_right.trans h.ge)))
  obtain ⟨t,ht',c,hc,htc⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp ht)
  have hac : b ∣ a * c := by
    rw [← Ideal.mem_span_singleton, hJ]
    exact Ideal.mul_mem_mul ha hc
  obtain ⟨d,hd⟩ := hac
  refine ⟨d,c,by rw [← htc, add_sub_cancel_right]; exact ht',?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (by simpa using hb0)]
  change algebraMap (𝓞 K) K d * _ = _ * algebraMap (𝓞 K) K c
  rw [← map_mul, ← map_mul, hd, mul_comm]

noncomputable def placeGlobalReduction : 𝓞 K →+* ResidueField (v.adicCompletionIntegers K) :=
  (residue (v.adicCompletionIntegers K)).comp (algebraMap (𝓞 K) _)

theorem place_global_kernel : RingHom.ker (placeGlobalReduction v) = v.asIdeal := by
  ext a
  rw [RingHom.mem_ker, placeGlobalReduction, RingHom.comp_apply, residue_eq_zero_iff]
  refine (Valuation.mem_maximalIdeal_iff (v.adicCompletion K) Valued.v
    (a := algebraMap (𝓞 K) (v.adicCompletionIntegers K) a)).trans ?_
  change Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) a) < 1 ↔ a ∈ v.asIdeal
  rw [v.valuedAdicCompletion_eq_valuation, v.valuation_lt_one_iff_dvd, Ideal.dvd_span_singleton]

theorem place_global_surjective : Function.Surjective (placeGlobalReduction v) := by
  intro z
  obtain ⟨x,rfl⟩ := residue_surjective z
  have hd : DenseRange (NumberField.FinitePlace.embedding v) :=
    UniformSpace.Completion.denseRange_coe
  have hu : {y : v.adicCompletion K | Valued.v (y - x.val) < 1} ∈ 𝓝 x.val :=
    Valued.mem_nhds.mpr ⟨1, Set.Subset.rfl⟩
  obtain ⟨y,hy⟩ := hd.mem_nhds hu
  change Valued.v ((y : v.adicCompletion K) - x.val) < 1 at hy
  have hy' : Valued.v (y : v.adicCompletion K) ≤ 1 := by
    simpa only [sub_add_cancel] using Valued.v.map_add_le hy.le
      (show Valued.v x.val ≤ 1 from x.property)
  obtain ⟨a,c,hc,ha⟩ := place_clear_denominator v (y : K)
    ((v.valuedAdicCompletion_eq_valuation' y).symm.trans_le hy')
  have hc' : placeGlobalReduction v c = 1 := by
    rw [← place_global_kernel, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hc
    exact hc.symm
  let b : v.adicCompletionIntegers K := ⟨_,hy'⟩
  have hb : residue _ b = residue _ x := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact (Valuation.mem_maximalIdeal_iff (v.adicCompletion K) Valued.v (a := b - x)).mpr hy
  have h : algebraMap (𝓞 K) (v.adicCompletionIntegers K) a =
      b * algebraMap (𝓞 K) (v.adicCompletionIntegers K) c := by
    apply Subtype.ext
    change NumberField.FinitePlace.embedding v (a : K) =
      NumberField.FinitePlace.embedding v y * NumberField.FinitePlace.embedding v (c : K)
    rw [← map_mul]
    exact congrArg (NumberField.FinitePlace.embedding v) ha
  refine ⟨a,?_⟩
  unfold placeGlobalReduction at hc' ⊢
  rw [RingHom.comp_apply] at hc' ⊢
  rw [h, map_mul, hc', mul_one, hb]

theorem place_residue_card :
    Nat.card (ResidueField (v.adicCompletionIntegers K)) = Ideal.absNorm v.asIdeal := by
  rw [← Nat.card_congr (RingHom.quotientKerEquivOfSurjective
    (place_global_surjective v)).toEquiv, place_global_kernel, Ideal.absNorm_apply,
    Submodule.cardQuot_apply]

noncomputable def placeResidueFintype : Fintype (ResidueField (v.adicCompletionIntegers K)) :=
  @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero ((place_residue_card v).trans_ne
    (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨_,mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)))

end Manin
