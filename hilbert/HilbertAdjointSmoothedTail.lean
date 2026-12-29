import HilbertAdjointMellinSeries
import HilbertAdjointSharpCutoff

/-! §29, lines 6956–6959. Count all divisors by their exponent
vectors and transfer the exponential tail to the Mellin series. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real Filter Topology IsDedekindDomain
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "I" => Ideal (𝓞 F)
local notation "N" => Ideal.absNorm
variable (E : Finset (FinitePlace F)) (a : FinitePlace F → ℂˣ)

theorem adjoint_divisor_cap (ha : ∀ w ∉ E, ‖(a w:ℂ)‖ = 1) (b : I) (hb : b ≠ 0) :
    ∃ t : Finset I, (∀ d, d ∈ t ↔ d ∣ b) ∧
      ‖wwEulerCoeff E (fun w => (a w:ℂ)) b‖ ≤ t.card := by
  let Y := (N b : ℝ)
  let k := heckeExponents (S:=∅) (K:=Y) b
  have he : idealIndex k = b :=
    ww_away_index ((awayIdeals_mem _).mpr ⟨hb,le_rfl,by simp⟩)
  let T := Fintype.piFinset (fun q => range (k q + 1))
  have inj : Function.Injective (idealIndex (S:=∅) (X:=Y) (F:=F)) := by
    intro u v h
    exact funext fun i => le_antisymm ((idealIndex_dvd u v).mp (dvd_of_eq h) i)
      ((idealIndex_dvd v u).mp (dvd_of_eq h.symm) i)
  refine ⟨T.image idealIndex,?_,?_⟩
  · intro d
    rw [mem_image]
    constructor
    · rintro ⟨u,hu,rfl⟩
      rw [← he,idealIndex_dvd]
      exact fun q => Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hu q))
    intro hd
    have hn : d ≠ 0 := ne_zero_of_dvd_ne_zero hb hd
    have hl : (N d:ℝ) ≤ Y :=
      Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero
        (mt Ideal.absNorm_eq_zero_iff.mp hb)) (map_dvd N hd))
    let u := heckeExponents (S:=∅) (K:=Y) d
    have hu : idealIndex u = d :=
      ww_away_index ((awayIdeals_mem _).mpr ⟨hn,hl,by simp⟩)
    refine ⟨u,Fintype.mem_piFinset.mpr ?_,hu⟩
    rw [← hu,← he,idealIndex_dvd] at hd
    exact fun q => mem_range.mpr (Nat.lt_succ_of_le (hd q))
  rw [card_image_of_injective _ inj,← he,hecke_index_product _ (wwEulerCoeff_one _ _)
    (wwEulerCoeff_mul _ _),norm_prod]
  unfold T
  rw [Fintype.card_piFinset,Nat.cast_prod]
  refine prod_le_prod (fun _ _ => norm_nonneg _) fun q _ => ?_
  have eq : (goodPlace q).maximalIdeal.asIdeal = q.val :=
    congrArg HeightOneSpectrum.asIdeal (FinitePlace.maximalIdeal_mk (goodPrime q))
  rw [← eq,wwEulerCoeff_pow,wwEulerFactor,card_range]
  split_ifs with h
  · simp
  rw [← satake_laurent _ (a _).ne_zero]
  unfold satakeSum
  refine (norm_sum_le _ _).trans ?_
  simp [norm_mul,norm_pow,ha _ h]

theorem adjoint_smoothed_truncation (K : ℝ) :
    let S := mixedPrimeSet E
    let l := wwEulerCoeff E (fun w => (a w:ℂ))
    HasSum (fun b : adjointAway S =>
      adjointSmoothedTerm E a (K^(1/16:ℝ)) b - adjointTail S K l b.val)
      (∑ b ∈ awayIdeals S (K^(1/8:ℝ)), adjointSmoothCoeff K b * l (b^2)) := by
  intro S l
  let T := awayIdeals S (K^(1/8:ℝ))
  let t := T.subtype (fun b => b ≠ 0 ∧ ∀ p ∈ S, ¬p ∣ b)
  let f := fun b : adjointAway S => adjointSmoothedTerm E a (K^(1/16:ℝ)) b -
    adjointTail S K l b.val
  have h (b : adjointAway S) : b ∈ t ↔ (N b.val:ℝ) ≤ K^(1/8:ℝ) := by
    unfold t T
    rw [mem_subtype,awayIdeals_mem]
    exact ⟨fun e => e.2.1,fun e => ⟨b.property.1,e,b.property.2⟩⟩
  have heq : (∑ b ∈ t, f b) = ∑ b ∈ T, adjointSmoothCoeff K b * l (b^2) := by
    refine sum_bij (fun b _ => b.val) (fun _ hb => mem_subtype.mp hb)
      (fun _ _ _ _ e => Subtype.ext e) ?_ ?_
    · intro b hb
      obtain ⟨h0,_,hp⟩ := (awayIdeals_mem _).mp hb
      exact ⟨⟨b,h0,hp⟩,mem_subtype.mpr hb,rfl⟩
    intro b hb
    unfold f adjointTail adjointSmoothedTerm adjointSmoothCoeff l
    rw [if_neg (fun u => (not_lt.mpr ((h b).mp hb)) u.1),sub_zero,neg_div,Complex.ofReal_div,
      Complex.ofReal_natCast]
    ring
  change HasSum f (∑ b ∈ T, adjointSmoothCoeff K b * l (b^2))
  rw [← heq]
  apply hasSum_sum_of_ne_finset_zero
  intro b hb
  have hu := lt_of_not_ge (mt (h b).mpr hb)
  unfold f adjointTail adjointSmoothedTerm l
  rw [if_pos ⟨hu,b.property.2⟩,neg_div,sub_self]

theorem adjoint_smoothed_tail (C : ℝ)
    (count : ∀ Y : ℝ, 1 ≤ Y → ((awayIdeals (F:=F) ∅ Y).card:ℝ) ≤ C * Y) :
    ∃ D : ℝ, Tendsto (fun K : ℝ => D * exp (-(1/2)*K^(1/16:ℝ))) atTop (𝓝 0) ∧
    ∀ᶠ K : ℝ in atTop, ∀ a : FinitePlace F → ℂˣ, (∀ w ∉ E, ‖(a w:ℂ)‖ = 1) →
      let S := mixedPrimeSet E
      let f := adjointSmoothedTerm (S:=S) E a (K^(1/16:ℝ))
      Summable f ∧
      ‖(∑' b, f b) - ∑ b ∈ awayIdeals S (K^(1/8:ℝ)), adjointSmoothCoeff K b *
        wwEulerCoeff E (fun w => (a w:ℂ)) (b^2)‖ ≤ D * exp (-(1/2)*K^(1/16:ℝ)) := by
  have hc : 0 ≤ C := by simpa using (Nat.cast_nonneg _).trans (count 1 le_rfl)
  obtain ⟨D,hD⟩ := adjoint_exponential_tail C hc count
  refine ⟨D,?_,?_⟩
  · have hr := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)
    have ht := tendsto_exp_atBot.comp (hr.const_mul_atTop_of_neg (by norm_num : -(1/2:ℝ) < 0))
    simpa using ht.const_mul D
  filter_upwards [hD] with K hk
  intro a ha S f
  let l := wwEulerCoeff E (fun w => (a w:ℂ))
  obtain ⟨ht,hu⟩ := hk S l (fun b hb _ => adjoint_divisor_cap E a ha _ (pow_ne_zero 2 hb))
  let g := fun b : adjointAway S => adjointTail S K l b.val
  have hg : Summable g := ht.comp_injective Subtype.val_injective
  have H := adjoint_smoothed_truncation E a K
  dsimp only at H
  have hf : Summable f := by
    refine (H.summable.add hg).congr ?_
    intro b
    exact sub_add_cancel _ _
  refine ⟨hf,?_⟩
  rw [← H.tsum_eq]
  change ‖(∑' b, f b) - ∑' b, (f b - g b)‖ ≤ _
  rw [hf.tsum_sub hg,sub_sub_cancel]
  refine (norm_tsum_le_tsum_norm hg.norm).trans (le_trans ?_ hu)
  exact hg.norm.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
    (fun _ _ => norm_nonneg _) (fun _ => le_rfl) ht.norm

end QuadraticTwists.Hilbert.Hecke
