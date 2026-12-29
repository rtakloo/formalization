import HilbertTTBoxCounting

/-! §27, lines 6184–6196. Average multiplicities of translates
of the half box and inject each fiber by taking differences. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation MeasureTheory
open scoped Classical nonZeroDivisors ENNReal
set_option maxHeartbeats 2000000

theorem tt_average_count {E G : Type} [MeasurableSpace E] [AddGroup G]
    [Countable G] [MeasurableSpace G] [AddAction G E] [MeasurableVAdd G E] {μ : Measure E}
    [VAddInvariantMeasure G E μ] {D U : Set E} (hd : IsAddFundamentalDomain G D μ)
    (hu : MeasurableSet U) (N : ℕ)
    (h : ∀ x : E, ∀ t : Finset G, (∀ g ∈ t, g +ᵥ x ∈ U) → t.card ≤ N) :
    μ U ≤ N * μ D := by
  let f := U.indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hu
  have he : μ U = ∫⁻ x, f x ∂μ := by simp [f,lintegral_indicator hu]
  rw [he,hd.lintegral_eq_tsum'',← lintegral_tsum (f:=fun (g : G) (x : E) => f (g +ᵥ x)) (fun g =>
    (hf.comp (measurable_const_vadd g)).aemeasurable)]
  refine le_trans (b:=∫⁻ _ in D, (N:ℝ≥0∞) ∂μ) (lintegral_mono fun x => ?_) (by simp)
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  have he' : (∑ g ∈ s, f (g +ᵥ x)) = ((s.filter fun g => g +ᵥ x ∈ U).card:ℝ≥0∞) := by
    simp [f,Set.indicator,sum_boole]
  rw [he']
  exact_mod_cast h x _ (fun _ hg => (mem_filter.mp hg).2)

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
local notation "M" => mixedEmbedding.mixedSpace F

theorem tt_centered_lower (I : Jˣ) (U : V → ℝ) (hu : ∀ v, 0 ≤ U v)
    (s : Finset F) (hs : ∀ x ∈ groupOf I.val, (∀ v, |a₀ x v| ≤ U v) → x ∈ s) :
    (∏ v, U v) ≤ (s.card:ℝ) * idealCov I := by
  let L := mixedEmbedding.idealLattice F I
  haveI : IsEmpty {j : V // j.IsComplex} :=
    Fintype.card_eq_zero_iff.mp (IsTotallyReal.nrComplexPlaces_eq_zero F)
  let B : Set M := Set.univ.pi (fun j => Set.Icc (0:ℝ) (U j.val)) ×ˢ Set.univ
  have hm : MeasurableSet B := (isClosed_set_pi (fun _ _ => isClosed_Icc)).measurableSet.prod
    MeasurableSet.univ
  have hv : volume B = ENNReal.ofReal (∏ v, U v) := by
    unfold B
    rw [Measure.volume_eq_prod,Measure.prod_prod,volume_pi,Measure.pi_pi,volume_pi,Measure.pi_univ]
    simp only [Real.volume_Icc,sub_zero,prod_of_isEmpty,mul_one]
    rw [ENNReal.ofReal_prod_of_nonneg (fun v _ => hu v)]
    let e : {j : V // j.IsReal} ≃ V :=
      ⟨Subtype.val,fun v => ⟨v,IsTotallyReal.isReal v⟩,fun _ => rfl,fun _ => rfl⟩
    exact Fintype.prod_equiv e _ _ (fun _ => rfl)
  have hd := ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ L) (volume : Measure M)
  haveI : MeasurableVAdd L M := (inferInstance : MeasurableVAdd L.toAddSubgroup M)
  haveI : VAddInvariantMeasure L M volume :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup M volume)
  have hcount (x : M) (t : Finset L) (ht : ∀ g ∈ t, g +ᵥ x ∈ B) : t.card ≤ s.card := by
    rcases t.eq_empty_or_nonempty with rfl|⟨b,hb⟩
    · simp
    choose y hy he using fun g : L => (mixedEmbedding.mem_idealLattice F I).mp (g-b).property
    apply card_le_card_of_injOn y
    · intro g hg
      apply hs _ (hy g)
      intro v
      let w : {j : V // j.IsReal} := ⟨v,IsTotallyReal.isReal v⟩
      have h1 : 0 ≤ g.val.1 w + x.1 w ∧ g.val.1 w + x.1 w ≤ U v :=
        (ht g hg).1 w (Set.mem_univ _)
      have h2 : 0 ≤ b.val.1 w + x.1 w ∧ b.val.1 w + x.1 w ≤ U v :=
        (ht b hb).1 w (Set.mem_univ _)
      have he' : a₀ (y g) v = g.val.1 w - b.val.1 w :=
        congrArg (fun z : M => z.1 w) (he g)
      rw [he',abs_le]
      constructor <;> linarith
    · intro g _ k _ heq
      exact sub_left_injective (b:=b) (Subtype.ext ((he g).symm.trans
        ((congrArg (mixedEmbedding F) heq).trans (he k))))
  have h := tt_average_count hd hm s.card hcount
  rw [hv] at h
  rw [← covolume_real,ZLattice.covolume_eq_measure_fundamentalDomain L volume hd]
  have hf := (Bornology.IsBounded.measure_lt_top
    (ZSpan.fundamentalDomain_isBounded (Basis.ofZLatticeBasis ℝ L (Module.Free.chooseBasis ℤ L))) (μ:=volume)).ne
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hf) h
  rw [ENNReal.toReal_ofReal (prod_nonneg fun i _ => hu i),ENNReal.toReal_mul,
    ENNReal.toReal_natCast] at h'
  exact h'

theorem tt_centered_dual (I : Jˣ) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : V → ℝ, (∀ v, 0 ≤ U v) →
    ∃ s : Finset F, (∀ x, x ∈ s ↔
      (∀ a ∈ groupOf I.val, ∃ n : ℤ, (n:ℚ) = Algebra.trace ℚ F (x*a)) ∧
      ∀ v, |a₀ x v| ≤ U v) ∧
      (∏ v, U v) ≤ (s.card:ℝ) * C ∧ (s.card:ℝ) ≤ 1 + C * ∏ v, U v := by
  let D : Jˣ := Units.mk0 _ (FractionalIdeal.dual_ne_zero ℤ ℚ I.ne_zero)
  obtain ⟨A,ha,h⟩ := tt_lattice_symmetric D.val
  refine ⟨max A (idealCov D),ha.trans_le (le_max_left _ _),?_⟩
  intro U hu
  obtain ⟨s,hs,hb⟩ := h U hu
  refine ⟨s,?_,?_,hb.trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (prod_nonneg fun v _ => hu v)) _)⟩
  · intro x
    rw [hs,← dual_iff]
    rfl
  · exact (tt_centered_lower D U hu s (fun x hx hv => (hs x).mpr ⟨hx,hv⟩)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

end QuadraticTwists.Hilbert.Hecke
