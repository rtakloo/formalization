import HilbertMixedPlancherelFinite

/-! §28, lines 6687–6705. The fixed conductor bound controls both local
integrals. The selected set is null measurable by thresholding one test. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Set
open scoped Classical
set_option maxHeartbeats 1000000

theorem harmonic_local_error {X : Type} [MeasurableSpace X] {μ : Measure X}
    {S T : Set X} (hs : NullMeasurableSet S μ) (hst : S ⊆ T) (ht : μ T < ⊤)
    {f : X → ℝ} (hi : Integrable f μ) (c δ : ℝ) (hδ : 0 ≤ δ)
    (hf : ∀ x, x ∉ T → f x = 0)
    (ha : ∀ x, |f x - (if x ∈ S then c else 0)| ≤ δ) :
    dist (∫ x, f x ∂μ) (c * μ.real S) ≤ δ * μ.real T := by
  obtain ⟨U,hu,he⟩ := hs
  let V := toMeasurable μ T
  have hv := measurableSet_toMeasurable μ T
  have hm : μ V = μ T := measure_toMeasurable T
  have hn : μ U = μ S := (measure_congr he).symm
  have hu' : Integrable (U.indicator (fun _ => c)) μ :=
    (integrable_indicator_iff hu).mpr (integrableOn_const.mpr (Or.inr (by rw [hn]; exact (measure_mono hst).trans_lt ht)))
  have hv' : Integrable (V.indicator (fun _ => δ)) μ :=
    (integrable_indicator_iff hv).mpr (integrableOn_const.mpr (Or.inr (by rw [hm]; exact ht)))
  have aux : ∀ᵐ x ∂μ, ‖f x - U.indicator (fun _ => c) x‖ ≤ V.indicator (fun _ => δ) x := by
    filter_upwards [he] with x hx
    have e : x ∈ S ↔ x ∈ U := iff_of_eq hx
    by_cases tx : x ∈ T
    · rw [indicator_of_mem (show x ∈ V from subset_toMeasurable μ T tx),Real.norm_eq_abs]
      simpa only [indicator,← e] using ha x
    have ux := mt e.mpr (mt (@hst x) tx)
    rw [hf x tx,indicator_of_not_mem ux,sub_zero,norm_zero]
    exact indicator_nonneg (fun _ _ => hδ) _
  have hb := norm_integral_le_of_norm_le hv' aux
  rw [integral_sub hi hu',integral_indicator_const _ hu,integral_indicator_const _ hv,
    smul_eq_mul,smul_eq_mul,Measure.real,Measure.real,hn,hm,mul_comm _ c,mul_comm _ δ] at hb
  rw [dist_eq_norm]
  exact hb

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
attribute [local instance] localMeas localBorel localProper hHaar
variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
    (D : MixedFamily w L) (hc : BallConductor (F:=F) w τ d)
include hc in
theorem harmonic_local_limits (twist : L.D.Ω → L.D.Ω) (r c : ℕ) (J : JointLabel → Prop)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hd : Tendsto δ atTop (𝓝 0))
    (tests : ∀ n, localTestConclusion L.D D.label L.h twist r c J (δ n)) :
    let S := {x | J (twistPair D.label twist x)}
    let T := {x | (D.label x).1 ≤ max 2 (c+2*r)}
    ∃ B : ℕ → SpectralTest L.D L.h,
    NullMeasurableSet S L.pl ∧ S ⊆ T ∧ L.pl T < ⊤ ∧
    (∀ n x, (0 ≤ (B n).A x ∧ (B n).A x ≤ 1) ∧
      (x ∉ T → (B n).A x = 0) ∧ |(B n).A x - (if x ∈ S then 1 else 0)| ≤ δ n) ∧
    Tendsto (fun n => ∫ x, (B n).A x ∂L.pl) atTop (𝓝 (L.pl.real S)) ∧
    ∀ ε : ℝ, (∀ x ∈ S, labelSign (D.label x).2 = ε) →
    Tendsto (fun n => ∫ x, (B n).A x * labelSign (D.label x).2 ∂L.pl)
      atTop (𝓝 (ε * L.pl.real S)) := by
  intro S T
  choose B hB using fun n => extract_spectral_test L.D D.label L.h twist (tests n)
  have hi n := (spectral_real L.D L.h L.pl L.H.unit L.hp (B n)).1
  have ht : L.pl T < ⊤ := conductor_measure L.D D.label L.h L.pl L.hp w L.ψ L.P L.H
    D.x D.family (place_normalized_character w L hc) _
  have hz (n x) (hx : x ∉ T) : (B n).A x = 0 := by
    by_contra h
    exact hx (mem_labels.mp (Finset.mem_product.mp ((hB n x).2.2.2 h)).1)
  have ha (n x) : |(B n).A x - (if x ∈ S then 1 else 0)| < δ n := (hB n x).2.2.1
  obtain ⟨m,hm⟩ := (hd.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)).exists
  have eq : S = {x | 1/2 < (B m).A x} := by
    ext x
    have h := ha m x
    by_cases hx : x ∈ S
    · rw [if_pos hx] at h
      exact iff_of_true hx (show 1/2 < (B m).A x by linarith [(abs_lt.mp h).1])
    rw [if_neg hx] at h
    exact iff_of_false hx (show ¬ 1/2 < (B m).A x by linarith [(abs_lt.mp h).2])
  have hs : NullMeasurableSet S L.pl := by
    rw [eq]
    exact aestronglyMeasurable_const.nullMeasurableSet_lt (hi m).aestronglyMeasurable
  have sub : S ⊆ T := by
    intro x hx
    rw [eq] at hx
    change 1/2 < (B m).A x at hx
    by_contra hn
    rw [hz m x hn] at hx
    norm_num at hx
  refine ⟨B,hs,sub,ht,fun n x => ⟨⟨(hB n x).1,(hB n x).2.1⟩,hz n x,(ha n x).le⟩,?_,?_⟩
  · refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [((hd.mul_const (L.pl.real T)).eventually_lt_const
      (by simpa : 0 * L.pl.real T < ε))] with n hn
    have h := harmonic_local_error hs sub ht (hi n) 1 (δ n) (hδ n) (hz n) (fun x => (ha n x).le)
    rw [one_mul] at h
    exact h.trans_lt hn
  intro ε he
  have hi' (n) : Integrable (fun x => (B n).A x * labelSign (D.label x).2) L.pl := by
    let M : TracePlace w τ d := { L with B := B n }
    have h := (mixed_weyl_scalar w M D.family D.unram hc).1
    simp only [← Complex.ofReal_mul] at h
    simpa only [Complex.ofReal_re] using h.re
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  filter_upwards [((hd.mul_const (L.pl.real T)).eventually_lt_const
    (by simpa : 0 * L.pl.real T < η))] with n hn
  refine lt_of_le_of_lt (harmonic_local_error hs sub ht (hi' n) ε (δ n) (hδ n)
    (fun x hx => by rw [hz n x hx,zero_mul]) ?_) hn
  intro x
  have h : |labelSign (D.label x).2| = 1 := by
    unfold labelSign
    split <;> simp
  by_cases hx : x ∈ S
  · rw [if_pos hx,← he x hx,← sub_one_mul,abs_mul,h,mul_one]
    simpa only [if_pos hx] using (ha n x).le
  rw [if_neg hx,sub_zero,abs_mul,h,mul_one]
  simpa only [if_neg hx,sub_zero] using (ha n x).le

end QuadraticTwists.Hilbert.Hecke
