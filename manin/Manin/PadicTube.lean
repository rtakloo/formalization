import Manin.PadicPartition
import Manin.PadicResidue
import Manin.ShellExceptional
import Manin.PadicEstimate

/-! Lemmas 6.2 and 6.3. A finite disjoint covering by raw product charts
and two point counts imply the mass formula and both normalized estimates. -/
namespace Manin
open MeasureTheory ProbabilityTheory Set

variable {p m d : ℕ} [hp : Fact p.Prime] {D P : Type*} [MeasurableSpace D] [Fintype P]
    [MeasurableSpace ℤ_[p]] [OpensMeasurableSpace ℤ_[p]] [MeasurableAdd ℤ_[p]]
    {μ : Measure D} {V : Set D} {f : D → ℚ_[p]} {T : P → Set D}
    {σ : Measure ℤ_[p]} [σ.IsAddLeftInvariant] [IsProbabilityMeasure σ]
    {A C : ℝ} {θ : AddChar ℚ_[p] ℂ}

theorem padic_tube_estimates (E : Finset P) (hm : 0 < m) (hlt : m < p)
    (hlarge : 2 * (2*C + 2) ≤ p) (ha : (2*A)^2 ≤ p)
    (hn : |(Fintype.card P : ℝ) - (p : ℝ) ^ (d - 1)| ≤
      A * (p : ℝ) ^ (d - 1) * Real.sqrt (p : ℝ)⁻¹)
    (hC : 0 ≤ C) (hb : (E.card : ℝ) ≤ C * (p : ℝ) ^ (d - 1) / p)
    (hθ : ∀ x, θ x = 1 ↔ ‖x‖ ≤ 1) (h1 : ∀ x, ‖θ x‖ = 1)
    (hV : V = ⋃ i, T i) (hd : Pairwise (fun i j => Disjoint (T i) (T j)))
    (hi : AEStronglyMeasurable (fun x => θ (f x)) (cond μ V))
    (h : ∀ i, PadicRaw σ μ f m d (T i) (i ∉ E)) :
    μ.real V = (Fintype.card P : ℝ) * ((p : ℝ) - 1) / (p : ℝ) ^ (d + 1) ∧
    (∀ u, (cond μ V).real {x | ‖f x - u‖ ≤ 1} ≤ (2*C + 2*m)/p) ∧
    ‖∫ x, θ (f x) ∂cond μ V‖ ≤ 1/2 := by
  obtain ⟨ht,he,hmass,hpoint⟩ := padic_partition E hV hd h
  classical
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 := zero_lt_one.trans hp1
  have hN := pow_pos hp0 (d - 1)
  have hpos := div_pos (sub_pos.mpr hp1) (pow_pos hp0 (d + 1))
  have hlo := shell_point_lower hp0 hN A ha hn
  letI : Nonempty P := Fintype.card_pos_iff.mp (Nat.cast_pos.mp ((half_pos hN).trans_le hlo))
  letI := isProbabilityMeasure_cond_tube hV hd ht hpos he
  have hint := (integrable_const (1 : ℝ)).mono' hi (Filter.Eventually.of_forall fun x =>
    (h1 (f x)).le)
  have hbad := shell_bad_probability hV hd ht hpos he hp0 hN hC E hb hlo
  exact ⟨hmass,padic_shell_estimates (T := T) (J := Eᶜ) hm hlt hlarge hθ h1
    (fun _ _ _ _ hne => hd hne) (fun i _ => ht i) hbad hint
    (fun i hi => hpoint i (Finset.mem_compl.mp hi))⟩

theorem nil_residue_of_raw {X G Z : Type*} [TopologicalSpace X] [Group G] [MeasurableSpace G]
    {S : G → C(X,X)} {R : Z → X → X} {χ : Z → ℂ} {l : Set (X → X)}
    {ω : Measure G} {U : Set G} {Q : Type} [Fintype Q] {g : G → ℚ_[p]}
    (E : Finset Q) (W : Q → Set G) (hm : 0 < m) (hlt : m < p)
    (hθ : ∀ x, θ x = 1 ↔ ‖x‖ ≤ 1) (h1 : ∀ x, ‖θ x‖ = 1)
    (hl : NilLayerAt S R χ l θ g (PadicInt.subring p).toAddSubgroup)
    (hU : U = ⋃ i, W i) (hd : Pairwise (fun i j => Disjoint (W i) (W j)))
    (hi : Integrable (fun x => θ (g x)) (cond ω U))
    (h : ∀ i, PadicRaw σ ω g m d (W i) (i ∉ E)) :
    NilResidue S R χ l ω U d m p (Fintype.card Q) E.card := by
  obtain ⟨ht,he,_,hpoint⟩ := padic_partition E hU hd h
  exact nil_residue_of_padic E W hm hlt hθ h1 hl hU hd ht he hi hpoint

end Manin
