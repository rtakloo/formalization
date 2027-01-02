import Manin.UnitaryContactCutoffRemoval
import Manin.UnitaryEntropyCardinality

/-! Provisional A155. §§30, 32, v1 lines 7050–7102 and 7518–7529.
The open application is on the original Raw58 sample with the slot laws of
Contact62.slot_laws. It must identify the full prefix, chronological refinement
and observed test with Canonical.firstPages, refined and testAt. The per-block
estimate follows the local hstage argument in entropy_gain_union before the
cardinality comparison: entropy_gain_stage uses stage_replay and stage_law,
then event_iff, global_event and marginal58 transport the event.
It requires Applicable at every cut. In the arithmetic model
this uses the frame hypotheses, KernelFix and injectivity of the rank.
Here we transport the ratios on the entire sample, then take the union and
apply the matrix bound and the unrestricted last-contact weights. -/

namespace Manin

open Finset Real
open scoped Classical

variable {Ω K C J : Type} [Fintype Ω] [DecidableEq K]

/-- Relative weight of the observed value in its label fiber. This uses the
same numerator and denominator as the generic entropy refinement estimate. -/
noncomputable def unitaryRefinementRelative (w : Ω → ℝ) (label : Ω → C)
    (test : Ω → K) (ω : Ω) : ℝ :=
  (∑ z ∈ univ.filter (fun z ↦ label z = label ω), if test z = test ω then w z else 0) /
    ∑ z ∈ univ.filter (fun z ↦ label z = label ω), w z

/-- Strict growth at a single cut of the original sample. -/
def unitaryRefinementEvent (w : Ω → ℝ) (coarse : Ω → C) (fine : Ω → J)
    (test : Ω → K) (t : ℝ) (ω : Ω) : Prop :=
  exp t * unitaryRefinementRelative w coarse test ω < unitaryRefinementRelative w fine test ω

/-- Open per-block estimate from Proposition 30.2 for a specified replay and
its labels. The input is local to these labels and the original law. -/
def UnitaryRefinementEstimate [Fintype K] (T : ℕ) (w : Ω → ℝ) (coarse : Ω → C)
    (fine : Ω → J) (test : Ω → K) : Prop :=
  (∀ ω, 0 ≤ w ω) → (∑ ω, w ω) = 1 → 0 < T → ∀ t : ℝ, 0 < t →
    (∑ ω, if unitaryRefinementEvent w coarse fine test t ω then w ω else 0) ≤
      192 * log (2 * (Fintype.card K : ℝ)) / (T * t * min t 1)

section Ratios

variable {R : Type} [DecidableEq R] {m : ℕ} {P : Fin m → Type}

/-- Equality of the three labels on each fiber suffices. In particular
the chronological label need only encode the strictly later residues. -/
structure UnitaryRefinementLabels (record : Ω → R) (residue : Ω → Fin m → K)
    (project : ∀ b, R → P b) (b : Fin m) (coarse : Ω → C) (fine : Ω → J)
    (test : Ω → K) : Prop where
  coarse_eq : ∀ z ω, coarse z = coarse ω ↔ project b (record z) = project b (record ω)
  future : ∀ z ω, fine z = fine ω ↔
    record z = record ω ∧ ∀ c : Fin m, b.val + 1 ≤ c.val → residue z c = residue ω c
  observed : ∀ ω, test ω = residue ω b

/-- Both sampled ratios agree without any assumption on fiber positivity.
The numerator of the fine ratio adds the current residue to the suffix. -/
theorem unitary_residue_refinement_ratios (w : Ω → ℝ) (record : Ω → R)
    (residue : Ω → Fin m → K) (project : ∀ b, R → P b) (b : Fin m)
    (coarse : Ω → C) (fine : Ω → J) (test : Ω → K)
    (h : UnitaryRefinementLabels record residue project b coarse fine test) (ω : Ω) :
    unitaryRefinementRelative w coarse test ω =
      unitaryResidueMu w record residue project (record ω) b (residue ω b) ∧
    unitaryRefinementRelative w fine test ω =
      unitaryResidueMuPlus w record residue (record ω) (residue ω) b (residue ω b) := by
  simp only [unitaryRefinementRelative, unitaryResidueMu, unitaryResidueMuPlus,
    unitaryResidueSuffixWeight, Function.update_eq_self, ← sum_filter, filter_filter,
    h.coarse_eq, h.future, h.observed, true_and]
  refine congrArg (fun s : Finset Ω ↦ (∑ z ∈ s, w z) /
    ∑ z ∈ univ.filter (fun z ↦ record z = record ω ∧
      ∀ c : Fin m, b.val + 1 ≤ c.val → residue z c = residue ω c), w z) ?_
  ext z
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨hr, hf⟩, hb⟩
    refine ⟨hr, fun c hc ↦ ?_⟩
    by_cases he : c = b
    · subst c
      exact hb
    exact hf c (by omega)
  · exact fun ⟨hr, hf⟩ ↦ ⟨⟨hr, fun c hc ↦ hf c (by omega)⟩, hf b le_rfl⟩

/-- The arithmetic exceptional event is exactly the union of the strict
single-cut events, including on samples of weight zero. -/
theorem unitary_residue_refinement_failure_iff (w : Ω → ℝ) (record : Ω → R)
    (residue : Ω → Fin m → K) (project : ∀ b, R → P b)
    {U V : Fin m → Type} (coarse : ∀ b, Ω → U b) (fine : ∀ b, Ω → V b)
    (test : Fin m → Ω → K)
    (h : ∀ b, UnitaryRefinementLabels record residue project b (coarse b) (fine b) (test b))
    (t : ℝ) (ω : Ω) :
    unitaryResidueRefinementFailure w record residue project t ω ↔
      ∃ b, unitaryRefinementEvent w (coarse b) (fine b) (test b) t ω := by
  apply exists_congr
  intro b
  obtain ⟨hc, hf⟩ := unitary_residue_refinement_ratios w record residue project b
    (coarse b) (fine b) (test b) (h b) ω
  rw [unitaryRefinementEvent, hc, hf]

end Ratios

variable {m T f N : ℕ} {Q t : ℝ} {R : Type} [DecidableEq R] [Fintype K]
    {P U V : Fin m → Type}

/-- The union over cuts at one prime costs a factor of the number of blocks. -/
theorem unitary_residue_refinement_mass (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (hwSum : ∑ ω, w ω = 1) (record : Ω → R) (residue : Ω → Fin m → K)
    (project : ∀ b, R → P b) (coarse : ∀ b, Ω → U b) (fine : ∀ b, Ω → V b)
    (test : Fin m → Ω → K)
    (hlabels : ∀ b, UnitaryRefinementLabels record residue project b (coarse b) (fine b) (test b))
    (hest : ∀ b, UnitaryRefinementEstimate T w (coarse b) (fine b) (test b))
    (hT : 0 < T) (ht : 0 < t) (hcard : log (2 * (Fintype.card K : ℝ)) ≤
      (1 + (f : ℝ) * (N : ℝ) ^ 2) * log (2 * Q)) :
    (∑ ω, w ω * if unitaryResidueRefinementFailure w record residue project t ω then 1
      else 0) ≤ (m : ℝ) * 192 * (1 + (f : ℝ) * (N : ℝ) ^ 2) * log (2 * Q) /
        (T * t * min t 1) := by
  let event (b : Fin m) := unitaryRefinementEvent w (coarse b) (fine b) (test b) t
  let g (b : Fin m) (ω : Ω) := if event b ω then w ω else 0
  calc
    _ ≤ ∑ ω, ∑ b, g b ω := by
      refine sum_le_sum fun ω _ ↦ ?_
      have hn (b) : 0 ≤ g b ω := by unfold g; split <;> simp [hw]
      rw [unitary_residue_refinement_failure_iff w record residue project coarse fine test
        hlabels, mul_ite, mul_one, mul_zero]
      split
      · rename_i h
        obtain ⟨b, hb⟩ := h
        simpa only [g, event, if_pos hb] using
          single_le_sum (fun c _ ↦ hn c) (mem_univ b)
      · exact sum_nonneg fun b _ ↦ hn b
    _ ≤ ∑ _b : Fin m, 192 * ((1 + (f : ℝ) * (N : ℝ) ^ 2) * log (2 * Q)) /
        (T * t * min t 1) := by
      rw [sum_comm]
      refine sum_le_sum fun b _ ↦ (hest b hw hwSum hT t ht).trans ?_
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num))
        (by positivity)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The E input of A141 under the original prime, last-contact and block laws.
The matrix injection is required at each prime in the dyadic window. -/
theorem unitary_residue_refinement_bound {I : Type} [Fintype I]
    {L K R : I → Type} [∀ i, Fintype (L i)] [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)]
    [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)] {P U V : I → Fin m → Type}
    (w : Ω → ℝ) (v : I → ℝ) (ξ : ∀ i, L i → ℝ) (record : ∀ i, Ω → R i)
    (residue : ∀ i, Ω → Fin m → K i) (project : ∀ i b, R i → P i b)
    (coarse : ∀ i b, Ω → U i b) (fine : ∀ i b, Ω → V i b) (test : ∀ i, Fin m → Ω → K i)
    (q : I → ℕ) (ρ : ∀ i, K i → Matrix (Fin N) (Fin N) (ZMod (q i ^ f)))
    (hρ : ∀ i, Function.Injective (ρ i)) (hQ : 1 ≤ Q)
    (hlo : ∀ i, Q ≤ (q i : ℝ)) (hhi : ∀ i, (q i : ℝ) < 2 * Q)
    (hw : ∀ ω, 0 ≤ w ω) (hwSum : ∑ ω, w ω = 1)
    (hv : ∀ i, 0 ≤ v i) (hvSum : ∑ i, v i = 1)
    (hξ : ∀ i a, 0 ≤ ξ i a) (hξSum : ∀ i, ∑ a, ξ i a = 1)
    (hlabels : ∀ i b, UnitaryRefinementLabels (record i) (residue i) (project i) b
      (coarse i b) (fine i b) (test i b))
    (hest : ∀ i b, UnitaryRefinementEstimate T w (coarse i b) (fine i b) (test i b))
    (hT : 0 < T) (ht : 0 < t) :
    unitaryLastMass w v ξ (fun i ω _ ↦ unitaryResidueRefinementFailure w (record i)
      (residue i) (project i) t ω) ≤
      (m : ℝ) * 192 * (1 + (f : ℝ) * (N : ℝ) ^ 2) * log (2 * Q) / (T * t * min t 1) := by
  let E := (m : ℝ) * 192 * (1 + (f : ℝ) * (N : ℝ) ^ 2) * log (2 * Q) /
    (T * t * min t 1)
  calc
    _ ≤ ∑ i, v i * ∑ a, ξ i a * E := by
      refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left ?_ (hξ i a)) (hv i)
      exact unitary_residue_refinement_mass w hw hwSum (record i) (residue i) (project i)
        (coarse i) (fine i) (test i) (hlabels i) (hest i) hT ht
        (unitary_entropy_log_card hQ (hlo i) (hhi i) (ρ i) (hρ i))
    _ = E := by simp only [← sum_mul, hξSum, hvSum, one_mul]

end Manin
