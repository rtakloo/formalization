import Manin.UnitaryResidueDomination
import Manin.UnitaryAdmissibleContact

/-! Provisional A141. §§30, 32, v1 lines 7050–7067, 7105–7140, 7380–7394,
7403–7410, 7447–7466 and 7488–7529. The law of the block tuple is fixed before
the choice of last contact. Only the good-record comparison is made separately
at each prime. The two error masses use the joint law. -/

namespace Manin

open Finset Real
open scoped Classical

variable {Ω I : Type} [Fintype Ω] [Fintype I] {L : I → Type} [∀ i, Fintype (L i)]

/-- The unrestricted (LC) average over the prime, last contact and block tuple. -/
noncomputable def unitaryLastAverage (w : Ω → ℝ) (v : I → ℝ) (ξ : ∀ i, L i → ℝ)
    (test : ∀ i, Ω → L i → ℝ) : ℝ :=
  ∑ i, v i * ∑ a, ξ i a * ∑ ω, w ω * test i ω a

/-- Joint mass under (LC), without renormalizing after a restriction. -/
noncomputable def unitaryLastMass (w : Ω → ℝ) (v : I → ℝ) (ξ : ∀ i, L i → ℝ)
    (event : ∀ i, Ω → L i → Prop) : ℝ :=
  unitaryLastAverage w v ξ (fun i ω a ↦ if event i ω a then 1 else 0)

section Residues

variable {R K S : Type} {m : ℕ} {P : Fin m → Type}
    [DecidableEq R] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]

/-- The event `𝒢` of §30, before the refinement test. -/
def unitaryResidueRetained (w : Ω → ℝ) (record : Ω → R) (residue : Ω → Fin m → K)
    (project : ∀ b, R → P b) (red : K → S) (n : ℕ) (δ δ' q : ℝ) (ω : Ω) : Prop :=
  ∀ b, let μ := unitaryResidueMu w record residue project (record ω) b
       red (residue ω b) ∉ unitaryResidueOmega n δ q red μ ∧
       q ^ (-δ') ≤ unitaryResidueMass n δ q red μ

/-- The union of the strict refinement failures in §30. -/
def unitaryResidueRefinementFailure (w : Ω → ℝ) (record : Ω → R) (residue : Ω → Fin m → K)
    (project : ∀ b, R → P b) (t : ℝ) (ω : Ω) : Prop :=
  ∃ b, exp t * unitaryResidueMu w record residue project (record ω) b (residue ω b) <
    unitaryResidueMuPlus w record residue (record ω) (residue ω) b (residue ω b)

private lemma residue_good_aux (w : Ω → ℝ) (record : Ω → R) (residue : Ω → Fin m → K)
    (project : ∀ b, R → P b) (red : K → S) (n : ℕ) (δ δ' q t : ℝ) (ω : Ω)
    (hret : unitaryResidueRetained w record residue project red n δ δ' q ω)
    (href : ¬unitaryResidueRefinementFailure w record residue project t ω) :
    unitaryResidueGood w record residue project (fun _ ↦ red) n δ δ' q t
      (record ω) (residue ω) :=
  fun b ↦ ⟨(hret b).1, (hret b).2, le_of_not_gt fun h ↦ href ⟨b, h⟩⟩

private lemma residue_mu_mass_aux (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (record : Ω → R)
    (residue : Ω → Fin m → K) (project : ∀ b, R → P b) (r : R)
    (hr : 0 < unitaryResiduePush record w r) (b : Fin m) :
    ∑ g, unitaryResidueMu w record residue project r b g = 1 := by
  let fiber := univ.filter (fun ω ↦ project b (record ω) = project b r)
  have hpos : 0 < ∑ ω ∈ fiber, w ω := by
    refine hr.trans_le (sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ ↦ hw ω)
    intro ω hω
    exact mem_filter.mpr ⟨mem_univ _, congrArg (project b) (mem_filter.mp hω).2⟩
  unfold unitaryResidueMu
  rw [← sum_div, sum_fiberwise fiber (fun ω ↦ residue ω b) w, div_self hpos.ne']

private lemma recorded_test_aux [Fintype R] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (record : Ω → R) (residue : Ω → Fin m → K) (project : ∀ b, R → P b)
    (red : K → S) (n : ℕ) (δ δ' q t : ℝ) (Φ : R → (Fin m → K) → ℝ)
    (hΦ : ∀ r x, 0 ≤ Φ r x) :
    (∑ ω, w ω * if unitaryResidueGood w record residue project (fun _ ↦ red) n δ δ' q t
      (record ω) (residue ω) then Φ (record ω) (residue ω) else 0) ≤
    exp (m * t) * ∑ r, unitaryResiduePush record w r * ∑ x,
      (∏ b, unitaryResidueNu n δ δ' q red (unitaryResidueMu w record residue project r b)
        (x b)) * Φ r x := by
  refine (unitary_residue_domination w hw record residue project (fun _ ↦ red)
    n δ δ' q t Φ hΦ).trans_eq (congrArg (exp (m * t) * ·) ?_)
  let f (r : R) := ∑ x, (∏ b, unitaryResidueNu n δ δ' q red
    (unitaryResidueMu w record residue project r b) (x b)) * Φ r x
  simp_rw [mul_comm (Φ _ _)]
  change ∑ ω, w ω * f (record ω) = ∑ r, unitaryResiduePush record w r * f r
  rw [← sum_fiberwise univ record (fun ω ↦ w ω * f (record ω))]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [unitaryResiduePush, sum_mul]
  exact sum_congr rfl fun ω hω ↦ by rw [(mem_filter.mp hω).2]

private lemma recorded_contact_aux [Fintype R] {A : Type} [Fintype A]
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (record : Ω → R) (residue : Ω → Fin m → K)
    (project : ∀ b, R → P b) (red : K → S) (n : ℕ) (δ δ' q t : ℝ)
    (ξ : A → ℝ) (hξ : ∀ a, 0 ≤ ξ a) (Φ : R → A → (Fin m → K) → ℝ)
    (hΦ : ∀ r a x, 0 ≤ Φ r a x) :
    (∑ a, ξ a * ∑ ω, w ω * if unitaryResidueGood w record residue project (fun _ ↦ red)
      n δ δ' q t (record ω) (residue ω) then Φ (record ω) a (residue ω) else 0) ≤
    exp (m * t) * ∑ r, unitaryResiduePush record w r * ∑ a, ξ a * ∑ x,
      (∏ b, unitaryResidueNu n δ δ' q red (unitaryResidueMu w record residue project r b)
        (x b)) * Φ r a x := by
  refine (sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (recorded_test_aux w hw record
    residue project red n δ δ' q t (fun r ↦ Φ r a) (fun r ↦ hΦ r a)) (hξ a)).trans_eq ?_
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun r _ ↦ sum_congr rfl fun a _ ↦ sum_congr rfl fun x _ ↦ by ring

end Residues

private lemma restricted_test_aux (w : Ω → ℝ) (v : I → ℝ) (ξ : ∀ i, L i → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hv : ∀ i, 0 ≤ v i) (hξ : ∀ i a, 0 ≤ ξ i a)
    (hwSum : ∑ ω, w ω = 1) (hvSum : ∑ i, v i = 1) (hξSum : ∀ i, ∑ a, ξ i a = 1)
    (F discard failure : ∀ i, Ω → L i → Prop) (φ ψ : ∀ i, Ω → L i → ℝ)
    (M eφ D E : ℝ) (hM : 0 ≤ M) (heφ : 0 ≤ eφ) (hψ : ∀ i ω a, 0 ≤ ψ i ω a)
    (hφ : ∀ i ω a, F i ω a → φ i ω a ≤ M)
    (hcomp : ∀ i ω a, F i ω a → ¬discard i ω a → ¬failure i ω a → φ i ω a ≤ ψ i ω a + eφ)
    (hD : unitaryLastMass w v ξ discard ≤ D) (hE : unitaryLastMass w v ξ failure ≤ E) :
    unitaryLastAverage w v ξ (fun i ω a ↦ if F i ω a then φ i ω a else 0) ≤
      unitaryLastAverage w v ξ ψ + eφ + M * (D + E) := by
  let d (i : I) (ω : Ω) (a : L i) : ℝ := if discard i ω a then 1 else 0
  let e (i : I) (ω : Ω) (a : L i) : ℝ := if failure i ω a then 1 else 0
  have hpoint (i ω a) : (if F i ω a then φ i ω a else 0) ≤
      ψ i ω a + eφ + M * (d i ω a + e i ω a) := by
    have hnonneg := add_nonneg (hψ i ω a) heφ
    by_cases hf : F i ω a
    · rw [if_pos hf]
      by_cases hd : discard i ω a
      · simp only [d, if_pos hd]
        have he : 0 ≤ e i ω a := by unfold e; split <;> norm_num
        refine (hφ i ω a hf).trans (le_add_of_nonneg_of_le hnonneg ?_)
        exact le_mul_of_one_le_right hM (le_add_of_nonneg_right he)
      by_cases he : failure i ω a
      · simp only [d, e, if_neg hd, if_pos he, zero_add, mul_one]
        exact (hφ i ω a hf).trans (le_add_of_nonneg_left hnonneg)
      simpa only [d, e, if_neg hd, if_neg he, add_zero, mul_zero] using hcomp i ω a hf hd he
    rw [if_neg hf]
    exact add_nonneg hnonneg (mul_nonneg hM (add_nonneg
      (by unfold d; split <;> norm_num) (by unfold e; split <;> norm_num)))
  refine (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (sum_le_sum fun a _ ↦
    mul_le_mul_of_nonneg_left (sum_le_sum fun ω _ ↦
      mul_le_mul_of_nonneg_left (hpoint i ω a) (hw ω)) (hξ i a)) (hv i)).trans ?_
  have hbound := add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add hD hE) hM)
    (unitaryLastAverage w v ξ ψ + eφ)
  refine le_trans (le_of_eq ?_) hbound
  simp only [unitaryLastAverage, unitaryLastMass, d, e, mul_add, sum_add_distrib]
  simp only [mul_left_comm _ M, ← mul_sum, ← sum_mul, hwSum, hξSum, hvSum, one_mul]

/-- The finite cutoff removal of §32 for arbitrary restrictions of the joint last-contact law.
The frame comparison, Hecke bound and the two exceptional masses are inputs. -/
theorem unitary_contact_cutoff_removal (n f : ℕ) {δ δ' η : ℝ}
    (hδ : 0 < δ) (hδ' : 0 < δ') (hs : δ + δ' < 1 / 12) (hη : 0 < η) :
    ∃ N : ℕ, ∀ {m : ℕ}, N ≤ m → ∀ (Q C : ℝ), 2 ≤ Q → C ≤ Q →
      ∀ {Ω I : Type} [Fintype Ω] [Fintype I] {R K S L : I → Type} {P : I → Fin m → Type}
        [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
        [∀ i, Group (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
        [∀ i, Group (S i)] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
        [∀ i, Fintype (L i)] {A : ∀ i, L i → Type}
        [∀ i a, Fintype (A i a)] [∀ i a, MulAction (K i) (A i a)]
        (q : I → ℝ) (red : ∀ i, K i →* S i) (H : ∀ i, Subgroup (K i))
        [∀ i, (H i).Normal] [∀ i a, MulAction.IsPretransitive (H i) (A i a)]
        (w : Ω → ℝ) (v : I → ℝ) (ξ : ∀ i, L i → ℝ)
        (record : ∀ i, Ω → R i) (residue : ∀ i, Ω → Fin m → K i)
        (project : ∀ i b, R i → P i b) (y : ∀ i, R i → K i) (c : ∀ i a, A i a)
        (φplus : ∀ i, R i → ∀ a, A i a → ℝ)
        (F₀ F : ∀ i, Ω → L i → Prop) (φ : ∀ i, Ω → L i → ℝ) (t B eφ M D E : ℝ),
        (∀ i, Q ≤ q i) →
        (∀ i, (Fintype.card (K i) : ℝ) ≤ C * q i ^ ((n : ℝ) * f)) →
        (∀ i, UnitaryDyadicPair n (q i) η (red i)) →
        (∀ i, UnitaryDyadicTriple (q i) (H i)) →
        (∀ ω, 0 ≤ w ω) → (∑ ω, w ω) = 1 →
        (∀ i, 0 ≤ v i) → (∑ i, v i) = 1 →
        (∀ i a, 0 ≤ ξ i a) → (∀ i, ∑ a, ξ i a = 1) →
        (∀ i ω a, F i ω a → F₀ i ω a) →
        (∀ i ω a, 0 ≤ φ i ω a ∧ φ i ω a ≤ M) → (∀ i r a d, 0 ≤ φplus i r a d) →
        0 < t → 0 ≤ eφ → 0 ≤ M →
        (∀ i ω a, F₀ i ω a → φ i ω a ≤ φplus i (record i ω) a
          ((y i (record i ω) * unitaryContactProduct (residue i ω))⁻¹ • c i a) + eφ) →
        (∀ i r, ∑ a, ξ i a * ((∑ d, φplus i r a d) / Fintype.card (A i a)) ≤ B) →
        unitaryLastMass w v ξ (fun i ω a ↦ F i ω a ∧ ¬unitaryResidueRetained w (record i)
          (residue i) (project i) (red i) n δ δ' (q i) ω) ≤ D →
        unitaryLastMass w v ξ (fun i ω _ ↦ unitaryResidueRefinementFailure w (record i)
          (residue i) (project i) t ω) ≤ E →
        unitaryLastAverage w v ξ (fun i ω a ↦ if F i ω a then φ i ω a else 0) ≤
          exp (m * t) * (1 + 2 * Q ^ (-1 / 4 : ℝ)) * B + eφ + M * (D + E) := by
  obtain ⟨N, hadm⟩ := unitary_admissible_contact n f hδ hδ' hs hη
  refine ⟨N, ?_⟩
  intro m hm Q C hQ hC Ω I _ _ R K S L P _ _ _ _ _ _ _ _ _ A _ _ q red H _ _ w v ξ
    record residue project y c φplus F₀ F φ t B eφ M D E hq hsize hpair htriple hw hwSum
    hv hvSum hξ hξSum hsub hφ hplus _ht heφ hM hcomp hB hD hE
  let Φ (i : I) (r : R i) (a : L i) (x : Fin m → K i) :=
    φplus i r a ((y i r * unitaryContactProduct x)⁻¹ • c i a)
  let good (i : I) (ω : Ω) := unitaryResidueGood w (record i) (residue i) (project i)
    (fun _ ↦ red i) n δ δ' (q i) t (record i ω) (residue i ω)
  let ψ (i : I) (ω : Ω) (a : L i) : ℝ :=
    if good i ω then Φ i (record i ω) a (residue i ω) else 0
  have hψ (i ω a) : 0 ≤ ψ i ω a := by
    unfold ψ
    split
    · exact hplus i _ a _
    · exact le_rfl
  refine (restricted_test_aux w v ξ hw hv hξ hwSum hvSum hξSum F _ _ φ ψ M eφ D E hM heφ
    hψ (fun i ω a _ ↦ (hφ i ω a).2) ?_ hD hE).trans ?_
  · intro i ω a hf hd he
    have hg : good i ω := residue_good_aux w (record i) (residue i) (project i) (red i)
      n δ δ' (q i) t ω (of_not_not fun hr ↦ hd ⟨hf, hr⟩) he
    simp only [ψ, if_pos hg]
    exact hcomp i ω a (hsub i ω a hf)
  · refine add_le_add_right (add_le_add_right ?_ eφ) _
    rw [mul_assoc, ← one_mul (exp (m * t) * _)]
    nth_rw 1 [← hvSum]
    rw [sum_mul]
    refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hv i)
    refine (recorded_contact_aux w hw (record i) (residue i) (project i) (red i) n δ δ'
      (q i) t (ξ i) (hξ i) (Φ i) (fun r a _ ↦ hplus i r a _)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    exact hadm hm Q C hQ hC (R := R i) (K := fun _ ↦ K i) (S := fun _ ↦ S i)
      (L := fun _ ↦ L i) (D := fun _ ↦ A i) (fun _ ↦ q i) (fun _ ↦ red i) (fun _ ↦ H i)
      (unitaryResidueMu w (record i) (residue i) (project i)) (y i) (fun _ ↦ c i) (φplus i)
      (unitaryResiduePush (record i) w) (fun _ ↦ ξ i) B (fun _ ↦ hq i) (fun _ ↦ hsize i)
      (fun _ ↦ hpair i) (fun _ ↦ htriple i)
      (fun _ _ _ ↦ div_nonneg (sum_nonneg fun ω _ ↦ hw ω) (sum_nonneg fun ω _ ↦ hw ω))
      (fun r hr ↦ residue_mu_mass_aux w hw (record i) (residue i) (project i) r hr)
      (hplus i) (fun _ ↦ sum_nonneg fun ω _ ↦ hw ω)
      ((sum_fiberwise univ (record i) w).trans hwSum) (fun _ ↦ hξ i) (hB i)

end Manin
