import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Provisional A149. arXiv:2612.37749v1, §28, lines 6535–6549 and 6591–6633.
For one removed slot, charge the meeting of distinct translates to a fixed
geometric component cover. The remaining insertions give stabilizer ratios.
The list, geometric estimates, residual frames and lower-dimensional bounds
are inputs. Both sums use the original laws on the other slots. -/

namespace Manin

open Finset Real
open scoped Classical

variable {G H X E W : Type} [Group G] [Group H] {K : Subgroup G}

/-- The translate by the inverse of the insertion, written as a preimage for
the right action. -/
def unitaryWholeTranslate (act : X → G → X) (V : Set X) (h : G) : Set X :=
  {x | act x h ∈ V}

/-- Equality of the two inverse translates gives the ratio in the right
stabilizer. The good-place reduction is defined on the subgroup containing
the insertions. -/
theorem unitary_whole_translate_ratio (act : X → G → X)
    (hone : ∀ x, act x 1 = x) (hmul : ∀ x g h, act (act x g) h = act x (g * h))
    (V : Set X) (red : K →* H) (h₀ h : K)
    (heq : unitaryWholeTranslate act V h₀ = unitaryWholeTranslate act V h) :
    (∀ x, act x (↑(h₀⁻¹ * h) : G) ∈ V ↔ x ∈ V) ∧
      (red h₀ = red h → h₀⁻¹ * h ∈ red.ker) := by
  constructor
  · intro x
    have hx := Set.ext_iff.mp heq (act x (↑h₀ : G)⁻¹)
    change act (act x (↑h₀ : G)⁻¹) h₀ ∈ V ↔ act (act x (↑h₀ : G)⁻¹) h ∈ V at hx
    rw [hmul, hmul, inv_mul_cancel, hone] at hx
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using hx.symm
  · intro hr
    change red (h₀⁻¹ * h) = 1
    rw [map_mul, map_inv, hr, inv_mul_cancel]

/-- Two insertions with a common residual frame either meet in distinct
translates at the residual point or yield a stabilizer ratio. -/
theorem unitary_whole_translate_pair (act : X → G → X)
    (hone : ∀ x, act x 1 = x) (hmul : ∀ x g h, act (act x g) h = act x (g * h))
    (V : Set X) (red : K →* H) (base : X) (residual : G) (h₀ h : K)
    (hv₀ : act base (residual * h₀) ∈ V) (hv : act base (residual * h) ∈ V) :
    (unitaryWholeTranslate act V h₀ ≠ unitaryWholeTranslate act V h ∧
      act base residual ∈ unitaryWholeTranslate act V h₀ ∩ unitaryWholeTranslate act V h) ∨
    ((∀ x, act x (↑(h₀⁻¹ * h) : G) ∈ V ↔ x ∈ V) ∧
      (red h₀ = red h → h₀⁻¹ * h ∈ red.ker)) := by
  by_cases heq : unitaryWholeTranslate act V h₀ = unitaryWholeTranslate act V h
  · exact Or.inr (unitary_whole_translate_ratio act hone hmul V red h₀ h heq)
  refine Or.inl ⟨heq, ?_⟩
  change act (act base residual) h₀ ∈ V ∧ act (act base residual) h ∈ V
  rw [hmul, hmul]
  exact ⟨hv₀, hv⟩

/-- The separated later scale absorbs the whole component count. -/
theorem unitary_whole_translate_cost {Rstar Rhat S sep C : ℝ} {D : ℕ}
    (hstar : 1 ≤ Rstar) (hhat : Rstar ≤ Rhat) (hsep : 4 * ((D : ℝ) + 1) ≤ 3 * sep)
    (hS : Rhat ^ sep ≤ S) (hC : 0 ≤ C) :
    C * Rhat ^ D * S ^ (-(3 : ℝ) / 4) ≤ C / Rstar := by
  have hr := hstar.trans hhat
  have hp := zero_lt_one.trans_le hr
  have hs : 0 < Rhat ^ sep := rpow_pos_of_pos hp _
  calc
    _ ≤ C * Rhat ^ D * (Rhat ^ sep) ^ (-(3 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hs hS (by norm_num)) (by positivity)
    _ = C * Rhat ^ ((D : ℝ) + sep * (-(3 : ℝ) / 4)) := by
      rw [rpow_add hp, rpow_mul hp.le, rpow_natCast, mul_assoc]
    _ ≤ C * Rhat ^ (-1 : ℝ) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hr (by linarith)) hC
    _ ≤ C / Rstar := by
      rw [rpow_neg_one, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ hp (zero_lt_one.trans_le hstar)).mpr hhat) hC

/-- The original finite law on a tuple of slots, with the product of their
prime and conditional coset weights. -/
structure UnitaryWholeTranslateLaw (W : Type) where
  records : Finset W
  weight : W → ℝ
  nonneg : ∀ w ∈ records, 0 ≤ weight w
  total : ∑ w ∈ records, weight w = 1

/-- Mass on the original law, counting each record at most once. -/
noncomputable def unitaryWholeTranslateMass (law : UnitaryWholeTranslateLaw W)
    (event : W → Prop) : ℝ :=
  ∑ w ∈ law.records, law.weight w * (if event w then 1 else 0)

/-- The bounded list and the component cover are fixed before any residual
data. The geometric inputs give emptiness in dimension zero, strict dimension
drop otherwise and the total degree bound for the entire cover. -/
def UnitaryWholeTranslateCover (act : X → G → X) (V : Set X) (L : Finset K)
    (components : Finset (Set X)) (irreducible : Set X → Prop)
    (dim degree : Set X → ℕ) (Rhat : ℝ) (A D : ℕ) : Prop :=
  (L.card : ℝ) ≤ Rhat ^ A ∧
  (∀ U ∈ components, irreducible U ∧ dim U < dim V ∧ 1 ≤ degree U) ∧
  (∑ U ∈ components, (degree U : ℝ)) ≤ Rhat ^ D ∧
  ∀ h₀ ∈ L, ∀ h ∈ L, unitaryWholeTranslate act V h₀ ≠ unitaryWholeTranslate act V h →
    let intersection := unitaryWholeTranslate act V h₀ ∩ unitaryWholeTranslate act V h
    (dim V = 0 → intersection = ∅) ∧
    (dim V ≠ 0 → ∀ x ∈ intersection, ∃ U ∈ components, x ∈ U)

/-- Two permitted insertions at the same residual frame give distinct
translates through the point. -/
def UnitaryWholeTranslateException (act : X → G → X) (V : Set X)
    (insertion : K → Prop) : Prop :=
  ∃ h₀ h, insertion h₀ ∧ insertion h ∧
    unitaryWholeTranslate act V h₀ ≠ unitaryWholeTranslate act V h

/-- Outside the exceptional event all insertion ratios stabilize the variety.
Within each reduction class they also lie in the kernel. -/
theorem unitary_whole_translate_off_exception (act : X → G → X)
    (hone : ∀ x, act x 1 = x) (hmul : ∀ x g h, act (act x g) h = act x (g * h))
    (V : Set X) (red : K →* H) (insertion : K → Prop)
    (hgood : ¬UnitaryWholeTranslateException act V insertion)
    (h₀ h : K) (hi₀ : insertion h₀) (hi : insertion h) :
    (∀ x, act x (↑(h₀⁻¹ * h) : G) ∈ V ↔ x ∈ V) ∧
      (red h₀ = red h → h₀⁻¹ * h ∈ red.ker) :=
  unitary_whole_translate_ratio act hone hmul V red h₀ h
    (not_ne_iff.mp fun hne ↦ hgood ⟨h₀, h, hi₀, hi, hne⟩)

/-- The earlier record fixes the other slots of the first layer. The active
predicate requires regularity and the existence of the chosen residual frame.
The residual point is Y₀⁻¹ Yres, and the full point is Y₀⁻¹ Yres h.
The component bounds concern the same residual frame under the original
later-slot law at each fixed earlier record. -/
theorem unitary_whole_translate_exception (act : X → G → X)
    (hmul : ∀ x g h, act (act x g) h = act x (g * h))
    (V : Set X) (L : Finset K) (components : Finset (Set X))
    (irreducible : Set X → Prop) (dim degree : Set X → ℕ)
    (earlier : UnitaryWholeTranslateLaw E) (later : UnitaryWholeTranslateLaw W)
    (base : X) (residual : E → W → G) (active : E → W → Prop)
    (insertion : E → W → K → Prop) {Rstar Rhat S sep C : ℝ} {A D : ℕ}
    (hstar : 1 ≤ Rstar) (hhat : Rstar ≤ Rhat) (hsep : 4 * ((D : ℝ) + 1) ≤ 3 * sep)
    (hS : Rhat ^ sep ≤ S) (hC : 0 ≤ C)
    (hcover : UnitaryWholeTranslateCover act V L components irreducible dim degree Rhat A D)
    (hframe : ∀ e ∈ earlier.records, ∀ w ∈ later.records, ∀ h, insertion e w h →
      active e w ∧ h ∈ L ∧ act base (residual e w * h) ∈ V)
    (hind : ∀ e ∈ earlier.records, ∀ U ∈ components, irreducible U → dim U < dim V →
      (degree U : ℝ) ≤ S →
      unitaryWholeTranslateMass later (fun w ↦ active e w ∧ act base (residual e w) ∈ U) ≤
        C * S ^ (-(3 : ℝ) / 4)) :
    (∑ e ∈ earlier.records, earlier.weight e *
      unitaryWholeTranslateMass later (fun w ↦
        UnitaryWholeTranslateException act V (insertion e w))) ≤ C / Rstar := by
  obtain ⟨_, hdim, hdegree, hmeet⟩ := hcover
  have hr := hstar.trans hhat
  have hpos : 0 < S := (rpow_pos_of_pos (zero_lt_one.trans_le hr) sep).trans_le hS
  have hpow : Rhat ^ D ≤ S := by
    rw [← rpow_natCast]
    exact (rpow_le_rpow_of_exponent_le hr (by linarith : (D : ℝ) ≤ sep)).trans hS
  have hcard : (components.card : ℝ) ≤ Rhat ^ D := by
    refine le_trans ?_ hdegree
    simpa using (sum_le_sum (s := components) (f := fun _ ↦ (1 : ℝ))
      (fun U hU ↦ Nat.one_le_cast.mpr (hdim U hU).2.2))
  have hsingle (e) (he : e ∈ earlier.records) :
      unitaryWholeTranslateMass later (fun w ↦
        UnitaryWholeTranslateException act V (insertion e w)) ≤ C / Rstar := by
    let hit := fun (U : Set X) (w : W) ↦ active e w ∧ act base (residual e w) ∈ U
    have hbound (U) (hU : U ∈ components) :
        unitaryWholeTranslateMass later (hit U) ≤ C * S ^ (-(3 : ℝ) / 4) := by
      have hd := single_le_sum (f := fun T ↦ (degree T : ℝ))
        (fun T _ ↦ Nat.cast_nonneg (degree T)) hU
      exact hind e he U hU (hdim U hU).1 (hdim U hU).2.1
        (hd.trans (hdegree.trans hpow))
    calc
      _ ≤ ∑ U ∈ components, unitaryWholeTranslateMass later (hit U) := by
        unfold unitaryWholeTranslateMass
        rw [sum_comm]
        refine sum_le_sum fun w hw ↦ ?_
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (later.nonneg w hw)
        have hn (U) (_ : U ∈ components) :
            0 ≤ @ite ℝ (hit U w) (Classical.propDecidable _) 1 0 := by
          split <;> simp
        split
        · rename_i hb
          obtain ⟨h₀, h, hi₀, hi, hne⟩ := hb
          obtain ⟨ha, hl₀, hv₀⟩ := hframe e he w hw h₀ hi₀
          obtain ⟨_, hl, hv⟩ := hframe e he w hw h hi
          have hx : act base (residual e w) ∈
              unitaryWholeTranslate act V h₀ ∩ unitaryWholeTranslate act V h := by
            change act (act base (residual e w)) h₀ ∈ V ∧ act (act base (residual e w)) h ∈ V
            rw [hmul, hmul]
            exact ⟨hv₀, hv⟩
          have hm := hmeet h₀ hl₀ h hl hne
          by_cases hz : dim V = 0
          · rw [hm.1 hz] at hx
            exact hx.elim
          obtain ⟨U, hU, hxU⟩ := hm.2 hz _ hx
          have hle := single_le_sum hn hU
          rw [if_pos (show hit U w from ⟨ha, hxU⟩)] at hle
          exact hle
        · exact sum_nonneg hn
      _ ≤ ∑ _U ∈ components, C * S ^ (-(3 : ℝ) / 4) := sum_le_sum hbound
      _ ≤ C * Rhat ^ D * S ^ (-(3 : ℝ) / 4) := by
        rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm (components.card : ℝ) C]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hC) (by positivity)
      _ ≤ C / Rstar := unitary_whole_translate_cost hstar hhat hsep hS hC
  refine (sum_le_sum fun e he ↦
    mul_le_mul_of_nonneg_left (hsingle e he) (earlier.nonneg e he)).trans_eq ?_
  rw [← sum_mul, earlier.total, one_mul]

end Manin
