import Manin.UnitaryRayInterval
import Mathlib.Data.Finset.SymmDiff

/-! A41. A scale change moves a ray box only in the two endpoint
strips. The count is uniform in the class and the endpoint conventions. -/

namespace Manin
open Filter Topology
open scoped Classical NumberField nonZeroDivisors symmDiff

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

private theorem strip_bound (h : 2 ≤ Module.finrank ℚ K → NarrowGRS q)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (c : NarrowClass q) (u δ Y : ℝ),
      1 ≤ u → u ≤ 2 → 0 ≤ δ → δ ≤ 1 → X ≤ Y → Y ≤ (1+δ)*X →
      (((unitaryRayPrefix c (u*Y) \ unitaryRayPrefix c (u*X-1)).card : ℝ)) ≤
        (2 * |unitaryRayDensity q| * δ + ε) * X := by
  let ρ := unitaryRayDensity q
  obtain ⟨M, hm⟩ := eventually_atTop.mp (unitary_ray_uniform h (show 0 < ε/16 by positivity))
  filter_upwards [eventually_ge_atTop (M+1), eventually_gt_atTop (2 : ℝ),
    (tendsto_id.const_mul_atTop (half_pos he)).eventually (eventually_ge_atTop |ρ|)]
    with X hM hX hρ
  intro c u δ Y hu hu' hd hd' hxy hy
  change |ρ| ≤ ε / 2 * X at hρ
  have hx : 0 < X := by linarith
  have hy' := hx.trans_le hxy
  have h₁ : X ≤ u * X := le_mul_of_one_le_left hx.le hu
  have h₂ : u * X ≤ u * Y := mul_le_mul_of_nonneg_left hxy (by linarith)
  have h₃ : u * Y ≤ 4 * X :=
    calc
      _ ≤ 2 * Y := mul_le_mul_of_nonneg_right hu' hy'.le
      _ ≤ 4 * X := by nlinarith [mul_le_mul_of_nonneg_right hd' hx.le]
  have hlo := (abs_lt.mp (hm (u*X-1) (by linarith) c)).1
  have hhi := (abs_lt.mp (hm (u*Y) (by linarith) c)).2
  rw [lt_sub_iff_add_lt, lt_div_iff₀ (by linarith : 0 < u*X-1)] at hlo
  rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith : 0 < u*Y)] at hhi
  have ht : unitaryRayPrefix c (u*X-1) ⊆ unitaryRayPrefix c (u*Y) := by
    intro J hj
    obtain ⟨hn,hc⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨(mem_normWindow _ _ _).mpr
      (((mem_normWindow _ _ _).mp hn).trans (by linarith)),hc⟩
  have hc : ((unitaryRayPrefix c (u*Y) \ unitaryRayPrefix c (u*X-1)).card : ℝ) +
      (unitaryRayPrefix c (u*X-1)).card = (unitaryRayPrefix c (u*Y)).card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card ht
  have hmain : ρ * (u*Y - u*X) ≤ |ρ| * (2 * (δ * X)) := by
    rw [← mul_sub]
    exact mul_le_mul (le_abs_self _) (mul_le_mul hu' (by linarith) (sub_nonneg.mpr hxy)
      (by norm_num)) (mul_nonneg (by linarith) (sub_nonneg.mpr hxy)) (abs_nonneg _)
  unfold ρ at *
  linarith only [hc, hlo, hhi, hmain, hρ, le_abs_self (unitaryRayDensity q),
    mul_le_mul_of_nonneg_left h₃ he.le,
    mul_le_mul_of_nonneg_left (show u*X-1 ≤ 4*X by linarith) he.le]

private theorem strip_mem {c : NarrowClass q} {I : Set ℝ} {a b X Y : ℝ}
    (hi : UnitaryInterval I a b) (hx : 0 < X) (hxy : X ≤ Y) :
    unitaryRayBox q c I X ∆ unitaryRayBox q c I Y ⊆
      (unitaryRayPrefix c (a*Y) \ unitaryRayPrefix c (a*X-1)) ∪
      (unitaryRayPrefix c (b*Y) \ unitaryRayPrefix c (b*X-1)) := by
  have hy := hx.trans_le hxy
  have ha : 0 < a := zero_lt_one.trans_le hi.1
  have hb := ha.trans hi.2.1
  intro J hJ
  simp only [Finset.mem_symmDiff, unitary_mem_ray_box (unitary_interval_subset hi) hx,
    unitary_mem_ray_box (unitary_interval_subset hi) hy] at hJ
  simp only [Finset.mem_union, Finset.mem_sdiff, unitaryRayPrefix, Finset.mem_filter,
    mem_normWindow]
  rcases hJ with ⟨⟨hc, hm⟩, hn⟩ | ⟨⟨hc, hm⟩, hn⟩
  · have hl := (le_div_iff₀ hx).mp (hi.2.2.2.2 hm).1
    have hu := (div_le_iff₀ hx).mp (hi.2.2.2.2 hm).2
    rcases hxy.eq_or_lt with rfl | hlt
    · exact (hn ⟨hc, hm⟩).elim
    refine Or.inl ⟨⟨?_, hc⟩, fun h => ?_⟩
    · by_contra! h
      exact hn ⟨hc, hi.2.2.2.1 ⟨(lt_div_iff₀ hy).mpr h,
        (div_lt_iff₀ hy).mpr (hu.trans_lt (mul_lt_mul_of_pos_left hlt hb))⟩⟩
    · linarith [h.1]
  · have hl := (le_div_iff₀ hy).mp (hi.2.2.2.2 hm).1
    have hu := (div_le_iff₀ hy).mp (hi.2.2.2.2 hm).2
    rcases hxy.eq_or_lt with rfl | hlt
    · exact (hn ⟨hc, hm⟩).elim
    refine Or.inr ⟨⟨hu, hc⟩, fun h => ?_⟩
    exact hn ⟨hc, hi.2.2.2.1 ⟨(lt_div_iff₀ hx).mpr ((mul_lt_mul_of_pos_left hlt ha).trans_le hl),
      (div_lt_iff₀ hx).mpr (h.1.trans_lt (sub_lt_self _ zero_lt_one))⟩⟩

theorem unitary_strip (h : 2 ≤ Module.finrank ℚ K → NarrowGRS q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (c : NarrowClass q) (I : Set ℝ) (a b δ Y : ℝ),
      UnitaryInterval I a b → 0 ≤ δ → δ ≤ 1 → X ≤ Y → Y ≤ (1+δ)*X →
      ((unitaryRayBox q c I X ∆ unitaryRayBox q c I Y).card : ℝ) ≤
        (4 * |unitaryRayDensity q| * δ + ε) * X := by
  filter_upwards [strip_bound h (half_pos he), eventually_gt_atTop (0 : ℝ)] with X hs hx
  intro c I a b δ Y hi hd hd' hxy hy
  have ha := hs c a δ Y hi.1 (hi.2.1.le.trans hi.2.2.1) hd hd' hxy hy
  have hb := hs c b δ Y (hi.1.trans hi.2.1.le) hi.2.2.1 hd hd' hxy hy
  have hc := (Finset.card_le_card (strip_mem (c := c) hi hx hxy)).trans
    (Finset.card_union_le _ _)
  have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_add] at hc'
  linarith only [hc', ha, hb]

end Manin
