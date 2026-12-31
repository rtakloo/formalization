import Manin.NarrowOneClasses
import Manin.NarrowOneResidue
import Manin.IdealVariation

/-! §19. Prefix counts on the actual narrow quotient. In degree one
the uniform distribution on reduced residue classes descends along
the surjection to the narrow group. -/

namespace Manin

open Filter Topology
open scoped NumberField nonZeroDivisors Classical

private theorem ray_push {P H G : Type} [CommGroup H] [Fintype H] [DecidableEq H]
    [CommGroup G] [Fintype G] [DecidableEq G] (W : Finset P) (c : P → H)
    (f : H → G) (hf : ∀ g : G, ∃ a : H, ∀ b, f (a * b) = g * f b) (j : G) (z : ℝ)
    (hc : ∀ i, |((W.filter fun p => c p = i).card : ℝ) - z| ≤ 1) :
    |((W.filter fun p => f (c p) = j).card : ℝ) -
      (Fintype.card H : ℝ) / Fintype.card G * z| ≤ Fintype.card H := by
  let w (k : G) (i : H) : ℝ := if f i = k then 1 else 0
  have he (k : G) : (∑ i, w k i) = ∑ i, w j i := by
    obtain ⟨a, ha⟩ := hf (k * j⁻¹)
    rw [← Equiv.sum_comp (Equiv.mulLeft a) (w k)]
    refine Finset.sum_congr rfl fun i _ => ?_
    change w k (a * i) = _
    have h : f (a * i) = k ↔ f i = j := by
      rw [ha, mul_assoc, mul_eq_left, inv_mul_eq_one]
      exact eq_comm
    simp only [w, h]
  have hd : (Fintype.card G : ℝ) * (∑ i, w j i) = Fintype.card H := by
    calc
      _ = ∑ _k : G, ∑ i, w j i := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ k : G, ∑ i, w k i := Finset.sum_congr rfl fun k _ => (he k).symm
      _ = _ := by rw [Finset.sum_comm]; simp [w]
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd' : (Fintype.card H : ℝ) / Fintype.card G = ∑ i, w j i :=
    (div_eq_iff hG).mpr ((mul_comm _ _).trans hd).symm
  have hw : ((W.filter fun p => f (c p) = j).card : ℝ) = ∑ p ∈ W, w j (c p) := by
    simp only [w, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hw, ← Finset.sum_fiberwise' W c (w j), hd', Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : H, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : f i = j
      · simpa only [w, if_pos h, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] using hc i
      · simp [w, h]
    _ = _ := by simp

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

attribute [local instance] narrowFintype

private theorem degree_one_estimate (hK : Module.finrank ℚ K = 1) (q : (Ideal (𝓞 K))⁰) :
    RayClassEstimate q narrowClass 1 := by
  let m := Ideal.absNorm q.val
  have hm : 0 < m := Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors q)
  letI : NeZero m := ⟨hm.ne'⟩
  let c := coprimeClass m ∘ degreeOneIdealEquiv hK q
  have hc : Function.Surjective c := by
    intro u
    let n := (u.val : ZMod m).val + m
    have he : (n : ZMod m) = u.val := by
      rw [show n = (u.val : ZMod m).val + m from rfl, Nat.cast_add,
        ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
    have hp : n.Coprime m := (ZMod.isUnit_iff_coprime n m).mp (he.symm ▸ u.isUnit)
    obtain ⟨I, hI⟩ := (degreeOneIdealEquiv hK q).surjective ⟨n, by unfold n; omega, hp⟩
    refine ⟨I, ?_⟩
    rw [show c I = coprimeClass m (degreeOneIdealEquiv hK q I) from rfl, hI]
    apply Units.ext
    rw [coprimeClass, ZMod.coe_unitOfCoprime]
    exact he
  choose s hs using (show ∀ u, ∃ I, c I = u from hc)
  let f := narrowClass ∘ s
  have he : f ∘ c = narrowClass := funext fun I => narrowOne_class_eq hK (hs (c I))
  have ht : ∀ g : NarrowClass q, ∃ a, ∀ b, f (a * b) = g * f b := by
    intro g
    obtain ⟨I, rfl⟩ := narrowClass_surjective q g
    refine ⟨c I, fun b => ?_⟩
    change narrowClass (s (c I * b)) = narrowClass (narrowMul I (s b))
    apply narrowOne_class_eq hK
    change c _ = c _
    rw [hs]
    have hmul (J : PrimeToIdeal q) : c (narrowMul I J) = c I * c J := by
      apply Units.ext
      simp only [c, Function.comp_apply, coprimeClass, ZMod.coe_unitOfCoprime,
        Units.val_mul, degreeOneIdealEquiv_val, narrowMul, map_mul, Nat.cast_mul]
    rw [hmul, hs]
  let e := Units.mapEquiv (degreeOneQuotientEquiv hK q).toMulEquiv
  refine ⟨0, Fintype.card (ZMod m)ˣ, le_rfl, Nat.cast_nonneg _, fun j X hX => ?_⟩
  rw [one_mul, ← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, zero_mul, zero_add, ← he]
  apply ray_push (normWindow q X) c f ht j (X / m)
  intro u
  have hu : ((normWindow q X).filter fun I => c I = u).card =
      ((coprimeWindow m X).filter fun n => coprimeClass m n = u).card := by
    apply Finset.card_bij (fun I _ => degreeOneIdealEquiv hK q I)
    · intro I hi
      obtain ⟨h, h'⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨(degreeOne_mem_window_iff hK q X I).mp h, h'⟩
    · exact fun _ _ _ _ h => (degreeOneIdealEquiv hK q).injective h
    · intro n hn
      obtain ⟨I, rfl⟩ := (degreeOneIdealEquiv hK q).surjective n
      obtain ⟨h, h'⟩ := Finset.mem_filter.mp hn
      exact ⟨I, Finset.mem_filter.mpr ⟨(degreeOne_mem_window_iff hK q X I).mpr h, h'⟩, rfl⟩
  rw [hu]
  exact coprimeClass_card_error u hX

noncomputable def unitaryRayPrefix (j : NarrowClass q) (X : ℝ) : Finset (PrimeToIdeal q) :=
  (normWindow q X).filter fun I => narrowClass I = j

noncomputable def unitaryRayDensity (q : (Ideal (𝓞 K))⁰) : ℝ :=
  rayResidue q (fullZetaResidue K) / Nat.card (NarrowClass q)

theorem unitaryRayDensity_pos (q : (Ideal (𝓞 K))⁰)
    (hp : 2 ≤ Module.finrank ℚ K → 0 < fullZetaResidue K) : 0 < unitaryRayDensity q := by
  have h : 0 < fullZetaResidue K := by
    have hn : 0 < Module.finrank ℚ K := Module.finrank_pos
    by_cases hd : 2 ≤ Module.finrank ℚ K
    · exact hp hd
    · rw [narrowOne_residue (K := K) (by omega)]
      exact one_pos
  letI := q.val.finiteQuotientOfFreeOfNeBot (nonZeroDivisors.ne_zero q.property)
  exact div_pos (div_pos (mul_pos h (Nat.cast_pos.mpr Nat.card_pos))
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors q))))
    (Nat.cast_pos.mpr Nat.card_pos)

private theorem ray_estimate_all (h : 2 ≤ Module.finrank ℚ K → NarrowGRS q) :
    RayClassEstimate q narrowClass (fullZetaResidue K) := by
  have hn : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd : 2 ≤ Module.finrank ℚ K
  · exact narrow_estimate hd (h hd)
  · have ho : Module.finrank ℚ K = 1 := by omega
    rw [narrowOne_residue ho]
    exact degree_one_estimate ho q

theorem unitary_ray_estimate (h : 2 ≤ Module.finrank ℚ K → NarrowGRS q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j : NarrowClass q, ∀ X : ℝ, 1 ≤ X →
      |((unitaryRayPrefix j X).card : ℝ) - unitaryRayDensity q * X| ≤
        B * X ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  obtain ⟨C,D,hC,hD,he⟩ := ray_estimate_all h
  have hn : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (show 1 ≤ Module.finrank ℚ K from Module.finrank_pos)
  have hp : 0 ≤ 1 - (Module.finrank ℚ K : ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ hn)
  have hq : (1 : ℝ) ≤ Ideal.absNorm q.val := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors q))
  refine ⟨C + D, add_nonneg hC hD, fun j X hX => ?_⟩
  have hx := zero_le_one.trans hX
  have hbound := Real.rpow_le_rpow (div_nonneg hx (zero_le_one.trans hq))
    (div_le_self hx hq) hp
  rw [unitaryRayDensity, Nat.card_eq_fintype_card, rayResidue,
    show fullZetaResidue K * (Nat.card (𝓞 K ⧸ q.val)ˣ : ℝ) / Ideal.absNorm q.val /
      Fintype.card (NarrowClass q) * X =
      fullZetaResidue K * (Nat.card (𝓞 K ⧸ q.val)ˣ : ℝ) / Fintype.card (NarrowClass q) *
      (X / Ideal.absNorm q.val) by ring, add_mul]
  exact (he j X hX).trans (add_le_add (mul_le_mul_of_nonneg_left hbound hC)
    (le_mul_of_one_le_right hD (Real.one_le_rpow hX hp)))

private theorem ray_all (h : 2 ≤ Module.finrank ℚ K → NarrowGRS q) :
    RayClassCount (normWindow q) narrowClass (rayResidue q (fullZetaResidue K)) := by
  obtain ⟨B, _, he⟩ := unitary_ray_estimate h
  have hn : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  apply rayClassCount_of_power_saving (inv_pos.mpr hn)
  intro j
  refine ⟨B, fun X hX => ?_⟩
  simpa only [unitaryRayPrefix, unitaryRayDensity, Nat.card_eq_fintype_card] using he j X hX

theorem unitary_ray_prefix (h : 2 ≤ Module.finrank ℚ K → NarrowGRS q) (j : NarrowClass q) :
    Tendsto (fun X : ℝ => ((unitaryRayPrefix j X).card : ℝ) / X) atTop
      (𝓝 (unitaryRayDensity q)) := by
  rw [unitaryRayDensity, Nat.card_eq_fintype_card]
  exact ray_all h j

theorem unitary_ray_uniform (h : 2 ≤ Module.finrank ℚ K → NarrowGRS q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ j : NarrowClass q,
      |((unitaryRayPrefix j X).card : ℝ) / X - unitaryRayDensity q| < ε := by
  apply eventually_all.mpr
  intro j
  simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (unitary_ray_prefix h j) ε hε

theorem unitary_ray_linear (h : 2 ≤ Module.finrank ℚ K → NarrowGRS q) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 0 < X → ((normWindow q X).card : ℝ) ≤ C * X := by
  obtain ⟨C, hp, hc⟩ := ideal_count_bound one_le_idealNorm (mem_normWindow q)
    (tendsto_ray_class_count (ray_all h))
  exact ⟨C + 1, by positivity, fun X hX => (hc X hX).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hX.le)⟩

theorem unitary_ray_class_linear (h : 2 ≤ Module.finrank ℚ K → NarrowGRS q) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : NarrowClass q, ∀ X : ℝ, 0 < X →
      ((unitaryRayPrefix j X).card : ℝ) ≤ C * X := by
  obtain ⟨C, hp, hc⟩ := unitary_ray_linear h
  exact ⟨C, hp, fun _ X hX => (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (hc X hX)⟩

end Manin
