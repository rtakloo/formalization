import HilbertIdealResidueCount
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone
import Mathlib.NumberTheory.NumberField.ClassNumber

/-! §28, v1 lines 6476–6483. Reduce the quantitative ideal count
to the lattice discrepancy of the unit-norm truncation of the
fundamental cone. Use ordinary ideal classes, including all signs,
and retain the precise torsion multiplicity. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset MeasureTheory
open NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors Pointwise
variable {F : Type} [Field F] [NumberField F]
local notation "R" => 𝓞 F
local notation "D" => (Ideal (𝓞 F))⁰
local notation "H" => ClassGroup (𝓞 F)
local notation "d" => Module.finrank ℚ F
local notation "wF" => (NumberField.Units.torsionOrder F : ℕ)
set_option maxHeartbeats 1300000

def idealConeClass (Y : ℝ) (C : H) :=
  {I : D // ClassGroup.mk0 I = C ∧ (Ideal.absNorm I.val : ℝ) ≤ Y}

theorem ideal_cone_partition (Y : ℝ) :
    (awayIdeals (F:=F) ∅ Y).card = ∑ C : ClassGroup (𝓞 F), Nat.card (idealConeClass Y C) := by
  let S := awayIdeals (F:=F) ∅ Y
  let a : S → D := fun x => ⟨x.val,mem_nonZeroDivisors_iff_ne_zero.mpr
    ((awayIdeals_mem _).mp x.property).1⟩
  let f := fun x : S => ClassGroup.mk0 (a x)
  have h : Set.MapsTo f S.attach (univ : Finset H) := fun x _ => mem_univ _
  rw [← card_attach,card_eq_sum_card_fiberwise h]
  refine sum_congr rfl fun C _ => ?_
  rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  let g : {x : S // x ∈ S.attach.filter (fun i => f i = C)} → idealConeClass Y C :=
    fun x => ⟨a x.val,(mem_filter.mp x.property).2,
      ((awayIdeals_mem _).mp x.val.property).2.1⟩
  refine Equiv.ofBijective g ⟨fun x y hxy => Subtype.ext (Subtype.ext
    (congrArg (fun z : idealConeClass Y C => z.val.val) hxy)),?_⟩
  rintro ⟨I,hc,hy⟩
  let i : S := ⟨I.val,(awayIdeals_mem _).mpr ⟨nonZeroDivisors.coe_ne_zero _,hy,by simp⟩⟩
  exact ⟨⟨i,mem_filter.mpr ⟨mem_attach _ _,hc⟩⟩,rfl⟩

theorem ideal_cone_principal (Y : ℝ) (C : H) (J : D) (hJ : ClassGroup.mk0 J = C⁻¹) :
    Nat.card (idealConeClass Y C) * wF =
      Nat.card {x : fundamentalCone.idealSet F J //
        mixedEmbedding.norm (x : mixedSpace F) ≤ (Ideal.absNorm J.val : ℝ)*Y} := by
  rw [← fundamentalCone.card_isPrincipal_dvd_norm_le]
  apply congrArg (· * wF)
  apply Nat.card_congr
  have hn : 0 < (Ideal.absNorm J.val : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
      (nonZeroDivisors.coe_ne_zero J))
  have e (I : D) : (J.val * I.val).IsPrincipal ↔ ClassGroup.mk0 I = C := by
    change (J*I).val.IsPrincipal ↔ _
    rw [← ClassGroup.mk0_eq_one_iff (J*I).property]
    change ClassGroup.mk0 (J*I) = 1 ↔ _
    rw [map_mul,hJ,inv_mul_eq_one,eq_comm]
  have b (I : D) :
      (Ideal.absNorm (J.val * I.val) : ℝ) ≤ (Ideal.absNorm J.val : ℝ)*Y ↔
        (Ideal.absNorm I.val : ℝ) ≤ Y := by
    rw [map_mul,Nat.cast_mul,mul_le_mul_iff_of_pos_left hn]
  refine Equiv.ofBijective (fun i : idealConeClass Y C =>
    ⟨J*i.val,dvd_mul_right _ _,(e _).mpr i.property.1,(b _).mpr i.property.2⟩) ⟨?_,?_⟩
  · intro x y h
    exact Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
  · rintro ⟨K,⟨I,hI⟩,hp,hy⟩
    have hi : I ≠ 0 := by
      rintro rfl
      exact nonZeroDivisors.coe_ne_zero K (hI.trans (mul_zero _))
    let i : D := ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hi⟩
    rw [hI] at hp hy
    exact ⟨⟨i,(e i).mp hp,(b i).mp hy⟩,Subtype.ext (Subtype.ext hI.symm)⟩

/-- No part of the origin or the faces is added in the dilation. -/
def idealConeBody (F : Type) [Field F] [NumberField F] : Set (mixedSpace F) :=
  {x | x ∈ fundamentalCone F ∧ mixedEmbedding.norm x ≤ 1}

def idealConeLattice (J : D) := idealLattice F (FractionalIdeal.mk0 F J)

def idealConePoints (J : D) (t : ℝ) :=
  {x : mixedSpace F // x ∈ idealConeLattice J ∧ x ∈ t • idealConeBody F}

theorem ideal_cone_dilate {t : ℝ} (ht : 0 < t) (x : mixedSpace F) :
    x ∈ t • idealConeBody F ↔ x ∈ fundamentalCone F ∧ mixedEmbedding.norm x ≤ t^d := by
  constructor
  · rintro ⟨y,⟨hy,hn⟩,rfl⟩
    refine ⟨fundamentalCone.smul_mem_of_mem hy ht.ne',?_⟩
    rw [mixedEmbedding.norm_smul,abs_of_pos ht]
    exact mul_le_of_le_one_right (by positivity) hn
  · rintro ⟨hx,hn⟩
    refine ⟨t⁻¹ • x,⟨fundamentalCone.smul_mem_of_mem hx (inv_ne_zero ht.ne'),?_⟩,
      smul_inv_smul₀ ht.ne' _⟩
    rw [mixedEmbedding.norm_smul,abs_of_pos (inv_pos.mpr ht),inv_pow,
      inv_mul_le_iff₀ (pow_pos ht d),mul_one]
    exact hn

theorem ideal_cone_points (J : D) {t : ℝ} (ht : 0 < t) :
    Nat.card (idealConePoints J t) =
      Nat.card {x : fundamentalCone.idealSet F J //
        mixedEmbedding.norm (x : mixedSpace F) ≤ t^d} := by
  apply Nat.card_congr
  refine Equiv.trans ?_ (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun x => x ∈ fundamentalCone.idealSet F J)
    (fun x => mixedEmbedding.norm x ≤ t^d)).symm
  apply Equiv.subtypeEquivRight
  intro x
  simp only [ideal_cone_dilate ht, fundamentalCone.idealSet,Set.mem_inter_iff,idealConeLattice,
    SetLike.mem_coe]
  tauto

theorem ideal_cone_covolume [IsTotallyReal F] (J : D) :
    ZLattice.covolume (idealConeLattice J) =
      (Ideal.absNorm J.val : ℝ) * Real.sqrt |(discr F : ℝ)| := by
  rw [idealConeLattice,covolume_idealLattice, FractionalIdeal.coe_mk0,
    FractionalIdeal.coeIdeal_absNorm,Rat.cast_natCast,IsTotallyReal.nrComplexPlaces_eq_zero,
    pow_zero,mul_one]

/-- The classical discrepancy to be estimated for the fixed truncated
cone and a fixed ideal lattice. No uniformity in J is required. -/
def idealConeDiscrepancy (J : D) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 1 ≤ t →
    |(Nat.card (idealConePoints J t) : ℝ) -
      t^d * volume.real (idealConeBody F) / ZLattice.covolume (idealConeLattice J)| ≤
        A * t^(d-1)

def idealConeSlope (F : Type) [Field F] [NumberField F] : ℝ :=
  volume.real (idealConeBody F) / Real.sqrt |(discr F : ℝ)| /
    (NumberField.Units.torsionOrder F : ℕ)

theorem ideal_cone_scale (F : Type) [Field F] [NumberField F] {u : ℝ} (hu : 1 ≤ u) :
    let D₀ := Module.finrank ℚ F
    let t := u^((D₀:ℝ)⁻¹)
    1 ≤ t ∧ t^D₀ = u ∧ t^(D₀-1) = u^(1-1/(D₀:ℝ)) := by
  intro D₀ t
  have hd : 0 < D₀ := Module.finrank_pos
  have hu' : 0 ≤ u := le_trans zero_le_one hu
  refine ⟨Real.one_le_rpow hu (by positivity),Real.rpow_inv_natCast_pow hu' hd.ne',?_⟩
  dsimp only [t]
  rw [← Real.rpow_natCast,← Real.rpow_mul hu',Nat.cast_sub hd,Nat.cast_one]
  congr 1
  have : (D₀:ℝ) ≠ 0 := by positivity
  field_simp

theorem ideal_cone_class_bound [IsTotallyReal F] (C : H) (J : D)
    (hJ : ClassGroup.mk0 J = C⁻¹) (h : idealConeDiscrepancy J) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Y : ℝ, 1 ≤ Y →
      |(Nat.card (idealConeClass Y C) : ℝ) - idealConeSlope F*Y| ≤
        K * Y^(1-1/(d:ℝ)) := by
  obtain ⟨A,hA,h⟩ := h
  let N : ℝ := Ideal.absNorm J.val
  have hN : 1 ≤ N := by
    dsimp only [N]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp
      (nonZeroDivisors.coe_ne_zero J))
  have hn := zero_lt_one.trans_le hN
  have hw : 0 < (wF:ℝ) := by exact_mod_cast (NumberField.Units.torsionOrder F).pos
  refine ⟨A * N^(1-1/(d:ℝ)) / wF,by positivity,?_⟩
  intro Y hY
  have hy := zero_lt_one.trans_le hY
  let t := (N*Y)^((d:ℝ)⁻¹)
  obtain ⟨ht,he,hb⟩ := ideal_cone_scale F (one_le_mul_of_one_le_of_one_le hN hY)
  have l := h t ht
  rw [ideal_cone_points J (zero_lt_one.trans_le ht),he,
    ← ideal_cone_principal Y C J hJ,Nat.cast_mul,ideal_cone_covolume,
    hb,Real.mul_rpow hn.le hy.le] at l
  change |(Nat.card (idealConeClass Y C) : ℝ) * wF -
      N*Y * volume.real (idealConeBody F) / (N * Real.sqrt |(discr F : ℝ)|)| ≤ _ at l
  rw [mul_assoc,mul_div_mul_left _ _ hn.ne'] at l
  rw [div_mul_eq_mul_div,le_div_iff₀ hw,← abs_of_pos hw,← abs_mul,
    sub_mul,idealConeSlope,mul_right_comm _ Y,div_mul_cancel₀ _ hw.ne']
  simpa only [mul_div_assoc,mul_comm,mul_left_comm,mul_assoc] using l

/-- Sum over the ordinary class group, choosing only one lattice per
class. The main coefficient is the full residue, not the class slope. -/
theorem ideal_cone_count [IsTotallyReal F]
    (h : ∀ C : H, ∃ J : D, ClassGroup.mk0 J = C⁻¹ ∧ idealConeDiscrepancy J) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ Y : ℝ, 1 ≤ Y →
      |((awayIdeals (F:=F) ∅ Y).card : ℝ) - classNumber F * idealConeSlope F * Y|
        ≤ A * Y^(1-1/(d:ℝ)) := by
  choose J hJ hD using h
  choose K hK hB using fun C => ideal_cone_class_bound C (J C) (hJ C) (hD C)
  refine ⟨∑ C, K C,sum_nonneg fun C _ => hK C,?_⟩
  intro Y hY
  have hc : (classNumber F:ℝ) * idealConeSlope F * Y = ∑ _ : H, idealConeSlope F * Y := by
    rw [sum_const,card_univ,nsmul_eq_mul,classNumber,mul_assoc]
  rw [ideal_cone_partition,Nat.cast_sum,hc,← sum_sub_distrib,sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun C _ => hB C Y hY)

/-- Exact input of ideal_count_normalized, with its degree-one
normalization also deduced from the lattice formula. -/
theorem ideal_cone_coefficients [IsTotallyReal F]
    (h : ∀ C : H, ∃ J : D, ClassGroup.mk0 J = C⁻¹ ∧ idealConeDiscrepancy J) :
    let κ := (classNumber F:ℝ) * idealConeSlope F
    (d = 1 → κ = 1) ∧
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m : ℕ, 1 ≤ m →
      |(↑(∑ k ∈ Finset.Icc 1 m, (idealNormFiber F k).card) : ℝ) - κ*m|
        ≤ A * (m : ℝ)^(1-1/(d:ℝ)) := by
  intro κ
  obtain ⟨A,ha,hc⟩ := ideal_cone_count h
  constructor
  · intro hd
    obtain ⟨_,_,h1⟩ := ideal_full_residue_count (F:=F) (κ:=1) (fun _ => rfl)
      (fun h2 => by omega)
    exact tendsto_nhds_unique (ideal_count_limit ∅ (ideal_count_degree F).1 hc)
      (ideal_count_limit ∅ (ideal_count_degree F).1 h1)
  refine ⟨A,ha,?_⟩
  intro m hm
  have l := hc m (by exact_mod_cast hm)
  rwa [ideal_count_fibers,Nat.floor_natCast] at l

end QuadraticTwists.Hilbert.Hecke
