import HilbertIdealConeBoundary

/-! §28, v1 lines 6476–6483. For a half-open fundamental cell
the union of cells anchored in a bounded set has exactly the
lattice count times covolume as its volume. Its symmetric difference
with the set lies within a fixed distance of the frontier, whether
or not faces are included. Apply this to the truncated fundamental
cone of the ordinary unit group. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Metric Module
open NumberField.mixedEmbedding
open scoped Classical Pointwise symmDiff nonZeroDivisors
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
section Cells
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (b : Basis ι ℝ E)

/-- A ball meeting a set and its complement meets its frontier. -/
theorem ideal_tile_crossing {S : Set E} {x a : E} {r : ℝ}
    (ha : dist x a ≤ r) (hx : x ∈ S) (hn : a ∉ S) :
    ∃ y ∈ frontier S, dist x y ≤ r := by
  by_contra! h
  have hb : closedBall x r ⊆ interior S ∪ interior Sᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact fun y hy hf => not_lt_of_ge (by rw [dist_comm]; exact hy) (h y hf)
  have h1 : x ∈ closedBall x r := mem_closedBall_self (dist_nonneg.trans ha)
  have h2 : a ∈ closedBall x r := by rw [mem_closedBall,dist_comm]; exact ha
  have hi : x ∈ interior S := (hb h1).resolve_right fun hc => interior_subset hc hx
  have hj : a ∈ interior Sᶜ := (hb h2).resolve_left fun hc => hn (interior_subset hc)
  obtain ⟨_,_,hs,ht⟩ := (convex_closedBall x r).isPreconnected _ _
    isOpen_interior isOpen_interior hb ⟨x,h1,hi⟩ ⟨a,h2,hj⟩
  exact interior_subset ht (interior_subset hs)

def idealTileAnchor (x : E) : E := (ZSpan.floor b x).val

theorem ideal_tile_anchor (x p : E) (hp : p ∈ Submodule.span ℤ (Set.range b)) :
    x + -p ∈ ZSpan.fundamentalDomain b ↔ idealTileAnchor b x = p := by
  rw [add_comm]
  change (- (⟨p,hp⟩ : Submodule.span ℤ (Set.range b))) +ᵥ x ∈ _ ↔ _
  rw [ZSpan.vadd_mem_fundamentalDomain,neg_inj,eq_comm,Subtype.ext_iff]
  rfl

theorem ideal_tile_error (S : Set E) {r : ℝ}
    (hr : ∀ y ∈ ZSpan.fundamentalDomain b, ‖y‖ ≤ r) :
    ∀ x ∈ (idealTileAnchor b ⁻¹' S) ∆ S, ∃ y ∈ frontier S, dist x y ≤ r := by
  intro x hx
  have hd : dist x (idealTileAnchor b x) ≤ r := by
    rw [dist_eq_norm,sub_eq_add_neg]
    exact hr _ ((ideal_tile_anchor b _ _ (ZSpan.floor b x).property).mpr rfl)
  rcases hx with ⟨h,h'⟩ | ⟨h,h'⟩
  · rw [← frontier_compl]
    exact ideal_tile_crossing hd h' (fun he => he h)
  · exact ideal_tile_crossing hd h h'

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem ideal_tile_volume (L : Submodule ℤ E) [DiscreteTopology L]
    (hL : Submodule.span ℤ (Set.range b) = L)
    (S : Set E) (hS : Bornology.IsBounded S) :
    MeasurableSet (idealTileAnchor b ⁻¹' S) ∧ μ (idealTileAnchor b ⁻¹' S) ≠ ⊤ ∧
    μ.real (idealTileAnchor b ⁻¹' S) =
      (Nat.card {x : E // x ∈ L ∧ x ∈ S} : ℝ) * μ.real (ZSpan.fundamentalDomain b) := by
  let P := {x : E // x ∈ L ∧ x ∈ S}
  have hf : ((L : Set E) ∩ S).Finite := by
    rw [Set.inter_comm]
    change (S ∩ (L.toAddSubgroup : Set E)).Finite
    have : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
    exact finite_isBounded_inter_isClosed hS inferInstance
  letI : Fintype P := hf.fintype
  let U := fun i : P => (fun x : E => x + -i.val) ⁻¹' ZSpan.fundamentalDomain b
  have he (x : E) (i : P) : x ∈ U i ↔ idealTileAnchor b x = i.val :=
    ideal_tile_anchor b x i.val (hL.symm ▸ i.property.1)
  have hu : (idealTileAnchor b ⁻¹' S) = ⋃ i, U i := by
    ext x
    rw [Set.mem_iUnion,Set.mem_preimage]
    constructor
    · intro hx
      have hl : idealTileAnchor b x ∈ L := hL ▸ (ZSpan.floor b x).property
      exact ⟨⟨_,hl,hx⟩,(he _ _).mpr rfl⟩
    · rintro ⟨i,hi⟩
      rw [(he x i).mp hi]
      exact i.property.2
  have hm (i : P) : MeasurableSet (U i) :=
    (ZSpan.fundamentalDomain_measurableSet b).preimage (by fun_prop)
  have hv (i : P) : μ (U i) = μ (ZSpan.fundamentalDomain b) :=
    measure_preimage_add_right μ _ _
  have ht (i : P) : μ (U i) ≠ ⊤ := by
    rw [hv]
    exact (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne
  have hp : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hi hj =>
      hij (Subtype.ext (((he x i).mp hi).symm.trans ((he x j).mp hj)))
  rw [hu]
  refine ⟨MeasurableSet.iUnion hm,?_,?_⟩
  · rw [measure_iUnion hp hm,tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun i _ => ht i
  rw [measureReal_iUnion_fintype hp hm ht]
  simp only [measureReal_def,hv,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card]

end Cells
open NumberField.mixedEmbedding.fundamentalCone
variable {F : Type} [Field F] [NumberField F]
local notation "D" => (Ideal (𝓞 F))⁰
local notation "d" => Module.finrank ℚ F

theorem ideal_cone_body_volume {t : ℝ} (ht : 0 ≤ t) :
    volume.real (t • idealConeBody F) = t^d * volume.real (idealConeBody F) := by
  rw [measureReal_def,Measure.addHaar_smul_of_nonneg volume ht,
    mixedEmbedding.finrank,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    measureReal_def]

/-- The radius is independent of t, even for an ideal representative
of large norm. The implied constant may depend on the lattice. -/
theorem ideal_cone_discrepancy [IsTotallyReal F] (J : D) : idealConeDiscrepancy J := by
  let I := FractionalIdeal.mk0 F J
  let b := fractionalIdealLatticeBasis F I
  let L := idealLattice F I
  let V := ZLattice.covolume L volume
  have hV : 0 < V := ZLattice.covolume_pos L volume
  have hv : V = volume.real (ZSpan.fundamentalDomain b) :=
    ZLattice.covolume_eq_measure_fundamentalDomain L volume (fundamentalDomain_idealLattice F I)
  obtain ⟨r,hr⟩ := isBounded_iff_forall_norm_le.mp (ZSpan.fundamentalDomain_isBounded b)
  obtain ⟨B,hB,hE⟩ := ideal_cone_boundary_volume F r
  refine ⟨B/V,div_nonneg hB hV.le,?_⟩
  intro t ht
  let S := t • idealConeBody F
  have hS : Bornology.IsBounded S := (isBounded_normLeOne F).smul₀ t
  have hm : MeasurableSet S := (measurableSet_normLeOne F).const_smul₀ t
  obtain ⟨hu,hf,he⟩ := ideal_tile_volume b volume L (span_idealLatticeBasis F I) S hS
  have err := (abs_measureReal_sub_le_measureReal_symmDiff' hu.nullMeasurableSet
    hm.nullMeasurableSet hf hS.measure_lt_top.ne).trans
    (hE t ht _ (ideal_tile_error b S hr)).2
  have hs : volume.real S = t^d * volume.real (idealConeBody F) :=
    ideal_cone_body_volume (zero_le_one.trans ht)
  rw [he,← hv,hs] at err
  change |(Nat.card (idealConePoints J t) : ℝ) - _ / V| ≤ B/V * _
  rw [div_mul_eq_mul_div,sub_div' hV.ne',abs_div,abs_of_pos hV]
  exact div_le_div_of_nonneg_right err hV.le

/-- A real embedding rules out a primitive root of order > 2.
This also handles the totally real fields of even degree. -/
theorem ideal_cone_torsion (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    (NumberField.Units.torsionOrder F : ℕ) = 2 := by
  change Fintype.card (NumberField.Units.torsion F) = 2
  refine le_antisymm ?_ (Fintype.one_lt_card_iff.mpr
    ⟨1,⟨-1,neg_one_mem_torsion⟩,by simp [← Subtype.coe_ne_coe]⟩)
  obtain ⟨x,hx⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
    (inferInstance : IsCyclic (NumberField.Units.torsion F))
  rw [Nat.card_eq_fintype_card] at hx
  by_contra! h
  have hx' : orderOf x.val = orderOf x := orderOf_injective (NumberField.Units.torsion F).subtype Subtype.val_injective x
  rw [← hx,← hx',← orderOf_units,← orderOf_submonoid] at h
  have hz := IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt h
    (IsPrimitiveRoot.orderOf (x.1 : F))
  exact (Module.finrank_pos (R:=ℚ) (M:=F)).ne' ((IsTotallyReal.finrank F).trans hz)

/-- Full coefficient, with all ordinary classes and the two roots of
unity accounted for. -/
def idealClassResidue (F : Type) [Field F] [NumberField F] : ℝ :=
  2^(Module.finrank ℚ F - 1) * classNumber F * NumberField.Units.regulator F /
    Real.sqrt |(discr F : ℝ)|

theorem ideal_cone_residue (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    (classNumber F:ℝ) * idealConeSlope F = idealClassResidue F := by
  have h : volume.real (idealConeBody F) =
      2^(Module.finrank ℚ F) * NumberField.Units.regulator F := by
    change (volume (normLeOne F)).toReal = _
    rw [volume_normLeOne,IsTotallyReal.nrComplexPlaces_eq_zero,pow_zero,mul_one,
      ← IsTotallyReal.finrank,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (NumberField.Units.regulator_pos F).le]
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have he : (2:ℝ)^(Module.finrank ℚ F) = 2^(Module.finrank ℚ F - 1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel hd]
  rw [idealConeSlope,ideal_cone_torsion,h,he,idealClassResidue]
  push_cast
  ring

/-- Unconditional coefficient estimate for the trace and harmonic
formulas, on the exact norm fibers used in ideal_count_normalized. -/
theorem ideal_cone_unconditional (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    (Module.finrank ℚ F = 1 → idealClassResidue F = 1) ∧
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m : ℕ, 1 ≤ m →
      |(↑(∑ k ∈ Finset.Icc 1 m, (idealNormFiber F k).card) : ℝ) - idealClassResidue F*m|
        ≤ A * (m : ℝ)^(1-1/(Module.finrank ℚ F:ℝ)) := by
  rw [← ideal_cone_residue F]
  refine ideal_cone_coefficients fun C => ?_
  obtain ⟨J,hJ⟩ := ClassGroup.mk0_surjective C⁻¹
  exact ⟨J,hJ,ideal_cone_discrepancy J⟩

open Filter Topology

/-- The coefficient in the ideal count, in the right residue and in
the harmonic sum is determined by the same class number and regulator.
The full error constant is independent of the subsequent deletion. -/
theorem ideal_class_count_normalized (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    let κ := idealClassResidue F
    let δ := 1/(Module.finrank ℚ F : ℝ)
    0 < δ ∧ δ ≤ 1 ∧ 0 < κ ∧
    Tendsto (fun x : ℝ => (x:ℂ) * ttDeletedZeta (F:=F) ∅ (1+x)) (𝓝[>] 0) (𝓝 (κ:ℂ)) ∧
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ Y : ℝ, 1 ≤ Y → |ttIdealCount F Y - κ*Y| ≤ C*Y^(1-δ)) ∧
      ∀ E : Finset (FinitePlace F),
        let k := κ / zetaWW E
        0 < k ∧
        (∀ Y : ℝ, 0 < Y →
          |((awayIdeals (mixedPrimeSet E) Y).card:ℝ) - k*Y| ≤
            (2:ℝ)^(removedPrimeIdeals E).card * (C+|κ|) * Y^(1-δ)) ∧
        Tendsto (fun Y : ℝ => ((awayIdeals (mixedPrimeSet E) Y).card:ℝ) / Y)
          atTop (𝓝 k) ∧
        Tendsto (fun x : ℝ => (x:ℂ) * ttDeletedZeta E (1+x)) (𝓝[>] 0) (𝓝 (k:ℂ)) ∧
        ∃ B : ℝ, ∀ Y : ℝ, 1 ≤ Y →
          |idealHarmonic (mixedPrimeSet E) Y - k*Real.log Y| ≤ B := by
  intro κ δ
  obtain ⟨one,coeff⟩ := ideal_cone_unconditional F
  obtain ⟨hd,hu,hk,C,hC,count,deleted⟩ :=
    ideal_count_normalized (F:=F) one (fun _ => coeff)
  refine ⟨hd,hu,hk,tt_zeta_residue hd hC count,C,hC,count,?_⟩
  intro E k
  obtain ⟨he,eq,h⟩ := deleted E
  rw [eq] at he h
  exact ⟨he,h⟩

end QuadraticTwists.Hilbert.Hecke
