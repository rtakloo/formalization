import HilbertTTLatticeQuotient

/-! §27, v1 lines 6403–6433. Normalized volume on the torus ℝ^V/Λ. The
reduction map pushes Lebesgue measure on the fundamental parallelepiped
to the covolume N(I)√|disc| times the probability Haar measure of the
unit torus. This is the division by the covolume on the dual side. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Oscillation Real
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 1600000

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem tt_circle_pushforward :
    Measure.map (fun t : ℝ => (t : UnitAddCircle)) (volume.restrict (Set.Ico (0:ℝ) 1)) =
      (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  have h := (UnitAddCircle.measurePreserving_mk 0).map_eq
  rw [zero_add,← Measure.restrict_congr_set Ico_ae_eq_Ioc] at h
  rw [h,AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul]

theorem tt_cube_pushforward (ι : Type) [Fintype ι] :
    Measure.map (fun (y : ι → ℝ) (i : ι) => (y i : UnitAddCircle))
      ((volume : Measure (ι → ℝ)).restrict (Set.univ.pi fun _ => Set.Ico (0:ℝ) 1)) =
      Measure.pi (fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
  have hcoe : Measurable (fun t : ℝ => (t : UnitAddCircle)) :=
    QuotientAddGroup.continuous_mk.measurable
  have hP : Measurable (fun (y : ι → ℝ) (i : ι) => (y i : UnitAddCircle)) :=
    measurable_pi_lambda _ (fun i => hcoe.comp (measurable_pi_apply i))
  rw [volume_pi,Measure.restrict_pi_pi]
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hP (MeasurableSet.univ_pi hs)]
  have hpre : (fun (y : ι → ℝ) (i : ι) => (y i : UnitAddCircle)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => (fun t : ℝ => (t : UnitAddCircle)) ⁻¹' s i) := rfl
  rw [hpre,Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← tt_circle_pushforward,Measure.map_apply hcoe (hs i)]

theorem tt_torus_volume (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Measure.map (ttTorusMap I)
      (volume.restrict (ZSpan.fundamentalDomain (ttLatticeBasis I))) =
    ENNReal.ofReal (idealCov I) • Measure.pi (fun _ : InfinitePlace F =>
      (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
  let T := (ttTorusBasis I).equivFunL
  let Q : Set (InfinitePlace F → ℝ) := Set.univ.pi fun _ => Set.Ico (0:ℝ) 1
  have hQ : MeasurableSet Q := MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  have hT : Measurable T := T.continuous.measurable
  have hD : T ⁻¹' Q = ZSpan.fundamentalDomain (ttLatticeBasis I) := by
    rw [← tt_torus_domain]
    exact Set.ext fun x => ⟨fun h v => h v (Set.mem_univ v),fun h v _ => h v⟩
  have hcoe : Measurable (fun t : ℝ => (t : UnitAddCircle)) :=
    QuotientAddGroup.continuous_mk.measurable
  have hP : Measurable (fun (y : InfinitePlace F → ℝ) (i : InfinitePlace F) =>
      (y i : UnitAddCircle)) :=
    measurable_pi_lambda _ (fun i => hcoe.comp (measurable_pi_apply i))
  have hν : Measure.map T volume = ENNReal.ofReal (idealCov I) • volume := by
    have h1 := Measure.addHaarMeasure_unique (Measure.map T volume)
      (TopologicalSpace.PositiveCompacts.piIcc01 (InfinitePlace F))
    rw [addHaarMeasure_eq_volume_pi] at h1
    have h2 : (Measure.map T volume) Q = ENNReal.ofReal (idealCov I) := by
      rw [Measure.map_apply hT hQ,hD,tt_domain_volume]
    have h3 : (volume : Measure (InfinitePlace F → ℝ)) Q = 1 := by
      simp [Q,volume_pi_pi]
    rw [h1,Measure.smul_apply,smul_eq_mul,h3,mul_one] at h2
    rw [h1,h2]
  have he : ttTorusMap I = (fun (y : InfinitePlace F → ℝ) (i : InfinitePlace F) =>
      (y i : UnitAddCircle)) ∘ T := rfl
  rw [he,← Measure.map_map hP hT,← hD,← Measure.restrict_map hT hQ,hν,Measure.restrict_smul,
    Measure.map_smul,tt_cube_pushforward]

end QuadraticTwists.Hilbert.Hecke
