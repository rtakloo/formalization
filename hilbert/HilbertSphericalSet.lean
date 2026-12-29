import HilbertEulerScalar
import HilbertOldLevel
import HilbertIndexRange

/-! §24. The integral determinant shells in the projective quotient.
An integral representative of prescribed determinant norm lies in
a compact subset of the invertible matrices. Scaling is performed
before taking the quotient, so no choice of measurable section is
needed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Matrix
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
attribute [local instance] localMeas localBorel localProper hHaar
local notation "K" => fieldAt w
local notation "M₂" => Matrix (Fin 2) (Fin 2) K
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)

def projMeas : MeasurableSpace (ProjectiveAt w) := borel _
attribute [local instance] projMeas
theorem projBorel : BorelSpace (ProjectiveAt w) := ⟨rfl⟩
attribute [local instance] projBorel

def sphericalSet (r : ℕ) := projAt w '' {m | integralMatrix w m.val r}
def sphericalTest (r : ℕ) := (sphericalSet w r).indicator (fun _ => (shellWeight w r:ℂ))

theorem spherical_set_iff (r : ℕ) (m : InvertibleAt w) :
    projAt w m ∈ sphericalSet w r ↔ integralMatrix w m.val r := by
  refine ⟨?_,fun h => ⟨m,h,rfl⟩⟩
  rintro ⟨n,hn,e⟩
  obtain ⟨s,hs⟩ := Quotient.exact e
  rw [← hs,integral_scale w _ _ s.ne_zero]
  exact hn

theorem spherical_test_matrix (r : ℕ) (m : InvertibleAt w) :
    sphericalTest w r (projAt w m) = sphericalMatrix w r m.val := by
  simp only [sphericalTest,Set.indicator,spherical_set_iff,sphericalMatrix]

theorem spherical_set_open (r : ℕ) : IsOpen (sphericalSet w r) :=
  projective_open w _ ((matrix_locus_open w r).preimage continuous_subtype_val)

def sphericalWindow (r : ℕ) : Set M₂ :=
  {m | (∀ i j, ‖m i j‖ ≤ 1) ∧ ‖m.det‖ = q^(-(r:ℝ))}

theorem spherical_window_compact (r : ℕ) : IsCompact (sphericalWindow w r) := by
  have hb : IsCompact {y : K | ‖y‖ ≤ 1} := by
    simpa [Metric.closedBall,dist_zero_right] using isCompact_closedBall (0:K) 1
  have hc : IsCompact {m : M₂ | ∀ i j, ‖m i j‖ ≤ 1} :=
    isCompact_pi_infinite (s:=fun _ : Fin 2 => {v : Fin 2 → K | ∀ j, ‖v j‖ ≤ 1})
      (fun _ => isCompact_pi_infinite (s:=fun _ : Fin 2 => {y : K | ‖y‖ ≤ 1}) (fun _ => hb))
  exact hc.inter_right (isClosed_eq (continuous_id' (X:=M₂)).matrix_det.norm continuous_const)

theorem spherical_window_image (r : ℕ) :
    sphericalSet w r =
      projAt w '' ((Subtype.val : InvertibleAt w → M₂) ⁻¹' sphericalWindow w r) := by
  ext g
  refine Quotient.inductionOn g ?_
  intro m
  change projAt w m ∈ sphericalSet w r ↔ projAt w m ∈ _
  rw [spherical_set_iff]
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  constructor
  · rintro ⟨t,ht,hb⟩
    have hn : t ≠ 0 := by
      intro e
      rw [e,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at ht
      exact (Real.rpow_pos_of_pos hq _).ne ht
    refine ⟨scaleAt w (Units.mk0 t hn) m,?_,(Quotient.sound (s:=scalarRel w) ⟨_,rfl⟩).symm⟩
    change (t • m.val) ∈ sphericalWindow w r
    exact ⟨hb,by rw [det_smul,norm_mul,norm_pow,Fintype.card_fin,ht]⟩
  rintro ⟨n,hn,he⟩
  rw [← spherical_set_iff,← he,spherical_set_iff]
  exact ⟨1,by rw [norm_one,one_pow,one_mul]; exact hn.2,fun i j => by rw [one_mul]; exact hn.1 i j⟩

theorem spherical_set_compact (r : ℕ) : IsCompact (sphericalSet w r) := by
  rw [spherical_window_image]
  apply IsCompact.image _ (show Continuous (projAt w) from continuous_coinduced_rng)
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,Set.image_preimage_eq_of_subset]
  · exact spherical_window_compact w r
  intro m hm
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  exact ⟨⟨m,norm_ne_zero_iff.mp (hm.2.symm ▸ (Real.rpow_pos_of_pos hq _).ne')⟩,rfl⟩

theorem spherical_zero : sphericalSet w 0 = projAt w '' {m | levelRep w 0 m} := by
  rw [spherical_window_image]
  apply congrArg (Set.image (projAt w))
  ext m
  simp only [Set.mem_preimage,sphericalWindow,Set.mem_setOf_eq,levelRep,Nat.cast_zero,
    neg_zero,Real.rpow_zero,pow_zero,inv_one,Fin.forall_fin_two]
  tauto

theorem spherical_sigma (μ : Measure (ProjectiveAt w)) [IsFiniteMeasureOnCompacts μ] :
    SigmaFinite μ := by
  have he : ⋃ r, sphericalSet w r = Set.univ := by
    apply Set.eq_univ_of_forall
    intro g
    refine Quotient.inductionOn g ?_
    intro m
    obtain ⟨r,hr⟩ := matrix_exponent w m.val m.property
    exact Set.mem_iUnion.mpr ⟨r,m,hr,rfl⟩
  let s : μ.FiniteSpanningSetsIn {A | IsCompact A} :=
    { set := sphericalSet w
      set_mem := spherical_set_compact w
      finite := fun r => (spherical_set_compact w r).measure_lt_top
      spanning := he }
  exact s.sigmaFinite

theorem spherical_integrable (μ : Measure (ProjectiveAt w)) [IsFiniteMeasureOnCompacts μ]
    (r : ℕ) (b : ProjectiveAt w → ℂ) (hb : Continuous b) :
    IntegrableOn b (sphericalSet w r) μ := by
  have hk := spherical_set_compact w r
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hb.continuousOn
  have hi : IntegrableOn (fun _ => C) (sphericalSet w r) μ := integrableOn_const.mpr (Or.inr hk.measure_lt_top)
  exact Integrable.mono' hi
    hb.aestronglyMeasurable (ae_restrict_of_forall_mem (spherical_set_open w r).measurableSet hC)

theorem finite_test_good {S : Set (Ideal (𝓞 F))} {X : ℝ} (I : Ideal (𝓞 F))
    (bad : Finset (FinitePlace F)) (he : ∀ v ∈ bad, v.maximalIdeal.asIdeal ∈ S)
    (t : LocalTests F) (j : Places S X) (m : InvertibleAt (goodPlace j)) :
    finiteTest (heckeExponents (S:=S) («K»:=X) I) bad t (goodPlace j) m.val =
      sphericalTest (goodPlace j) (heckeExponents I j) (projAt (goodPlace j) m) := by
  have hn : goodPlace j ∉ bad := fun h => Finset.disjoint_left.mp (good_disjoint bad he X) h
    (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have h : ∃ k : Places S X, goodPlace k = goodPlace j := ⟨j,rfl⟩
  rw [finiteTest,if_neg hn,dif_pos h,good_inj h.choose_spec,spherical_test_matrix]

theorem finite_test_omitted {S : Set (Ideal (𝓞 F))} {X : ℝ} (I : Ideal (𝓞 F))
    (bad : Finset (FinitePlace F)) (t : LocalTests F)
    (hb : w ∉ bad) (ho : ¬∃ j : Places S X, goodPlace j = w) (m : InvertibleAt w) :
    finiteTest (heckeExponents (S:=S) («K»:=X) I) bad t w m.val =
      sphericalTest w 0 (projAt w m) := by
  rw [finiteTest,if_neg hb,dif_neg ho,spherical_test_matrix]

end QuadraticTwists.Hilbert.Hecke
