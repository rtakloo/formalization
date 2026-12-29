import HilbertHarmonicCommonShell
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-! §24, lines 5516–5519. Obtain simultaneous Satake vectors on the
finite target level from commuting degree-one restrictions. The family
of places may be infinite. No simplicity of the eigencharacters is used. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Module
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical InnerProductSpace

theorem harmonic_joint_span {D W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (Y : Submodule ℂ W) [FiniteDimensional ℂ Y] (T : D → Module.End ℂ Y)
    (sym : ∀ w, (T w).IsSymmetric)
    (comm : ∀ w v, w ≠ v → Commute (T w) (T v)) :
    ∃ (I : Type) (u : I → Y), Y = Submodule.span ℂ (Set.range fun i => (u i : W)) ∧
      ∀ i, (u i : W) ≠ 0 ∧ ∀ w, ∃ c : ℂ, T w (u i) = c • u i := by
  let I := {x : Y // (x : W) ≠ 0 ∧ ∀ w, ∃ c : ℂ, T w x = c • x}
  let u : I → Y := Subtype.val
  refine ⟨I,u,?_,fun i => i.property⟩
  let S := Submodule.span ℂ (Set.range fun i => (u i : W))
  apply le_antisymm
  · have h : (⊤ : Submodule ℂ Y) ≤ S.comap Y.subtype := by
      rw [← LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute sym comm]
      apply iSup_le
      intro χ x hx
      by_cases hz : (x : W) = 0
      · change (x : W) ∈ S
        rw [hz]
        exact S.zero_mem
      have hi : ∀ w, ∃ c : ℂ, T w x = c • x := fun w =>
        ⟨χ w,Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hx w)⟩
      exact Submodule.subset_span (s := Set.range fun i => (u i : W)) ⟨⟨x,hz,hi⟩,rfl⟩
    intro x hx
    exact h (show (⟨x,hx⟩ : Y) ∈ (⊤ : Submodule ℂ Y) from trivial)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (u i).property

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
  (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
  (n : InfinitePlace F → ℕ)
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)

variable (E : Finset (FinitePlace F)) (B : Ideal (𝓞 F))
local notation "V" => KLFixed ν (harmonicArchSpace ν n) B
local notation "Good" => {w : FinitePlace F // w ∉ E}

theorem harmonic_joint_satake [FiniteDimensional ℂ (V)]
    (away : ∀ w ∉ E, localExponent B w = 0)
    (T : Good → Module.End ℂ (V))
    (restricts : ∀ w z, (T w z : H) = harmonicDegreeOne w.val ν z)
    (comm : ∀ w v, w ≠ v → Commute (T w) (T v))
    (bound : ∀ w ∉ E, harmonicLevelBound w ν n B ⊤) :
    ∃ (I : Type) (u : I → H) (α : I → FinitePlace F → ℂˣ),
      V = Submodule.span ℂ (Set.range u) ∧
      (∀ i, u i ≠ 0) ∧ (∀ i, ∀ w ∉ E, ‖(α i w:ℂ)‖ = 1) ∧
      ∀ i, ∀ w ∉ E, harmonicDegreeOne w ν (u i) =
        ((Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ):ℂ) *
          ((α i w:ℂ)+(α i w:ℂ)⁻¹)) • u i := by
  have sph (w : FinitePlace F) (hw : w ∉ E) (z : V) : (z : H) ∈ harmonicUnitSpace w ν := by
    intro k hk
    apply z.property.2
    intro a
    by_cases e : a = w
    · subst a
      rwa [tt_finsert_same,away w hw,kOneImage_zero]
    rw [tt_finsert_other _ _ e]
    exact harmonic_kl_one B a
  have sym : ∀ w, (T w).IsSymmetric := by
    intro w x y
    change ⟪(T w x : H),(y : H)⟫_ℂ = ⟪(x : H),(T w y : H)⟫_ℂ
    rw [restricts,restricts]
    exact (harmonic_degree_symmetric w.val ν x y (sph _ w.property _) (sph _ w.property _)).symm
  obtain ⟨I,u,hspan,hu⟩ := harmonic_joint_span (V) T sym comm
  have roots (i : I) (w : FinitePlace F) : ∃ a : ℂˣ, ‖(a:ℂ)‖ = 1 ∧ (w ∉ E →
      harmonicDegreeOne w ν (u i) = ((Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ):ℂ) *
        ((a:ℂ)+(a:ℂ)⁻¹)) • (u i : H)) := by
    by_cases hw : w ∈ E
    · exact ⟨1,by simp,fun h => (h hw).elim⟩
    obtain ⟨c,hc⟩ := (hu i).2 ⟨w,hw⟩
    have eig : harmonicDegreeOne w ν (u i) = c • (u i : H) := by
      rw [← show (T ⟨w,hw⟩ (u i) : H) = harmonicDegreeOne w ν (u i) from restricts _ _,hc]
      rfl
    have f := sph w hw (u i)
    have ne := (hu i).1
    have hb := bound w hw _ (u i).property trivial f ne c eig
    have hq : 0 < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast zero_lt_one.trans (one_lt_absNorm w.maximalIdeal)
    have hr := Real.sqrt_pos.mpr hq
    have h : |c.re / Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)| ≤ 2 := by
      rw [abs_div,abs_of_pos hr]
      exact (div_le_div_of_nonneg_right (Complex.abs_re_le_norm c) hr.le).trans hb
    obtain ⟨a,ha,ht⟩ := harmonic_tempered_parameter _ h
    rw [Complex.ofReal_div,harmonic_degree_real w ν _ f ne c eig] at ht
    refine ⟨a,ha,fun _ => ?_⟩
    rw [ht,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne'),eig]
  choose α hα using roots
  exact ⟨I,fun i => (u i : H),α,hspan,fun i => (hu i).1,
    fun i w _ => (hα i w).1,fun i w hw => (hα i w).2 hw⟩

end QuadraticTwists.Hilbert.Hecke
