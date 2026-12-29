import HilbertHarmonicDualLevels
import HilbertConductorVolumes

/-! §22, lines 5109–5112. Positive mass at the two smallest conductors
via a lower bound for the index of the level-one subgroup. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "H" => harmonicDualLevel w L 1
local notation "U" => harmonicDualLevel w L 0
local notation "e" => fun m => L.H.e (projAt w m)
local notation "ν₀" => L.D.μ

theorem harmonic_lower_entry_excludes (m : InvertibleAt w)
    (hd : ‖m.val.det‖ = 1) (h : ‖m.val 1 0‖ = 1) : e m ∉ H := by
  rintro ⟨n,hn,he⟩
  have eq : projAt w n = projAt w m := L.H.e.injective he
  obtain ⟨s,hs⟩ := Quotient.exact eq
  rw [← hs,Matrix.det_smul,norm_mul,norm_pow,hn.1,mul_one,Fintype.card_fin] at hd
  have hu : ‖s.val‖ = 1 := by nlinarith [norm_nonneg s.val]
  rw [← hs,Matrix.smul_apply,smul_eq_mul,norm_mul,hu,one_mul] at h
  have hq : 1 < q := by exact_mod_cast one_lt_absNorm w.maximalIdeal
  have hb := hn.2.2.2.1
  rw [h,pow_one] at hb
  exact not_le.mpr (inv_lt_one_of_one_lt₀ hq) hb

theorem harmonic_three_cosets :
    ∃ a b : L.D.G, a ∈ U ∧ b ∈ U ∧ a ∉ H ∧ b ∉ H ∧ a⁻¹*b ∉ H := by
  let m : InvertibleAt w := ⟨!![1,0;1,1],by simp [Matrix.det_fin_two]⟩
  let n : InvertibleAt w := ⟨!![0,-1;1,0],by simp [Matrix.det_fin_two]⟩
  let p : InvertibleAt w := ⟨!![0,-1;1,1],by simp [Matrix.det_fin_two]⟩
  have eq : e m * e p = e n := by
    rw [← L.H.mul]
    apply congrArg L.H.e
    apply congrArg (projAt w)
    apply Subtype.ext
    change m.val * p.val = n.val
    ext i j
    fin_cases i <;> fin_cases j <;> simp [m,n,p,Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨e m,e n,⟨m,by simp [m,levelRep,Matrix.det_fin_two],rfl⟩,
    ⟨n,by simp [n,levelRep,Matrix.det_fin_two],rfl⟩,?_,?_,?_⟩
  · exact harmonic_lower_entry_excludes w L m (by simp [m,Matrix.det_fin_two]) (by simp [m])
  · exact harmonic_lower_entry_excludes w L n (by simp [n,Matrix.det_fin_two]) (by simp [n])
  rw [← eq,inv_mul_cancel_left]
  exact harmonic_lower_entry_excludes w L p (by simp [p,Matrix.det_fin_two]) (by simp [p])

theorem harmonic_three_volume : 3 * (ν₀).real (H) ≤ (ν₀).real (U) := by
  obtain ⟨a,b,ha,hb,na,nb,nab⟩ := harmonic_three_cosets w L
  let C (g : L.D.G) := (fun z => g⁻¹*z) ⁻¹' (H : Set L.D.G)
  have meas (g) : MeasurableSet (C g) :=
    ((harmonic_dual_level_topology w L 1).1.preimage (continuous_const.mul continuous_id)).measurableSet
  have vol (g) : (ν₀) (C g) = (ν₀) (H) := measure_preimage_mul _ _ _
  have sub (g) (hg : g ∈ U) : C g ⊆ (U : Set L.D.G) := by
    intro z hz
    have incl : H ≤ U := by
      rintro _ ⟨m,⟨hd,h₁,h₂,h₃,h₄⟩,rfl⟩
      have hq : 1 < q := by exact_mod_cast one_lt_absNorm w.maximalIdeal
      exact ⟨m,⟨hd,h₁,h₂,h₃.trans (by simpa using (inv_lt_one_of_one_lt₀ hq).le),h₄⟩,rfl⟩
    simpa only [mul_inv_cancel_left] using (U).mul_mem hg (incl (show g⁻¹*z ∈ H from hz))
  have dis (g h : L.D.G) (ne : g⁻¹*h ∉ H) : Disjoint (C g) (C h) := by
    apply Set.disjoint_left.mpr
    intro z hz ht
    apply ne
    have hh := (H).mul_mem (show g⁻¹*z ∈ H from hz) ((H).inv_mem (show h⁻¹*z ∈ H from ht))
    simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using hh
  have h := measure_mono (μ:=L.D.μ) (Set.union_subset (Set.union_subset
    (sub 1 (U).one_mem) (sub a ha)) (sub b hb))
  rw [measure_union (Set.disjoint_union_left.mpr ⟨dis 1 b (by simpa using nb), (dis a b nab)⟩) (meas b),
    measure_union (dis 1 a (by simpa using na)) (meas a),vol,vol,vol] at h
  have fin := (harmonic_dual_level_topology w L 1).2.measure_lt_top (μ:=L.D.μ)
  have h' := ENNReal.toReal_mono ((harmonic_dual_level_topology w L 0).2.measure_lt_top.ne) h
  rw [ENNReal.toReal_add (ENNReal.add_lt_top.mpr ⟨fin,fin⟩).ne fin.ne,
    ENNReal.toReal_add fin.ne fin.ne] at h'
  unfold Measure.real
  linarith


theorem harmonic_low_conductor_mass (label : L.D.Ω → LocalLabel)
    (finite : ∀ r a, FiniteDimensional ℂ (invariantSpace L.D (harmonicDualLevel w L r) a))
    (dim : ∀ r a, Module.finrank ℂ (invariantSpace L.D (harmonicDualLevel w L r) a) = r+1-(label a).1) :
    0 < L.pl.real {a | (label a).1 = 0} ∧ 0 < L.pl.real {a | (label a).1 = 1} ∧
    (∃ a, (label a).1 = 0) ∧ (∃ a, (label a).1 = 1) := by
  have hz := harmonic_dual_level_mass w L 0
  have ho := harmonic_dual_level_mass w L 1
  have hn : (ν₀) (U) ≠ 0 := by
    intro h
    simp [Measure.real,h] at hz
  letI : L.D.μ.IsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_compact _
    (harmonic_dual_level_topology w L 0).2 hn
  have eq := exact_conductor_volume L.D L.pl L.hp (fun a => (label a).1)
    (harmonicDualLevel w L) (fun r => (harmonic_dual_level_topology w L r).1)
    (fun r => (harmonic_dual_level_topology w L r).2) finite dim
  have zero : 0 < L.pl.real {a | (label a).1 = 0} := by
    rw [(eq 0).2.2]
    simpa [sublevelMass] using hz
  have one : 0 < L.pl.real {a | (label a).1 = 1} := by
    rw [(eq 1).2.2]
    have h := harmonic_three_volume w L
    have hs : 2 * (ν₀).real (H) < (ν₀).real (U) := by linarith
    simp [sublevelMass]
    field_simp
    rw [div_lt_div_iff₀ hz (mul_pos ho hz)]
    nlinarith [mul_lt_mul_of_pos_right hs hz]
  have wit (n : ℕ) (hp : 0 < L.pl.real {a | (label a).1 = n}) : ∃ a, (label a).1 = n := by
    by_contra he
    have empty : {a | (label a).1 = n} = ∅ := by
      ext a
      exact iff_of_false (fun ha => he ⟨a,ha⟩) (by simp)
    rw [empty] at hp
    simp at hp
  exact ⟨zero,one,wit 0 zero,wit 1 one⟩

theorem harmonic_mixed_low_conductors (A : MixedFamily w L) :
    0 < L.pl.real {a | (A.label a).1 = 0} ∧ 0 < L.pl.real {a | (A.label a).1 = 1} ∧
    (∃ a, (A.label a).1 = 0) ∧ (∃ a, (A.label a).1 = 1) := by
  have eq (r) : harmonicDualLevel w L r = A.family.levels r := by
    ext g
    exact (A.family.member r g).symm
  apply harmonic_low_conductor_mass w L A.label
  · intro r a
    rw [eq]
    exact A.family.finite r a
  intro r a
  rw [eq]
  exact A.family.dim r a

end QuadraticTwists.Hilbert.Hecke
