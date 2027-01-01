import Manin.HomSmoothedUnfolding
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.MeasureTheory.Group.Prod

/-! The right Haar disintegration (13.5), from invariance and Tonelli.

`HomUnfoldingData` has the measure identity (13.5) as its field `haar`. Here that field is derived,
in the same coordinates g = h̄ d(ℓ) σ_z(y), from more elementary facts:

* dg is right invariant, and μ is a right Haar measure on the kernel of Log_z;
* right translation by x changes the orbit measure ν by the factor exp(c(g) − c(g x⁻¹)), where c is
  the exponent. This is the transformation law of a metric measure (`HomRhdMetric`);
* the two sides of (13.5) agree on one set of finite positive measure (`HomRhdNormalized`).

The mass is not put in: it is the μ-measure of the set of representatives of the kernel quotient,
and `hom_rhd_quotient_mass` shows that it occurs once, with exponent one.

The last section is an instance. The group is ℝ ⋉ ℝ², noncommutative and unimodular, the stabilizer
is the ax + b group, which is not unimodular, the mass is 2, and the exponent y − a depends on the
orbit and on the character coordinate. No adelic group is treated. -/

namespace Manin

open Filter MeasureTheory Set
open scoped ENNReal

/-! ### Measures -/

section Measures

/-- Push-forward of a density that is a function of the image. -/
theorem hom_rhd_map_density {X X' : Type*} [MeasurableSpace X] [MeasurableSpace X']
    (μ : Measure X) {f : X → X'} (hf : Measurable f) {ρ : X' → ℝ≥0∞} (hρ : Measurable ρ) :
    (μ.withDensity fun x => ρ (f x)).map f = (μ.map f).withDensity ρ := by
  ext S hS
  rw [Measure.map_apply hf hS, withDensity_apply _ (hf hS), withDensity_apply _ hS,
    setLIntegral_map hS hρ hf]

/-- A nonzero σ-finite measure has a set of finite positive measure. -/
theorem hom_rhd_finite_set {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (hμ : μ ≠ 0) : ∃ S, μ S ≠ 0 ∧ μ S ≠ ∞ := by
  have h : μ (⋃ n, spanningSets μ n) ≠ 0 := by
    rw [iUnion_spanningSets]; exact Measure.measure_univ_ne_zero.mpr hμ
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null h
  exact ⟨_, hn.ne', (measure_spanningSets_lt_top μ n).ne⟩

/-- A scalar on the second factor of a product measure. -/
theorem hom_rhd_prod_smul {X X' : Type*} [MeasurableSpace X] [MeasurableSpace X']
    (μ : Measure X) (ν : Measure X') [SFinite ν] (c : ℝ≥0∞) :
    μ.prod (c • ν) = c • μ.prod ν := by
  ext S hS
  rw [Measure.smul_apply, Measure.prod_apply hS, Measure.prod_apply hS, smul_eq_mul,
    ← lintegral_const_mul _ (measurable_measure_prodMk_left hS)]
  rfl

/-- Uniqueness of right Haar measure, with the constant read off from one set. -/
theorem hom_rhd_right_unique {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] (μ ν : Measure G) [SigmaFinite μ] [SigmaFinite ν] [μ.IsMulRightInvariant]
    [ν.IsMulRightInvariant] {S : Set G} (h0 : ν S ≠ 0) (h1 : ν S ≠ ∞) :
    μ = (μ S / ν S) • ν := by
  have h2 := measure_eq_div_smul μ.inv ν.inv (s := S⁻¹)
    (by rwa [Measure.inv_apply, inv_inv]) (by rwa [Measure.inv_apply, inv_inv])
  rw [Measure.inv_apply, Measure.inv_apply, inv_inv] at h2
  have h3 := congrArg Measure.inv h2
  rwa [Measure.inv_inv, Measure.inv_def, Measure.map_smul, ← Measure.inv_def,
    Measure.inv_inv] at h3

/-- **The mass occurs once.** Let Q = Λ\K with a section s and a right invariant probability
measure π. Then a right Haar measure μ on K, restricted to the representatives s(Q), is
μ(s(Q)) times the image of π. The mass is finite, and positive if μ ≠ 0. -/
theorem hom_rhd_quotient_mass {K Q : Type*} [Group K] [MeasurableSpace K] [MeasurableMul₂ K]
    [MeasurableInv K] [MeasurableSpace Q] {q : K → Q} {s : Q → K} {T : K → Q ≃ᵐ Q}
    (hs : Measurable s) (hD : MeasurableSet (range s)) (hqs : Function.RightInverse s q)
    (hT : ∀ k k', T k' (q k) = q (k * k')) (π : Measure Q) [IsProbabilityMeasure π]
    (hπ : ∀ k, MeasurePreserving (T k) π π) (Λ : Subgroup K) [Countable Λ]
    (hq : ∀ k k', q k = q k' ↔ ∃ γ ∈ Λ, γ * k = k')
    (μ : Measure K) [SigmaFinite μ] [μ.IsMulRightInvariant] :
    μ.restrict (range s) = μ (range s) • π.map s ∧ μ (range s) ≠ ∞ ∧
      (μ ≠ 0 → μ (range s) ≠ 0) := by
  have hk : ∀ γ ∈ Λ, ∀ x, γ * s x ∈ range s → γ = 1 := by
    rintro γ hγ x ⟨x', hx'⟩
    have h1 := (hq (s x) (s x')).mpr ⟨γ, hγ, hx'.symm⟩
    rw [hqs, hqs] at h1
    subst h1
    exact mul_right_cancel (hx'.symm.trans (one_mul _).symm)
  let N : Measure K := Measure.sum fun γ : Λ => (π.map s).map fun k => (γ : K) * k
  have hNa (γ : Λ) {S : Set K} (hS : MeasurableSet S) :
      ((π.map s).map fun k => (γ : K) * k) S = π {x | (γ : K) * s x ∈ S} := by
    rw [Measure.map_apply (measurable_const_mul _) hS,
      Measure.map_apply hs (measurable_const_mul _ hS)]
    rfl
  have hNl {f : K → ℝ≥0∞} (hf : Measurable f) :
      ∫⁻ k, f k ∂N = ∫⁻ x, ∑' γ : Λ, f (γ * s x) ∂π := by
    rw [lintegral_sum_measure,
      lintegral_tsum (f := fun (γ : Λ) x => f (γ * s x))
        fun γ => (hf.comp (hs.const_mul (γ : K))).aemeasurable]
    refine tsum_congr fun γ => ?_
    have h1 : Measurable fun k => f (γ * k) := hf.comp (measurable_const_mul _)
    rw [lintegral_map hf (measurable_const_mul _), lintegral_map h1 hs]
  have hP (f : K → ℝ≥0∞) (k : K) :
      ∑' γ : Λ, f (γ * s (q k)) = ∑' γ : Λ, f (γ * k) := by
    obtain ⟨δ, hδ, he⟩ := (hq k (s (q k))).mp (hqs (q k)).symm
    rw [← (Equiv.mulRight (⟨δ, hδ⟩ : Λ)).tsum_eq fun γ : Λ => f (γ * k)]
    refine tsum_congr fun γ => ?_
    simp [← he, mul_assoc]
  haveI : N.IsMulRightInvariant := by
    refine ⟨fun k => Measure.ext_of_lintegral _ fun f hf => ?_⟩
    have hF : Measurable fun x => ∑' γ : Λ, f (γ * s x) :=
      Measurable.ennreal_tsum fun γ => hf.comp (hs.const_mul _)
    have hf' : Measurable fun a => f (a * k) := hf.comp (measurable_mul_const k)
    rw [lintegral_map hf (measurable_mul_const k), hNl hf', hNl hf,
      ← (hπ k).lintegral_comp hF]
    refine lintegral_congr fun x => ?_
    have h1 : T k x = q (s x * k) := by rw [← hT, hqs]
    rw [h1, hP]
    simp only [mul_assoc]
  have hNr : N.restrict (range s) = π.map s := by
    ext S hS
    rw [Measure.restrict_apply hS, Measure.sum_apply _ (hS.inter hD), tsum_eq_single (1 : Λ),
      hNa _ (hS.inter hD), Measure.map_apply hs hS]
    · congr 1
      ext x
      simp
    · intro γ hγ
      rw [hNa _ (hS.inter hD)]
      refine measure_mono_null (t := ∅) (fun x hx => ?_) measure_empty
      exact hγ (Subtype.ext (hk γ γ.property x hx.2))
  have hN1 : N (range s) = 1 := by
    have h1 := congrArg (fun m : Measure K => m (range s)) hNr
    simp only [Measure.restrict_apply_self, Measure.map_apply hs hD, preimage_range] at h1
    rw [h1, measure_univ]
  haveI : SigmaFinite N := by
    let S : Λ → Set K := fun γ => {k | (γ : K)⁻¹ * k ∈ range s}
    refine Measure.sigmaFinite_of_countable (S := range S) (countable_range S) ?_ ?_
    · rintro _ ⟨γ, rfl⟩
      have hSm : MeasurableSet (S γ) := measurable_const_mul _ hD
      rw [Measure.sum_apply _ hSm, tsum_eq_single γ, hNa _ hSm]
      · exact measure_lt_top _ _
      · intro δ hδ
        rw [hNa _ hSm]
        refine measure_mono_null (t := ∅) (fun x hx => ?_) measure_empty
        have h1 : (γ : K)⁻¹ * δ * s x ∈ range s := by
          rw [mul_assoc]; exact hx
        have h2 := hk _ (Λ.mul_mem (Λ.inv_mem γ.property) δ.property) x h1
        exact hδ (Subtype.ext (inv_mul_eq_one.mp h2).symm)
    · refine eq_univ_of_forall fun k => ?_
      obtain ⟨δ, hδ, he⟩ := (hq k (s (q k))).mp (hqs (q k)).symm
      exact ⟨S ⟨δ⁻¹, Λ.inv_mem hδ⟩, ⟨_, rfl⟩, q k, by simp [he]⟩
  have hu := hom_rhd_right_unique μ N (S := range s) (by rw [hN1]; exact one_ne_zero)
    (by rw [hN1]; exact ENNReal.one_ne_top)
  rw [hN1, div_one] at hu
  refine ⟨?_, fun h => ?_, fun h h1 => h (by rw [hu, h1, zero_smul])⟩
  · conv_lhs => rw [hu, Measure.restrict_smul, hNr]
  · have h2 (n : ℕ) : N (spanningSets μ n) = 0 := by
      refine by_contra fun h3 => ?_
      have h5 : μ (spanningSets μ n) = μ (range s) * N (spanningSets μ n) :=
        congrArg (fun m : Measure K => m (spanningSets μ n)) hu
      rw [h, ENNReal.top_mul h3] at h5
      exact (measure_spanningSets_lt_top μ n).ne h5
    have h3 : N univ = 0 := by
      rw [← iUnion_spanningSets μ]; exact measure_iUnion_null h2
    have h4 := measure_mono_null (subset_univ (range s)) h3
    rw [hN1] at h4
    exact one_ne_zero h4

/-- **Exactly one τ.** If the identity (13.5) on a set of positive measure holds with the mass T and
with the mass T', for the same coordinates and the same exponent, then T = T'. So τ⁻¹ or τ² in place
of τ is possible only for τ = 1. -/
theorem hom_rhd_mass_unique {G : Type*} [MeasurableSpace G] {dg : Measure G} [SigmaFinite dg]
    {S : Set G} (hS : dg S ≠ 0) {m : Measure G} {b : G → ℝ} {T T' : ℝ}
    (h : dg.restrict S =
      (ENNReal.ofReal T • m).withDensity fun g => ENNReal.ofReal (Real.exp (b g)))
    (h' : dg.restrict S =
      (ENNReal.ofReal T' • m).withDensity fun g => ENNReal.ofReal (Real.exp (b g))) : T = T' := by
  rw [withDensity_smul_measure] at h h'
  obtain ⟨A, h1, h2⟩ := hom_rhd_finite_set (dg.restrict S) (Measure.restrict_eq_zero.not.mpr hS)
  have h3 := congrArg (fun m : Measure G => m A) h
  have h4 := congrArg (fun m : Measure G => m A) h'
  simp only [Measure.smul_apply, smul_eq_mul] at h3 h4
  have h5 : m.withDensity (fun g => ENNReal.ofReal (Real.exp (b g))) A ≠ 0 :=
    fun h6 => h1 (by rw [h3, h6, mul_zero])
  have h6 : ENNReal.ofReal T ≠ 0 := fun h7 => h1 (by rw [h3, h7, zero_mul])
  have h7 : m.withDensity (fun g => ENNReal.ofReal (Real.exp (b g))) A ≠ ∞ :=
    fun h8 => h2 (by rw [h3, h8, ENNReal.mul_top h6])
  have h8 := (ENNReal.mul_left_inj h5 h7).mp (h3.symm.trans h4)
  have h9 : 0 < T := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h6)
  have h10 : 0 < T' := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr (h8 ▸ h6))
  exact (ENNReal.ofReal_eq_ofReal_iff h9.le h10.le).mp h8

end Measures

/-! ### The group and the stabilizer -/

section Group

variable {G H Y Z : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H] [MeasurableSpace Y]
    [AddCommGroup Z] [MeasurableSpace Z]

omit [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H] [MeasurableSpace Z] in
/-- Dividing by the section at the logarithm lands in the kernel. -/
theorem hom_rhd_kernel_mem (L : H →* Multiplicative Z) {d : Z → H}
    (hLd : ∀ a, L (d a) = Multiplicative.ofAdd a) (h : H) : h * (d (L h).toAdd)⁻¹ ∈ L.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, hLd, ofAdd_toAdd, mul_inv_cancel]

/-- The coordinates h = k d(a) on the stabilizer, with a the logarithm of h and k in its kernel. -/
def homRhdKernel (L : H →* Multiplicative Z) (hL : Measurable fun h => (L h).toAdd) {d : Z → H}
    (hd : Measurable d) (hLd : ∀ a, L (d a) = Multiplicative.ofAdd a) : Z × L.ker ≃ᵐ H where
  toFun x := x.2.val * d x.1
  invFun h := ((L h).toAdd, ⟨h * (d (L h).toAdd)⁻¹, hom_rhd_kernel_mem L hLd h⟩)
  left_inv := by
    rintro ⟨a, k, hk⟩
    have h1 : (L (k * d a)).toAdd = a := by
      rw [map_mul, MonoidHom.mem_ker.mp hk, one_mul, hLd, toAdd_ofAdd]
    refine Prod.ext h1 (Subtype.ext ?_)
    change k * d a * (d (L (k * d a)).toAdd)⁻¹ = k
    rw [h1, mul_inv_cancel_right]
  right_inv h := inv_mul_cancel_right _ _
  measurable_toFun := (measurable_subtype_coe.comp measurable_snd).mul (hd.comp measurable_fst)
  measurable_invFun := hL.prodMk ((measurable_id.mul (hd.comp hL).inv).subtype_mk)

/-- The measure d_r h of (13.5): the image of da × μ under (a, k) ↦ k d(a). -/
noncomputable def homRhdStab (L : H →* Multiplicative Z) (da : Measure Z) (μ : Measure L.ker)
    (d : Z → H) : Measure H := (da.prod μ).map fun x => x.2.val * d x.1

/-- Step 4 of Proposition 13.1. In the order k d(a) the product measure is right invariant on the
stabilizer. Nothing is assumed on the modular character. -/
theorem hom_rhd_stabilizer_right [MeasurableAdd Z] (L : H →* Multiplicative Z)
    (hL : Measurable fun h => (L h).toAdd) {d : Z → H} (hd : Measurable d)
    (hLd : ∀ a, L (d a) = Multiplicative.ofAdd a) (da : Measure Z) [SFinite da]
    [da.IsAddRightInvariant] (μ : Measure L.ker) [SFinite μ] [μ.IsMulRightInvariant] :
    (homRhdStab L da μ d).IsMulRightInvariant := by
  refine ⟨fun h => ?_⟩
  have hc (a : Z) : d a * h * (d (a + (L h).toAdd))⁻¹ ∈ L.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hLd, hLd, ofAdd_add, ofAdd_toAdd,
      mul_inv_cancel]
  have hcm : Measurable fun a => d a * h * (d (a + (L h).toAdd))⁻¹ :=
    (hd.mul_const h).mul (hd.comp (measurable_add_const _)).inv
  have hm : Measurable fun x : Z × L.ker => x.2.val * d x.1 := (homRhdKernel L hL hd hLd).measurable
  have hS : MeasurePreserving (fun x : Z × L.ker => (x.1 + (L h).toAdd,
      x.2 * (⟨d x.1 * h * (d (x.1 + (L h).toAdd))⁻¹, hc x.1⟩ : L.ker)))
      (da.prod μ) (da.prod μ) := by
    refine (measurePreserving_add_right da (L h).toAdd).skew_product
      (g := fun a k => k * (⟨d a * h * (d (a + (L h).toAdd))⁻¹, hc a⟩ : L.ker)) ?_
      (Eventually.of_forall fun a => map_mul_right_eq_self μ _)
    exact ((measurable_subtype_coe.comp measurable_snd).mul (hcm.comp measurable_fst)).subtype_mk
  unfold homRhdStab
  rw [Measure.map_map (measurable_mul_const h) hm]
  conv_rhs => rw [← hS.map_eq, Measure.map_map hm hS.measurable]
  congr 1
  funext x
  simp only [Function.comp_apply, Subgroup.coe_mul, mul_assoc, inv_mul_cancel, mul_one]

variable (ι : H →* G) {act : G → Y} {σ : Y → G}

/-- The coordinates g = h σ(y) on the group. The fibers of the orbit map are the cosets H g of
the stabilizer, and the stabilizer is measurably embedded, as a closed subgroup is. -/
noncomputable def homRhdOrbit (hι : MeasurableEmbedding ι) (hact : Measurable act)
    (hσ : Measurable σ) (hy : ∀ y, act (σ y) = y)
    (hf : ∀ g g', act g' = act g ↔ ∃ k, ι k * g = g') : Y × H ≃ᵐ G :=
  have hc (g : G) : ∃ k, ι k * σ (act g) = g := (hf _ g).mp (hy (act g)).symm
  have h1 (y : Y) (h : H) : act (ι h * σ y) = y := ((hf (σ y) _).mpr ⟨h, rfl⟩).trans (hy y)
  { toFun := fun p => ι p.2 * σ p.1
    invFun := fun g => (act g, (hc g).choose)
    left_inv := by
      rintro ⟨y, h⟩
      refine Prod.ext (h1 y h) (hι.injective ?_)
      have h2 := (hc (ι h * σ y)).choose_spec
      have h3 : σ (act (ι h * σ y)) = σ y := by rw [h1]
      exact mul_right_cancel (h2.trans (by rw [h3]))
    right_inv := fun g => (hc g).choose_spec
    measurable_toFun := (hι.measurable.comp measurable_snd).mul (hσ.comp measurable_fst)
    measurable_invFun := by
      refine hact.prodMk (hι.measurable_comp_iff.mp ?_)
      have h2 : (ι ∘ fun g => (hc g).choose) = fun g => g * (σ (act g))⁻¹ :=
        funext fun g => eq_mul_inv_of_mul_eq (hc g).choose_spec
      rw [h2]
      exact measurable_id.mul (hσ.comp hact).inv }

/-- The right side of (13.5), exp(c(g)) dν(y) d_r h in the coordinates g = h σ(y). -/
noncomputable def homRhdMeasure (σ : Y → G) (L : H →* Multiplicative Z) (d : Z → H) (ν : Measure Y)
    (da : Measure Z) (μ : Measure L.ker) (c : G → ℝ) : Measure G :=
  ((ν.prod (homRhdStab L da μ d)).map fun p => ι p.2 * σ p.1).withDensity
    fun g => ENNReal.ofReal (Real.exp (c g))

omit [MeasurableInv G] [MeasurableMul₂ H] [MeasurableInv H] in
/-- Integration against the right side of (13.5), first over the stabilizer and then over the
orbit. -/
theorem hom_rhd_measure_lintegral (hι : Measurable ι) (hσ : Measurable σ)
    {L : H →* Multiplicative Z} {d : Z → H} {c : G → ℝ} (hc : Measurable c) (ν : Measure Y)
    [SFinite ν] (da : Measure Z) [SFinite da] (μ : Measure L.ker) [SFinite μ] {f : G → ℝ≥0∞}
    (hf : Measurable f) :
    (Measurable fun y => ∫⁻ h, ENNReal.ofReal (Real.exp (c (ι h * σ y))) * f (ι h * σ y)
      ∂homRhdStab L da μ d) ∧
    ∫⁻ g, f g ∂homRhdMeasure ι σ L d ν da μ c =
      ∫⁻ y, ∫⁻ h, ENNReal.ofReal (Real.exp (c (ι h * σ y))) * f (ι h * σ y)
        ∂homRhdStab L da μ d ∂ν := by
  have hE : Measurable fun p : Y × H => ι p.2 * σ p.1 :=
    (hι.comp measurable_snd).mul (hσ.comp measurable_fst)
  have hρ : Measurable fun g => ENNReal.ofReal (Real.exp (c g)) := hc.exp.ennreal_ofReal
  have hF : Measurable fun p : Y × H =>
      ENNReal.ofReal (Real.exp (c (ι p.2 * σ p.1))) * f (ι p.2 * σ p.1) := (hρ.mul hf).comp hE
  have hP : Measurable ((fun g => ENNReal.ofReal (Real.exp (c g))) * f) := hρ.mul hf
  haveI : SFinite (homRhdStab L da μ d) := by unfold homRhdStab; infer_instance
  refine ⟨hF.lintegral_prod_right', ?_⟩
  rw [homRhdMeasure, lintegral_withDensity_eq_lintegral_mul _ hρ hf, lintegral_map hP hE]
  exact lintegral_prod _ hF.aemeasurable

omit [MeasurableInv H] in
/-- The right side of (13.5) is invariant under right translation by the whole group. Right
translation by x moves the orbit, where the metric measure changes by exp(c(g) − c(g x⁻¹)), and
multiplies h on the right, where d_r h does not change. -/
theorem hom_rhd_right_invariant (hι : MeasurableEmbedding ι) (hact : Measurable act)
    (hσ : Measurable σ) (hy : ∀ y, act (σ y) = y)
    (hf : ∀ g g', act g' = act g ↔ ∃ k, ι k * g = g') {c : G → ℝ} (hc : Measurable c)
    (hcι : ∀ k g g', c (ι k * g) - c g = c (ι k * g') - c g') (ν : Measure Y) [SFinite ν]
    (hν : ∀ x, ν.map (fun y => act (σ y * x)) =
      ν.withDensity fun y => ENNReal.ofReal (Real.exp (c (σ y) - c (σ y * x⁻¹))))
    (θ : Measure H) [SFinite θ] [θ.IsMulRightInvariant] :
    (((ν.prod θ).map fun p => ι p.2 * σ p.1).withDensity
      fun g => ENNReal.ofReal (Real.exp (c g))).IsMulRightInvariant := by
  refine ⟨fun x => ?_⟩
  let E := homRhdOrbit ι hι hact hσ hy hf
  have hE (p : Y × H) : E p = ι p.2 * σ p.1 := rfl
  have hE' : (fun p : Y × H => ι p.2 * σ p.1) = E := rfl
  let j : Y → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (c (σ y) - c (σ y * x⁻¹)))
  have hj : Measurable j :=
    ((hc.comp hσ).sub (hc.comp (hσ.mul_const _))).exp.ennreal_ofReal
  let J : G → ℝ≥0∞ := fun g => ENNReal.ofReal (Real.exp (c g - c (g * x⁻¹)))
  have hJ : Measurable J := (hc.sub (hc.comp (measurable_mul_const _))).exp.ennreal_ofReal
  let ρ : G → ℝ≥0∞ := fun g => ENNReal.ofReal (Real.exp (c (g * x⁻¹)))
  have hρ : Measurable ρ := (hc.comp (measurable_mul_const _)).exp.ennreal_ofReal
  have hβ : Measurable fun y => (E.symm (σ y * x)).2 :=
    measurable_snd.comp (E.symm.measurable.comp (hσ.mul_const x))
  have hS : MeasurePreserving (fun p : Y × H => (act (σ p.1 * x), p.2 * (E.symm (σ p.1 * x)).2))
      (ν.prod θ) ((ν.withDensity j).prod θ) :=
    MeasurePreserving.skew_product (f := fun y => act (σ y * x))
      (g := fun y h => h * (E.symm (σ y * x)).2) ⟨hact.comp (hσ.mul_const x), hν x⟩
      (measurable_snd.mul (hβ.comp measurable_fst))
      (Eventually.of_forall fun y => map_mul_right_eq_self θ _)
  have hJE (p : Y × H) : j p.1 = J (E p) := by
    have h1 := hcι p.2 (σ p.1) (σ p.1 * x⁻¹)
    simp only [j, J, hE, mul_assoc]
    congr 2
    linarith
  have h1 : ((ν.prod θ).map E).map (fun g => g * x) = ((ν.prod θ).map E).withDensity J := by
    have h2 : (fun g => g * x) ∘ E = E ∘ fun p : Y × H =>
        (act (σ p.1 * x), p.2 * (E.symm (σ p.1 * x)).2) := by
      funext p
      have h3 : ι (E.symm (σ p.1 * x)).2 * σ (act (σ p.1 * x)) = σ p.1 * x :=
        E.apply_symm_apply (σ p.1 * x)
      simp only [Function.comp_apply, hE, map_mul, mul_assoc, h3]
    rw [Measure.map_map (measurable_mul_const x) E.measurable, h2,
      ← Measure.map_map E.measurable hS.measurable, hS.map_eq, prod_withDensity_left hj]
    simp only [hJE]
    exact hom_rhd_map_density _ E.measurable hJ
  have h2 : (fun g => ENNReal.ofReal (Real.exp (c g))) = fun g => ρ (g * x) := by
    funext g
    simp [ρ]
  rw [hE', h2, hom_rhd_map_density _ (measurable_mul_const x) hρ, h1, ← withDensity_mul _ hJ hρ]
  congr 1
  funext g
  simp only [Pi.mul_apply, J, ρ, mul_inv_cancel_right]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sub_add_cancel]

/-- The transformation law of the metric measure on the orbit, with exponent c. Right translation by
x on the group induces a map t of the orbit, and the image of ν under t has the density
exp(c(g) − c(g x⁻¹)) with respect to ν, a function of the point of g. The statement does not mention
the stabilizer, its Haar measure, a section or the measure on the group. It does imply a constraint
on the stabilizer: c(h g) − c(g) does not depend on g (`hom_rhd_metric_shift`). -/
def HomRhdMetric (act : G → Y) (c : G → ℝ) (ν : Measure Y) : Prop :=
  ∀ x, ∃ (t : Y → Y) (j : Y → ℝ), Measurable t ∧ Measurable j ∧ (∀ g, act (g * x) = t (act g)) ∧
    (∀ g, j (act g) = c g - c (g * x⁻¹)) ∧ (ν.restrict (range act)).map t =
      (ν.restrict (range act)).withDensity fun y => ENNReal.ofReal (Real.exp (j y))

/-- The two measures agree on one set of finite positive measure. -/
def HomRhdNormalized (dg m : Measure G) : Prop := ∃ S, dg S = m S ∧ m S ≠ 0 ∧ m S ≠ ∞

omit [MeasurableInv G] in
/-- The law of the metric measure on the orbit as a space of its own, in terms of a section. -/
theorem hom_rhd_metric_range {act : G → Y} (hact : Measurable act) (hr : MeasurableSet (range act))
    {c : G → ℝ} {ν : Measure Y} (hν : HomRhdMetric act c ν) {σ : range act → G}
    (hσ : Measurable σ) (hy : ∀ y, act (σ y) = y) (x : G) :
    (ν.comap ((↑) : range act → Y)).map
        (fun y => (⟨act (σ y * x), σ y * x, rfl⟩ : range act)) =
      (ν.comap ((↑) : range act → Y)).withDensity
        fun y => ENNReal.ofReal (Real.exp (c (σ y) - c (σ y * x⁻¹))) := by
  obtain ⟨t, j, ht, hj, hat, hjc, h⟩ := hν x
  have e := MeasurableEmbedding.subtype_coe hr
  have hm : Measurable fun y => (⟨act (σ y * x), σ y * x, rfl⟩ : range act) :=
    (hact.comp (hσ.mul_const x)).subtype_mk
  have h1 : ((↑) : range act → Y) ∘ (fun y => (⟨act (σ y * x), σ y * x, rfl⟩ : range act)) =
      t ∘ (↑) := by
    funext y
    exact (hat (σ y)).trans (congrArg t (hy y))
  have h2 (y : range act) : c (σ y) - c (σ y * x⁻¹) = j y := by rw [← hjc, hy]
  simp only [h2]
  rw [← e.comap_map (Measure.map _ _), Measure.map_map measurable_subtype_coe hm, h1,
    ← Measure.map_map ht measurable_subtype_coe, map_comap_subtype_coe hr, h,
    ← map_comap_subtype_coe hr, ← hom_rhd_map_density _ measurable_subtype_coe
      (ρ := fun y => ENNReal.ofReal (Real.exp (j y))) hj.exp.ennreal_ofReal, e.comap_map]

section Coordinates

variable {L : H →* Multiplicative Z} {d : Z → H} (hι : MeasurableEmbedding ι)
    (hact : Measurable act) (hσ : Measurable σ) (hy : ∀ y, act (σ y) = y)
    (hf : ∀ g g', act g' = act g ↔ ∃ k, ι k * g = g') (hL : Measurable fun h => (L h).toAdd)
    (hd : Measurable d) (hLd : ∀ a, L (d a) = Multiplicative.ofAdd a)

/-- The coordinates g = k d(a) σ(y) on the group. -/
noncomputable def homRhdCoord : Y × (Z × L.ker) ≃ᵐ G :=
  ((MeasurableEquiv.refl Y).prodCongr (homRhdKernel L hL hd hLd)).trans
    (homRhdOrbit ι hι hact hσ hy hf)

/-- The coordinate map. -/
theorem hom_rhd_coord_apply (p : Y × (Z × L.ker)) :
    homRhdCoord ι hι hact hσ hy hf hL hd hLd p = ι p.2.2 * (ι (d p.2.1) * σ p.1) := by
  change ι (p.2.2.val * d p.2.1) * σ p.1 = _
  rw [map_mul, mul_assoc]

variable {c : G → ℝ} (hc : Measurable c) (ν : Measure Y) [SigmaFinite ν] (da : Measure Z)
    [SigmaFinite da] (μ : Measure L.ker) [SigmaFinite μ]

include hι hact hσ hy hf hL hd hLd in
/-- The product measure in the three coordinates. -/
theorem hom_rhd_coord_map : (ν.prod (homRhdStab L da μ d)).map (fun p => ι p.2 * σ p.1) =
    (ν.prod (da.prod μ)).map (homRhdCoord ι hι hact hσ hy hf hL hd hLd) := by
  have h1 := Measure.map_prod_map ν (da.prod μ) measurable_id (homRhdKernel L hL hd hLd).measurable
  have h2 : Measurable fun p : Y × H => ι p.2 * σ p.1 :=
    (homRhdOrbit ι hι hact hσ hy hf).measurable
  rw [Measure.map_id] at h1
  change (ν.prod ((da.prod μ).map (homRhdKernel L hL hd hLd))).map _ = _
  rw [h1, Measure.map_map h2
    (measurable_id.prodMap (homRhdKernel L hL hd hLd).measurable)]
  rfl

include hι hact hσ hy hf hL hd hLd in
/-- The right side of (13.5) is σ-finite. -/
theorem hom_rhd_measure_sigma : SigmaFinite (homRhdMeasure ι σ L d ν da μ c) := by
  unfold homRhdMeasure
  rw [hom_rhd_coord_map ι hι hact hσ hy hf hL hd hLd]
  haveI := (homRhdCoord ι hι hact hσ hy hf hL hd hLd).sigmaFinite_map (μ := ν.prod (da.prod μ))
  exact SigmaFinite.withDensity_ofReal _

section Density

variable [MeasurableAdd Z] [da.IsAddRightInvariant] [μ.IsMulRightInvariant]
    (hcι : ∀ k g g', c (ι k * g) - c g = c (ι k * g') - c g')
    (hν : ∀ x, ν.map (fun y => act (σ y * x)) =
      ν.withDensity fun y => ENNReal.ofReal (Real.exp (c (σ y) - c (σ y * x⁻¹))))
    (dg : Measure G) [SigmaFinite dg] [dg.IsMulRightInvariant]

include hι hact hσ hy hf hL hd hLd hc hcι hν in
/-- **Equation (13.5)**, dg = exp(c(g)) dν(y) d_r h, from right invariance, the law of the metric
measure and the value on one set. -/
theorem hom_rhd_density (hn : HomRhdNormalized dg (homRhdMeasure ι σ L d ν da μ c)) :
    dg = homRhdMeasure ι σ L d ν da μ c := by
  obtain ⟨S, h1, h2, h3⟩ := hn
  haveI := hom_rhd_measure_sigma ι hι hact hσ hy hf hL hd hLd (c := c) ν da μ
  haveI := hom_rhd_stabilizer_right L hL hd hLd da μ
  haveI : SFinite (homRhdStab L da μ d) := by unfold homRhdStab; infer_instance
  haveI : (homRhdMeasure ι σ L d ν da μ c).IsMulRightInvariant :=
    hom_rhd_right_invariant ι hι hact hσ hy hf hc hcι ν hν _
  have h4 := hom_rhd_right_unique dg (homRhdMeasure ι σ L d ν da μ c) h2 h3
  rwa [h1, ENNReal.div_self h2 h3, one_smul] at h4

include hι hact hσ hy hf hL hd hLd hc hcι hν in
/-- Without the value on a set, (13.5) holds up to one constant. So for given da and μ exactly one
multiple of ν satisfies it. -/
theorem hom_rhd_constant (h0 : dg ≠ 0) (h1 : homRhdMeasure ι σ L d ν da μ c ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ dg = C • homRhdMeasure ι σ L d ν da μ c := by
  haveI := hom_rhd_measure_sigma ι hι hact hσ hy hf hL hd hLd (c := c) ν da μ
  haveI := hom_rhd_stabilizer_right L hL hd hLd da μ
  haveI : SFinite (homRhdStab L da μ d) := by unfold homRhdStab; infer_instance
  haveI : (homRhdMeasure ι σ L d ν da μ c).IsMulRightInvariant :=
    hom_rhd_right_invariant ι hι hact hσ hy hf hc hcι ν hν _
  obtain ⟨S, h2, h3⟩ := hom_rhd_finite_set (dg + homRhdMeasure ι σ L d ν da μ c)
    fun h => h0 (le_antisymm (h ▸ Measure.le_add_right le_rfl) (Measure.zero_le _))
  rw [Measure.add_apply] at h2 h3
  obtain ⟨h3, h4⟩ := ENNReal.add_ne_top.mp h3
  have h5 : homRhdMeasure ι σ L d ν da μ c S ≠ 0 := by
    intro h6
    rw [h6, add_zero] at h2
    have h7 := hom_rhd_right_unique (homRhdMeasure ι σ L d ν da μ c) dg h2 h3
    rw [h6, ENNReal.zero_div, zero_smul] at h7
    exact h1 h7
  have h6 := hom_rhd_right_unique dg (homRhdMeasure ι σ L d ν da μ c) h5 h4
  refine ⟨_, fun h7 => h0 ?_, (ENNReal.div_lt_top h3 h5).ne, h6⟩
  rw [h6, h7, zero_smul]

end Density

/-- The set of all h̄ d(ℓ) σ(y), with h̄ in the set of representatives of the kernel quotient. -/
def homRhdDomain {Q : Type*} (σ : Y → G) (d : Z → H) (s : Q → L.ker) : Set G :=
  range fun w : (Y × Z) × Q => ι (s w.2) * (ι (d w.1.2) * σ w.1.1)

variable {Q : Type*} [MeasurableSpace Q] {s : Q → L.ker}

omit [MeasurableSpace Q] in
include hι hact hσ hy hf hL hd hLd in
/-- The domain in the three coordinates. -/
theorem hom_rhd_domain_preimage : homRhdCoord ι hι hact hσ hy hf hL hd hLd ⁻¹'
    homRhdDomain ι σ d s = univ ×ˢ (univ ×ˢ range s) := by
  ext ⟨y, a, k⟩
  have h1 := hom_rhd_coord_apply ι hι hact hσ hy hf hL hd hLd
  constructor
  · rintro ⟨⟨⟨y', a'⟩, x⟩, hw⟩
    have h2 := (homRhdCoord ι hι hact hσ hy hf hL hd hLd).injective
      ((h1 (y', a', s x)).trans hw)
    exact ⟨trivial, trivial, x, congrArg (fun p => p.2.2) h2⟩
  · rintro ⟨-, -, x, hx⟩
    have hx' : s x = k := hx
    refine ⟨((y, a), x), ?_⟩
    rw [h1]
    simp only [hx']

omit [MeasurableSpace Q] in
include hι hact hσ hy hf hL hd hLd in
/-- The domain is measurable if the set of representatives is. -/
theorem hom_rhd_domain_measurable (hD : MeasurableSet (range s)) :
    MeasurableSet (homRhdDomain ι σ d s) := by
  rw [← (homRhdCoord ι hι hact hσ hy hf hL hd hLd).measurableSet_preimage,
    hom_rhd_domain_preimage]
  exact MeasurableSet.univ.prod (MeasurableSet.univ.prod hD)

omit [MeasurableSpace Q] in
include hι hact hσ hy hf hL hd hLd in
/-- The domain is a fundamental domain for left translation by the rational stabilizer. -/
theorem hom_rhd_domain (hD : MeasurableSet (range s)) {q : L.ker → Q}
    (hqs : Function.RightInverse s q) {Γz : Subgroup G} (hΓ : Γz ≤ L.ker.map ι)
    (hq : ∀ k k', q k = q k' ↔ ∃ γ ∈ Γz, γ * ι k = ι k') (dg : Measure G) :
    IsFundamentalDomain Γz (homRhdDomain ι σ d s) dg := by
  have h1 := hom_rhd_coord_apply ι hι hact hσ hy hf hL hd hLd
  have h2 := hom_rhd_domain_preimage ι hι hact hσ hy hf hL hd hLd (s := s)
  refine IsFundamentalDomain.mk'
    (hom_rhd_domain_measurable ι hι hact hσ hy hf hL hd hLd hD).nullMeasurableSet fun g => ?_
  obtain ⟨⟨y, a, k⟩, rfl⟩ := (homRhdCoord ι hι hact hσ hy hf hL hd hLd).surjective g
  obtain ⟨γ, hγ, he⟩ := (hq k (s (q k))).mp (hqs (q k)).symm
  refine ⟨⟨γ, hγ⟩, ⟨((y, a), q k), ?_⟩, ?_⟩
  · simp only [Subgroup.smul_def, smul_eq_mul, h1, ← he, mul_assoc]
  · rintro ⟨δ, hδ⟩ hg
    obtain ⟨k₀, hk₀, rfl⟩ := hΓ hδ
    have h3 : (y, a, (⟨k₀, hk₀⟩ : L.ker) * k) ∈ homRhdCoord ι hι hact hσ hy hf hL hd hLd ⁻¹'
        homRhdDomain ι σ d s := by
      have h4 : homRhdCoord ι hι hact hσ hy hf hL hd hLd (y, a, (⟨k₀, hk₀⟩ : L.ker) * k) =
          ι k₀ * homRhdCoord ι hι hact hσ hy hf hL hd hLd (y, a, k) := by
        simp only [h1, Subgroup.coe_mul, map_mul, mul_assoc]
      rw [mem_preimage, h4]
      exact hg
    rw [h2] at h3
    obtain ⟨-, -, x, hx⟩ := h3
    have h5 : ι k₀ * ι k = ι (s x) := by rw [hx, Subgroup.coe_mul, map_mul]
    have h6 := (hq k (s x)).mpr ⟨_, hδ, h5⟩
    rw [hqs] at h6
    rw [← h6, ← he] at h5
    exact Subtype.ext (mul_right_cancel h5)

include hι hact hσ hy hf hL hd hLd in
/-- The right side of (13.5) on the domain, in the coordinates of `HomUnfoldingData.haar`. The mass
comes out of the quotient measure once. -/
theorem hom_rhd_restrict (hs : Measurable s) (hD : MeasurableSet (range s)) (π : Measure Q)
    [SFinite π] (hμ : μ.restrict (range s) = μ (range s) • π.map s) :
    (homRhdMeasure ι σ L d ν da μ c).restrict (homRhdDomain ι σ d s) =
      (μ (range s) • ((ν.prod da).prod π).map
        fun w => ι (s w.2) * (ι (d w.1.2) * σ w.1.1)).withDensity
          fun g => ENNReal.ofReal (Real.exp (c g)) := by
  have hdom := hom_rhd_domain_measurable ι hι hact hσ hy hf hL hd hLd hD
  have h1 : MeasurePreserving (fun w : (Y × Z) × Q => (w.1.1, w.1.2, s w.2)) ((ν.prod da).prod π)
      (ν.prod (da.prod (π.map s))) :=
    (measurePreserving_prodAssoc ν da (π.map s)).comp
      ((MeasurePreserving.id (ν.prod da)).prod ⟨hs, rfl⟩)
  have h2 : (fun w : (Y × Z) × Q => ι (s w.2) * (ι (d w.1.2) * σ w.1.1)) =
      homRhdCoord ι hι hact hσ hy hf hL hd hLd ∘ fun w => (w.1.1, w.1.2, s w.2) :=
    funext fun w => (hom_rhd_coord_apply ι hι hact hσ hy hf hL hd hLd (w.1.1, w.1.2, s w.2)).symm
  unfold homRhdMeasure
  rw [restrict_withDensity hdom, hom_rhd_coord_map ι hι hact hσ hy hf hL hd hLd,
    Measure.restrict_map (MeasurableEquiv.measurable _) hdom, hom_rhd_domain_preimage,
    ← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_univ,
    hμ, hom_rhd_prod_smul, hom_rhd_prod_smul, Measure.map_smul, h2,
    ← Measure.map_map (MeasurableEquiv.measurable _) h1.measurable, h1.map_eq]

end Coordinates

end Group

/-! ### The data of §13 -/

section Data

variable {G O Y Z X : Type*} [Group G] [MeasurableSpace G] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [MeasurableSpace Y] [MeasurableSpace Z] {act : O → G → Y} {chr : O → G → Z} {p : G → X}
    {Hz Q : O → Type*} [∀ z, Group (Hz z)] [∀ z, MeasurableSpace (Hz z)]
    [∀ z, MeasurableSpace (Q z)]

/-- A subgroup of a measurable group is a measurable group: multiplication. -/
theorem hom_rhd_subgroup_mul {K : Type*} [Group K] [MeasurableSpace K] [MeasurableMul₂ K]
    (S : Subgroup K) : MeasurableMul₂ S :=
  ⟨((measurable_subtype_coe.comp measurable_fst).mul
    (measurable_subtype_coe.comp measurable_snd)).subtype_mk⟩

/-- A subgroup of a measurable group is a measurable group: inversion. -/
theorem hom_rhd_subgroup_inv {K : Type*} [Group K] [MeasurableSpace K] [MeasurableInv K]
    (S : Subgroup K) : MeasurableInv S :=
  ⟨(measurable_subtype_coe.inv).subtype_mk⟩

/-- The law of the metric measure implies that c(h g) − c(g) does not depend on g, for h in the
stabilizer: take x = g'⁻¹ g, and compare the density at g and at h g, which have the same point. -/
theorem hom_rhd_metric_shift {G H Y : Type*} [Group G] [Group H] [MeasurableSpace Y] {ι : H →* G}
    {act : G → Y} {c : G → ℝ} {ν : Measure Y}
    (hf : ∀ g g', act g' = act g ↔ ∃ k, ι k * g = g') (hν : HomRhdMetric act c ν) (k : H)
    (g g' : G) : c (ι k * g) - c g = c (ι k * g') - c g' := by
  obtain ⟨t, j, -, -, -, hj, -⟩ := hν (g'⁻¹ * g)
  have h1 := hj (ι k * g)
  have h2 := hj g
  rw [(hf g _).mpr ⟨k, rfl⟩, h2] at h1
  have e1 : g * (g'⁻¹ * g)⁻¹ = g' := by group
  have e2 : ι k * g * (g'⁻¹ * g)⁻¹ = ι k * g' := by group
  rw [e1, e2] at h1
  linarith

/-- Elementary data for each orbit, from which (13.5) is derived. The sections σ and d are as in
`HomUnfoldingData`, and μ z is a right Haar measure on the kernel of Log_z. The last two fields are
the only ones that concern the measures on G and on the orbit; `normalized` compares dg with the
right side of (13.5) on one set only. No field states a mass, a fundamental domain, or an identity
of measures on G. -/
structure HomRhdData (D : HomPeriodModel act chr p Hz Q) (dg : Measure G) (ν : Measure Y)
    (da : Measure Z) (c : O → G → ℝ) (Γz : O → Subgroup G) where
  σ : ∀ z, range (act z) → G
  d : ∀ z, Z → Hz z
  μ : ∀ z, Measure (D.L z).ker
  lift : ∀ z y, act z (σ z y) = y
  log : ∀ z a, D.L z (d z a) = Multiplicative.ofAdd a
  measurable_σ : ∀ z, Measurable (σ z)
  measurable_d : ∀ z, Measurable (d z)
  measurable_act : ∀ z, Measurable (act z)
  measurable_range : ∀ z, MeasurableSet (range (act z))
  measurable_L : ∀ z, Measurable fun h => (D.L z h).toAdd
  measurable_q : ∀ z, Measurable (D.q z)
  measurable_c : ∀ z, Measurable (c z)
  /-- The stabilizer is measurably embedded in G(𝔸). -/
  embedding : ∀ z, MeasurableEmbedding (D.ι z)
  sigmaFinite : ∀ z, SigmaFinite (μ z)
  right_invariant : ∀ z, (μ z).IsMulRightInvariant
  /-- The rational stabilizer lies in the kernel of Log_z, by the product formula. -/
  rational : ∀ z, Γz z ≤ (D.L z).ker.map (D.ι z)
  /-- Q z is the quotient of the kernel by left translation by the rational stabilizer. -/
  quotient : ∀ z k k', D.q z k = D.q z k' ↔ ∃ γ ∈ Γz z, γ * D.ι z k = D.ι z k'
  metric : ∀ z, HomRhdMetric (act z) (c z) ν
  normalized : ∀ z, HomRhdNormalized dg (homRhdMeasure (D.ι z) (σ z) (D.L z) (d z)
    (ν.comap ((↑) : range (act z) → Y)) da (μ z) (c z))

omit [MeasurableSpace Y] [MeasurableSpace Z] [∀ z, MeasurableSpace (Hz z)] in
/-- The exponent κ(λ_z(g)) of the manuscript changes by a character under the stabilizer, by the
shift (13.2) and since u depends on z·g only. So this exponent satisfies the constraint of
`hom_rhd_metric_shift`. The derivation of (13.5) does not use this theorem. -/
theorem hom_rhd_shift {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (D : HomPeriodModel act chr p Hz Q)
    (e : V ≃L[ℝ] W × Z) (κ : V →L[ℝ] ℝ) (u : Y → W) (z : O) (k : Hz z) (g g' : G) :
    κ (e.symm (u (act z (D.ι z k * g)), chr z (D.ι z k * g))) - κ (e.symm (u (act z g), chr z g)) =
      κ (e.symm (u (act z (D.ι z k * g')), chr z (D.ι z k * g'))) -
        κ (e.symm (u (act z g'), chr z g')) := by
  have h1 (g : G) : act z (D.ι z k * g) = act z g := (D.fiber z g _).mpr ⟨k, rfl⟩
  simp only [D.shift, h1, ← map_sub, Prod.mk_sub_mk, sub_self, sub_sub_cancel_left]

variable [MeasurableMul₂ G] [MeasurableInv G] [∀ z, MeasurableMul₂ (Hz z)]
    [∀ z, MeasurableInv (Hz z)] [∀ z, MeasurableSingletonClass (Hz z)] [BorelSpace Z]
    {D : HomPeriodModel act chr p Hz Q} {dg : Measure G} {ν : Measure Y} {da : Measure Z}
    {c : O → G → ℝ} {Γz : O → Subgroup G}

/-- The mass τ of an orbit: the right Haar measure of a set of representatives for the quotient of
the kernel by the rational stabilizer. It is τ(G_z) if μ is the Tamagawa measure on the kernel for
the same da. This is not proved here. -/
noncomputable def HomRhdData.mass (R : HomRhdData D dg ν da c Γz) (z : O) : ℝ :=
  (R.μ z (range (D.s z))).toReal

/-- The fundamental domain of an orbit. -/
def HomRhdData.domain (R : HomRhdData D dg ν da c Γz) (z : O) : Set G :=
  homRhdDomain (L := D.L z) (D.ι z) (R.σ z) (R.d z) (D.s z)

omit [NormedSpace ℝ Z] [BorelSpace Z] [MeasurableMul₂ G] [MeasurableInv G]
  [∀ z, MeasurableMul₂ (Hz z)] [∀ z, MeasurableInv (Hz z)]
  [∀ z, MeasurableSingletonClass (Hz z)] in
/-- The kernel measure is not zero, since the right side of (13.5) is positive on one set. -/
theorem hom_rhd_kernel_ne (R : HomRhdData D dg ν da c Γz) (z : O) : R.μ z ≠ 0 := by
  intro h
  obtain ⟨S, -, h1, -⟩ := R.normalized z
  apply h1
  rw [homRhdMeasure, homRhdStab, h]
  simp

omit [NormedSpace ℝ Z] in
/-- **The field `haar` of `HomUnfoldingData`**, derived, with the fundamental domain. The mass is
the right Haar measure of the representatives, and it is finite and positive. -/
theorem hom_rhd_haar [SigmaFinite ν] [SigmaFinite da] [da.IsAddRightInvariant] [SigmaFinite dg]
    [dg.IsMulRightInvariant] (R : HomRhdData D dg ν da c Γz) (z : O) [Countable (Γz z)] :
    IsFundamentalDomain (Γz z) (R.domain z) dg ∧
    R.μ z (range (D.s z)) = ENNReal.ofReal (R.mass z) ∧ dg.restrict (R.domain z) =
      (ENNReal.ofReal (R.mass z) • (((ν.comap ((↑) : range (act z) → Y)).prod da).prod (D.π z)).map
        fun w => D.ι z (D.s z w.2).val * (D.ι z (R.d z w.1.2) * R.σ z w.1.1)).withDensity
        (fun g => ENNReal.ofReal (Real.exp (c z g))) ∧ 0 < R.mass z := by
  haveI := hom_rhd_subgroup_mul (D.L z).ker
  haveI := hom_rhd_subgroup_inv (D.L z).ker
  haveI := R.sigmaFinite z
  haveI := R.right_invariant z
  haveI := D.probability z
  haveI := hom_comap_sigmaFinite (ν := ν) (R.measurable_range z)
  have hs : Measurable (D.s z) := by
    have h1 := (R.embedding z).measurable_comp_iff.mp (D.measurable_section z)
    exact h1.subtype_mk (h := fun x => (D.s z x).property)
  have hD : MeasurableSet (range (D.s z)) := by
    have h1 : range (D.s z) = {k | (D.s z (D.q z k)).val * (k.val)⁻¹ = 1} := by
      ext k
      simp only [mem_setOf_eq, mul_inv_eq_one]
      constructor
      · rintro ⟨x, rfl⟩
        rw [D.right_inverse z]
      · intro h
        exact ⟨_, Subtype.ext h⟩
    rw [h1]
    exact ((measurable_subtype_coe.comp (hs.comp (R.measurable_q z))).mul
      measurable_subtype_coe.inv) (measurableSet_singleton 1)
  let Λ : Subgroup (D.L z).ker := (Γz z).comap ((D.ι z).comp (D.L z).ker.subtype)
  haveI : Countable Λ := by
    refine Function.Injective.countable
      (f := fun γ : Λ => (⟨D.ι z γ.val.val, γ.property⟩ : Γz z)) fun γ γ' h => ?_
    exact Subtype.ext (Subtype.ext ((R.embedding z).injective (congrArg Subtype.val h)))
  have hq (k k' : (D.L z).ker) : D.q z k = D.q z k' ↔ ∃ γ ∈ Λ, γ * k = k' := by
    rw [R.quotient z]
    constructor
    · rintro ⟨γ, hγ, he⟩
      obtain ⟨k₀, hk₀, rfl⟩ := R.rational z hγ
      refine ⟨⟨k₀, hk₀⟩, hγ, Subtype.ext ((R.embedding z).injective ?_)⟩
      rw [Subgroup.coe_mul, map_mul]
      exact he
    · rintro ⟨γ, hγ, rfl⟩
      exact ⟨_, hγ, (map_mul (D.ι z) _ _).symm⟩
  obtain ⟨h1, h2, h0⟩ := hom_rhd_quotient_mass hs hD (D.right_inverse z) (D.translate z) (D.π z)
    (D.invariant z) Λ hq (R.μ z)
  have hact : Measurable fun g => (⟨act z g, g, rfl⟩ : range (act z)) :=
    (R.measurable_act z).subtype_mk
  have hf (g g' : G) : (⟨act z g', g', rfl⟩ : range (act z)) = ⟨act z g, g, rfl⟩ ↔
      ∃ k, D.ι z k * g = g' := Subtype.ext_iff.trans (D.fiber z g g')
  have hy (y : range (act z)) : (⟨act z (R.σ z y), R.σ z y, rfl⟩ : range (act z)) = y :=
    Subtype.ext (R.lift z y)
  have hm : R.μ z (range (D.s z)) = ENNReal.ofReal (R.mass z) := (ENNReal.ofReal_toReal h2).symm
  refine ⟨hom_rhd_domain (D.ι z) (R.embedding z) hact (R.measurable_σ z) hy hf (R.measurable_L z)
    (R.measurable_d z) (R.log z) hD (D.right_inverse z) (R.rational z) (R.quotient z) dg, hm, ?_,
    ENNReal.toReal_pos (h0 (hom_rhd_kernel_ne R z)) h2⟩
  have h3 := hom_rhd_density (D.ι z) (R.embedding z) hact (R.measurable_σ z) hy hf
    (R.measurable_L z) (R.measurable_d z) (R.log z) (R.measurable_c z)
    (ν.comap ((↑) : range (act z) → Y)) da (R.μ z)
    (hom_rhd_metric_shift (D.fiber z) (R.metric z))
    (hom_rhd_metric_range (R.measurable_act z) (R.measurable_range z) (R.metric z)
      (R.measurable_σ z) (R.lift z)) dg (R.normalized z)
  have h4 := hom_rhd_restrict (D.ι z) (R.embedding z) hact (R.measurable_σ z) hy hf
    (R.measurable_L z) (R.measurable_d z) (R.log z) (c := c z)
    (ν.comap ((↑) : range (act z) → Y)) da (R.μ z) hs hD (D.π z) h1
  rw [hm] at h4
  exact (congrArg (fun m : Measure G => m.restrict (R.domain z)) h3).trans h4

omit [NormedSpace ℝ Z] in
/-- The mass is positive, as `hom_unfold_orbit` requires. -/
theorem hom_rhd_mass_pos [SigmaFinite ν] [SigmaFinite da] [da.IsAddRightInvariant] [SigmaFinite dg]
    [dg.IsMulRightInvariant] (R : HomRhdData D dg ν da c Γz) (z : O) [Countable (Γz z)] :
    0 < R.mass z :=
  (hom_rhd_haar R z).2.2.2

/-- The data of §13 used for the smoothed unfolding, from the elementary data. -/
noncomputable def homRhdUnfolding [SigmaFinite ν] [SigmaFinite da] [da.IsAddRightInvariant]
    [SigmaFinite dg] [dg.IsMulRightInvariant] (R : HomRhdData D dg ν da c Γz)
    [∀ z, Countable (Γz z)] : HomUnfoldingData D dg ν da R.mass c Γz where
  σ := R.σ
  d := R.d
  dom := R.domain
  lift := R.lift
  log := R.log
  measurable_σ := R.measurable_σ
  measurable_d z := (R.embedding z).measurable.comp (R.measurable_d z)
  domain z := (hom_rhd_haar R z).1
  haar z := (hom_rhd_haar R z).2.2.1

end Data

/-! ### The instance: ℝ ⋉ ℝ² and its ax + b subgroup -/

section Example

/-- The group ℝ ⋉ ℝ², in which r acts on the plane by (y, b) ↦ (exp(−r) y, exp(r) b). -/
def HomRhdSol : Type := ℝ × ℝ × ℝ

/-- The element with coordinates y, r, b. -/
def homRhdPt (y r b : ℝ) : HomRhdSol := (y, r, b)

/-- The orbit coordinate y. -/
def homRhdY (g : HomRhdSol) : ℝ := Prod.fst (α := ℝ) (β := ℝ × ℝ) g

/-- The dilation coordinate r. -/
def homRhdR (g : HomRhdSol) : ℝ := (Prod.snd (α := ℝ) (β := ℝ × ℝ) g).1

/-- The coordinate b. -/
def homRhdB (g : HomRhdSol) : ℝ := (Prod.snd (α := ℝ) (β := ℝ × ℝ) g).2

noncomputable instance : Mul HomRhdSol :=
  ⟨fun g k => homRhdPt (Real.exp (-homRhdR k) * homRhdY g + homRhdY k) (homRhdR g + homRhdR k)
    (Real.exp (homRhdR k) * homRhdB g + homRhdB k)⟩

noncomputable instance : One HomRhdSol := ⟨homRhdPt 0 0 0⟩

noncomputable instance : Inv HomRhdSol :=
  ⟨fun g => homRhdPt (-(Real.exp (homRhdR g) * homRhdY g)) (-homRhdR g)
    (-(Real.exp (-homRhdR g) * homRhdB g))⟩

/-- The coordinates determine the element. -/
theorem hom_rhd_sol_ext {g k : HomRhdSol} (h1 : homRhdY g = homRhdY k)
    (h2 : homRhdR g = homRhdR k) (h3 : homRhdB g = homRhdB k) : g = k :=
  Prod.ext h1 (Prod.ext h2 h3)

/-- The orbit coordinate of the element with given coordinates. -/
@[simp]
theorem hom_rhd_y_pt (y r b : ℝ) : homRhdY (homRhdPt y r b) = y := rfl

/-- The dilation coordinate of the element with given coordinates. -/
@[simp]
theorem hom_rhd_r_pt (y r b : ℝ) : homRhdR (homRhdPt y r b) = r := rfl

/-- The kernel coordinate of the element with given coordinates. -/
@[simp]
theorem hom_rhd_b_pt (y r b : ℝ) : homRhdB (homRhdPt y r b) = b := rfl

/-- The orbit coordinate of a product. -/
@[simp]
theorem hom_rhd_y_mul (g k : HomRhdSol) :
    homRhdY (g * k) = Real.exp (-homRhdR k) * homRhdY g + homRhdY k := rfl

/-- The dilation coordinate of a product. -/
@[simp]
theorem hom_rhd_r_mul (g k : HomRhdSol) :
    homRhdR (g * k) = homRhdR g + homRhdR k := rfl

/-- The kernel coordinate of a product. -/
@[simp]
theorem hom_rhd_b_mul (g k : HomRhdSol) :
    homRhdB (g * k) = Real.exp (homRhdR k) * homRhdB g + homRhdB k := rfl

/-- The orbit coordinate of the identity. -/
@[simp]
theorem hom_rhd_y_one : homRhdY 1 = 0 := rfl

/-- The dilation coordinate of the identity. -/
@[simp]
theorem hom_rhd_r_one : homRhdR 1 = 0 := rfl

/-- The kernel coordinate of the identity. -/
@[simp]
theorem hom_rhd_b_one : homRhdB 1 = 0 := rfl

/-- The orbit coordinate of an inverse. -/
@[simp]
theorem hom_rhd_y_inv (g : HomRhdSol) :
    homRhdY g⁻¹ = -(Real.exp (homRhdR g) * homRhdY g) := rfl

/-- The dilation coordinate of an inverse. -/
@[simp]
theorem hom_rhd_r_inv (g : HomRhdSol) : homRhdR g⁻¹ = -homRhdR g := rfl

/-- The kernel coordinate of an inverse. -/
@[simp]
theorem hom_rhd_b_inv (g : HomRhdSol) :
    homRhdB g⁻¹ = -(Real.exp (-homRhdR g) * homRhdB g) := rfl

noncomputable instance : Group HomRhdSol :=
  Group.ofLeftAxioms
    (fun g k l => hom_rhd_sol_ext (by simp [Real.exp_add]; ring) (by simp [add_assoc])
      (by simp [Real.exp_add]; ring))
    (fun g => hom_rhd_sol_ext (by simp) (by simp) (by simp))
    (fun g => hom_rhd_sol_ext (by simp [← mul_assoc, ← Real.exp_add]) (by simp)
      (by simp [← mul_assoc, ← Real.exp_add]))

instance : TopologicalSpace HomRhdSol := inferInstanceAs (TopologicalSpace (ℝ × ℝ × ℝ))
instance : LocallyCompactSpace HomRhdSol := inferInstanceAs (LocallyCompactSpace (ℝ × ℝ × ℝ))
instance : SecondCountableTopology HomRhdSol :=
  inferInstanceAs (SecondCountableTopology (ℝ × ℝ × ℝ))
instance : T2Space HomRhdSol := inferInstanceAs (T2Space (ℝ × ℝ × ℝ))
instance : MeasurableSpace HomRhdSol := inferInstanceAs (MeasurableSpace (ℝ × ℝ × ℝ))
instance : BorelSpace HomRhdSol := inferInstanceAs (BorelSpace (ℝ × ℝ × ℝ))

/-- The coordinate y is continuous. -/
theorem hom_rhd_y_continuous : Continuous homRhdY := continuous_fst (X := ℝ) (Y := ℝ × ℝ)

/-- The coordinate r is continuous. -/
theorem hom_rhd_r_continuous : Continuous homRhdR :=
  continuous_fst.comp (continuous_snd (X := ℝ) (Y := ℝ × ℝ))

/-- The coordinate b is continuous. -/
theorem hom_rhd_b_continuous : Continuous homRhdB :=
  continuous_snd.comp (continuous_snd (X := ℝ) (Y := ℝ × ℝ))

/-- A point with continuous coordinates is continuous. -/
theorem hom_rhd_pt_continuous {X : Type*} [TopologicalSpace X] {f g h : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun x => homRhdPt (f x) (g x) (h x) :=
  (hf.prodMk (hg.prodMk hh) : Continuous fun x => ((f x, g x, h x) : ℝ × ℝ × ℝ))

instance : IsTopologicalGroup HomRhdSol where
  continuous_mul := by
    have h1 := hom_rhd_y_continuous
    have h2 := hom_rhd_r_continuous
    have h3 := hom_rhd_b_continuous
    exact hom_rhd_pt_continuous
      (((Real.continuous_exp.comp (h2.comp continuous_snd).neg).mul (h1.comp continuous_fst)).add
        (h1.comp continuous_snd)) ((h2.comp continuous_fst).add (h2.comp continuous_snd))
      (((Real.continuous_exp.comp (h2.comp continuous_snd)).mul (h3.comp continuous_fst)).add
        (h3.comp continuous_snd))
  continuous_inv := by
    have h1 := hom_rhd_y_continuous
    have h2 := hom_rhd_r_continuous
    have h3 := hom_rhd_b_continuous
    exact hom_rhd_pt_continuous ((Real.continuous_exp.comp h2).mul h1).neg h2.neg
      ((Real.continuous_exp.comp h2.neg).mul h3).neg

/-- The group is not commutative. -/
theorem hom_rhd_sol_noncomm : ∃ g k : HomRhdSol, g * k ≠ k * g := by
  refine ⟨homRhdPt 0 1 0, homRhdPt 0 0 1, fun h => ?_⟩
  have h1 := congrArg homRhdB h
  simp at h1
  linarith [Real.add_one_le_exp (1 : ℝ)]

/-- Lebesgue measure dy dr db. -/
noncomputable def homRhdSolHaar : Measure HomRhdSol := (volume : Measure (ℝ × ℝ × ℝ))

instance : SigmaFinite homRhdSolHaar := inferInstanceAs (SigmaFinite (volume : Measure (ℝ × ℝ × ℝ)))
instance : IsFiniteMeasureOnCompacts homRhdSolHaar :=
  inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure (ℝ × ℝ × ℝ)))
instance : homRhdSolHaar.IsOpenPosMeasure :=
  inferInstanceAs (Measure.IsOpenPosMeasure (volume : Measure (ℝ × ℝ × ℝ)))

/-- Integration in the order y, r, b. -/
theorem hom_rhd_sol_lintegral {f : HomRhdSol → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂homRhdSolHaar = ∫⁻ y, ∫⁻ r, ∫⁻ b, f (homRhdPt y r b) := by
  have hf' : Measurable fun p : ℝ × ℝ × ℝ => f (homRhdPt p.1 p.2.1 p.2.2) := hf
  refine (lintegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × ℝ)))
    (fun p : ℝ × ℝ × ℝ => f (homRhdPt p.1 p.2.1 p.2.2)) hf'.aemeasurable).trans ?_
  refine lintegral_congr fun y => ?_
  exact lintegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun p : ℝ × ℝ => f (homRhdPt y p.1 p.2)) (hf'.comp measurable_prodMk_left).aemeasurable

/-- Integration in the order r, y, b. -/
theorem hom_rhd_sol_lintegral_swap {f : HomRhdSol → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂homRhdSolHaar = ∫⁻ r, ∫⁻ y, ∫⁻ b, f (homRhdPt y r b) := by
  have h1 : Measurable fun p : (ℝ × ℝ) × ℝ => f (homRhdPt p.1.1 p.1.2 p.2) :=
    hf.comp (hom_rhd_pt_continuous (continuous_fst.comp continuous_fst)
      (continuous_snd.comp continuous_fst) continuous_snd).measurable
  rw [hom_rhd_sol_lintegral hf]
  exact lintegral_lintegral_swap (f := fun y r => ∫⁻ b, f (homRhdPt y r b))
    h1.lintegral_prod_right'.aemeasurable

/-- An affine substitution on the line. -/
theorem hom_rhd_scale {f : ℝ → ℝ≥0∞} (hf : Measurable f) (t v : ℝ) :
    ∫⁻ x, f (Real.exp t * x + v) = ENNReal.ofReal (Real.exp (-t)) * ∫⁻ x, f x := by
  have h1 : Measurable fun x => f (x + v) := hf.comp (measurable_add_const v)
  have h2 := lintegral_map (μ := (volume : Measure ℝ)) h1 (measurable_const_mul (Real.exp t))
  rw [Real.map_volume_mul_left (Real.exp_pos t).ne', lintegral_smul_measure,
    lintegral_add_right_eq_self f v, abs_of_pos (inv_pos.mpr (Real.exp_pos t)), ← Real.exp_neg,
    smul_eq_mul] at h2
  exact h2.symm

/-- Lebesgue measure is right invariant. -/
instance : homRhdSolHaar.IsMulRightInvariant := by
  refine ⟨fun g => Measure.ext_of_lintegral _ fun f hf => ?_⟩
  have hf' : Measurable fun k => f (k * g) := hf.comp (measurable_mul_const g)
  rw [lintegral_map hf (measurable_mul_const g), hom_rhd_sol_lintegral_swap hf',
    hom_rhd_sol_lintegral_swap hf,
    ← lintegral_add_right_eq_self (fun r => ∫⁻ y, ∫⁻ b, f (homRhdPt y r b)) (homRhdR g)]
  refine lintegral_congr fun r => ?_
  have h1 : Measurable fun p : ℝ × ℝ => f (homRhdPt p.1 (r + homRhdR g) p.2) :=
    hf.comp (hom_rhd_pt_continuous continuous_fst continuous_const continuous_snd).measurable
  have h2 (y : ℝ) : ∫⁻ b, f (homRhdPt y r b * g) = ENNReal.ofReal (Real.exp (-homRhdR g)) *
      ∫⁻ b, f (homRhdPt (Real.exp (-homRhdR g) * y + homRhdY g) (r + homRhdR g) b) :=
    hom_rhd_scale
      (f := fun b => f (homRhdPt (Real.exp (-homRhdR g) * y + homRhdY g) (r + homRhdR g) b))
      (h1.comp (measurable_prodMk_left (x := Real.exp (-homRhdR g) * y + homRhdY g)))
      (homRhdR g) (homRhdB g)
  have h3 : Measurable fun y => ∫⁻ b, f (homRhdPt y (r + homRhdR g) b) :=
    h1.lintegral_prod_right'
  have h4 : Measurable fun y =>
      ∫⁻ b, f (homRhdPt (Real.exp (-homRhdR g) * y + homRhdY g) (r + homRhdR g) b) :=
    h3.comp ((measurable_const_mul _).add_const _)
  simp only [h2]
  rw [lintegral_const_mul _ h4, hom_rhd_scale h3, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    ENNReal.ofReal_one, one_mul]

/-- Lebesgue measure is left invariant, so the group is unimodular. -/
instance : homRhdSolHaar.IsMulLeftInvariant := by
  refine ⟨fun g => Measure.ext_of_lintegral _ fun f hf => ?_⟩
  have hf' : Measurable fun k => f (g * k) := hf.comp (measurable_const_mul g)
  rw [lintegral_map hf (measurable_const_mul g), hom_rhd_sol_lintegral_swap hf',
    hom_rhd_sol_lintegral_swap hf,
    ← lintegral_add_left_eq_self (fun r => ∫⁻ y, ∫⁻ b, f (homRhdPt y r b)) (homRhdR g)]
  refine lintegral_congr fun r => ?_
  rw [← lintegral_add_left_eq_self (fun y => ∫⁻ b, f (homRhdPt y (homRhdR g + r) b))
    (Real.exp (-r) * homRhdY g)]
  refine lintegral_congr fun y => ?_
  exact lintegral_add_left_eq_self
    (fun b => f (homRhdPt (Real.exp (-r) * homRhdY g + y) (homRhdR g + r) b))
    (Real.exp r * homRhdB g)

/-- Lebesgue measure is a Haar measure of the group. -/
instance : homRhdSolHaar.IsHaarMeasure where

/-- The volume of a box. -/
theorem hom_rhd_sol_box (a b c d e f : ℝ) :
    homRhdSolHaar {g | homRhdY g ∈ Ioc a b ∧ homRhdR g ∈ Ioc c d ∧ homRhdB g ∈ Ioc e f} =
      ENNReal.ofReal (b - a) * (ENNReal.ofReal (d - c) * ENNReal.ofReal (f - e)) := by
  change ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)))
    (Ioc a b ×ˢ (Ioc c d ×ˢ Ioc e f)) = _
  rw [Measure.prod_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc, Real.volume_Ioc]

/-- Boxes are measurable. -/
theorem hom_rhd_sol_box_measurable (a b c d e f : ℝ) : MeasurableSet
    {g | homRhdY g ∈ Ioc a b ∧ homRhdR g ∈ Ioc c d ∧ homRhdB g ∈ Ioc e f} :=
  (hom_rhd_y_continuous.measurable measurableSet_Ioc).inter
    ((hom_rhd_r_continuous.measurable measurableSet_Ioc).inter
      (hom_rhd_b_continuous.measurable measurableSet_Ioc))

/-- The stabilizer y = 0. It is the ax + b group, with (r, b)(r', b') = (r + r', exp(r') b + b'). -/
noncomputable def homRhdSolStab : Subgroup HomRhdSol where
  carrier := {g | homRhdY g = 0}
  one_mem' := rfl
  mul_mem' := by
    intro g k hg hk
    simp only [mem_setOf_eq] at hg hk ⊢
    simp [hg, hk]
  inv_mem' := by
    intro g hg
    simp only [mem_setOf_eq] at hg ⊢
    simp [hg]

/-- The element (r, b) of the stabilizer. -/
def homRhdStabPt (r b : ℝ) : homRhdSolStab := ⟨homRhdPt 0 r b, rfl⟩

/-- The orbit coordinate vanishes on the stabilizer. -/
theorem hom_rhd_stab_y (h : homRhdSolStab) : homRhdY h = 0 := h.property

instance : MeasurableMul₂ homRhdSolStab := hom_rhd_subgroup_mul _
instance : MeasurableInv homRhdSolStab := hom_rhd_subgroup_inv _

/-- Elements of the stabilizer with measurable coordinates are measurable. -/
theorem hom_rhd_stab_measurable {X : Type*} [MeasurableSpace X] {f g : X → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => homRhdStabPt (f x) (g x) :=
  (((hom_rhd_pt_continuous continuous_const continuous_fst continuous_snd).measurable
    (α := ℝ × ℝ)).comp (hf.prodMk hg)).subtype_mk

/-- The logarithm r of the stabilizer. -/
noncomputable def homRhdSolLog : homRhdSolStab →* Multiplicative ℝ where
  toFun h := Multiplicative.ofAdd (homRhdR h)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The logarithm vanishes on its kernel. -/
theorem hom_rhd_ker_r (k : homRhdSolLog.ker) : homRhdR k.val = 0 := k.property

/-- The kernel of the logarithm is the line of the coordinate b. -/
noncomputable def homRhdKerEquiv : ℝ ≃ᵐ homRhdSolLog.ker where
  toFun b := ⟨homRhdStabPt 0 b, rfl⟩
  invFun k := homRhdB k.val
  left_inv _ := rfl
  right_inv k := Subtype.ext (Subtype.ext
    (hom_rhd_sol_ext k.val.property.symm (hom_rhd_ker_r k).symm rfl))
  measurable_toFun := (hom_rhd_stab_measurable measurable_const measurable_id).subtype_mk
  measurable_invFun :=
    hom_rhd_b_continuous.measurable.comp (measurable_subtype_coe.comp measurable_subtype_coe)

/-- The value of the coordinate map of the kernel. -/
theorem hom_rhd_ker_apply (b : ℝ) : (homRhdKerEquiv b).val = homRhdStabPt 0 b := rfl

/-- The right Haar measure db on the kernel. -/
noncomputable def homRhdKerHaar : Measure homRhdSolLog.ker :=
  (volume : Measure ℝ).map homRhdKerEquiv

instance : SigmaFinite homRhdKerHaar := homRhdKerEquiv.sigmaFinite_map

instance : homRhdKerHaar.IsMulRightInvariant := by
  haveI := hom_rhd_subgroup_mul homRhdSolLog.ker
  refine ⟨fun k => ?_⟩
  have h1 : (fun x => x * k) ∘ homRhdKerEquiv = homRhdKerEquiv ∘ fun b => b + homRhdB k.val := by
    funext b
    refine homRhdKerEquiv.symm.injective ?_
    change Real.exp (homRhdR k.val) * b + homRhdB k.val = b + homRhdB k.val
    rw [hom_rhd_ker_r, Real.exp_zero, one_mul]
  rw [homRhdKerHaar, Measure.map_map (measurable_mul_const k) homRhdKerEquiv.measurable, h1,
    ← Measure.map_map homRhdKerEquiv.measurable (measurable_add_const _),
    map_add_right_eq_self]

/-- The right Haar measure d_r h = exp(−r) dr db of the stabilizer, as k d(a) with da dk. -/
noncomputable def homRhdStabHaar : Measure homRhdSolStab :=
  homRhdStab homRhdSolLog (volume : Measure ℝ) homRhdKerHaar fun a => homRhdStabPt a 0

/-- Integration over the stabilizer. -/
theorem hom_rhd_stab_lintegral {f : homRhdSolStab → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ h, f h ∂homRhdStabHaar = ∫⁻ a, ∫⁻ k, f (homRhdStabPt a (Real.exp a * k)) := by
  have h1 : Measurable fun x : ℝ × homRhdSolLog.ker => x.2.val * homRhdStabPt x.1 0 :=
    (measurable_subtype_coe.comp measurable_snd).mul
      (hom_rhd_stab_measurable measurable_fst measurable_const)
  rw [homRhdStabHaar, homRhdStab, lintegral_map hf h1,
    lintegral_prod (fun x : ℝ × homRhdSolLog.ker => f (x.2.val * homRhdStabPt x.1 0))
      (hf.comp h1).aemeasurable]
  refine lintegral_congr fun a => ?_
  have h2 : Measurable fun k : homRhdSolLog.ker => f (k.val * homRhdStabPt a 0) :=
    hf.comp (measurable_subtype_coe.mul_const _)
  have h3 (k : ℝ) :
      (homRhdKerEquiv k).val * homRhdStabPt a 0 = homRhdStabPt a (Real.exp a * k) := by
    refine Subtype.ext (hom_rhd_sol_ext ?_ ?_ ?_) <;> simp [hom_rhd_ker_apply, homRhdStabPt]
  calc ∫⁻ k, f (k.val * homRhdStabPt a 0) ∂homRhdKerHaar
      = ∫⁻ k, f ((homRhdKerEquiv k).val * homRhdStabPt a 0) :=
        lintegral_map h2 homRhdKerEquiv.measurable
    _ = ∫⁻ k, f (homRhdStabPt a (Real.exp a * k)) := by simp only [h3]

/-- The modular character of the stabilizer: the image of d_r h under left translation by d(t) is
exp(t) d_r h. -/
theorem hom_rhd_stab_modulus (t : ℝ) : homRhdStabHaar.map (fun h => homRhdStabPt t 0 * h) =
    ENNReal.ofReal (Real.exp t) • homRhdStabHaar := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hf' : Measurable fun h => f (homRhdStabPt t 0 * h) := hf.comp (measurable_const_mul _)
  have h0 : Measurable fun p : ℝ × ℝ => f (homRhdStabPt p.1 (Real.exp p.1 * p.2)) :=
    hf.comp (hom_rhd_stab_measurable measurable_fst (measurable_fst.exp.mul measurable_snd))
  have hI : Measurable fun a => ∫⁻ k, f (homRhdStabPt (t + a) (Real.exp (t + a) * k)) :=
    h0.lintegral_prod_right'.comp (measurable_const_add t)
  rw [lintegral_map hf (measurable_const_mul _), hom_rhd_stab_lintegral hf',
    lintegral_smul_measure, hom_rhd_stab_lintegral hf, smul_eq_mul,
    ← lintegral_add_left_eq_self (fun a => ∫⁻ k, f (homRhdStabPt a (Real.exp a * k))) t,
    ← lintegral_const_mul _ hI]
  refine lintegral_congr fun a => ?_
  have h1 := hom_rhd_scale (h0.comp (measurable_prodMk_left (x := t + a))) (-t) 0
  rw [neg_neg] at h1
  refine Eq.trans (lintegral_congr fun k => congrArg f (Subtype.ext ?_)) h1
  refine hom_rhd_sol_ext ?_ ?_ ?_
  · simp [homRhdStabPt]
  · simp [homRhdStabPt]
  · simp [homRhdStabPt, ← mul_assoc, ← Real.exp_add]

/-- The stabilizer is not unimodular: its right Haar measure is not left invariant. -/
theorem hom_rhd_stab_not_left : ¬ homRhdStabHaar.IsMulLeftInvariant := by
  intro hl
  haveI : SigmaFinite homRhdStabHaar :=
    (homRhdKernel homRhdSolLog (hom_rhd_r_continuous.measurable.comp measurable_subtype_coe)
      (hom_rhd_stab_measurable measurable_id measurable_const) fun _ => rfl).sigmaFinite_map
  have h0 : homRhdStabHaar ≠ 0 := by
    intro h
    have h1 := hom_rhd_stab_lintegral (f := fun _ => 1) measurable_const
    rw [h] at h1
    simp at h1
  have h1 := hom_rhd_stab_modulus 1
  rw [map_mul_left_eq_self] at h1
  obtain ⟨S, h2, h3⟩ := hom_rhd_finite_set _ h0
  have h4 := congrArg (fun m : Measure homRhdSolStab => m S) h1
  simp only [Measure.smul_apply, smul_eq_mul] at h4
  have h5 := (ENNReal.mul_left_inj h2 h3).mp ((one_mul _).trans h4)
  rw [eq_comm, ENNReal.ofReal_eq_one, Real.exp_eq_one_iff] at h5
  exact one_ne_zero h5

/-- The orbit map g ↦ y. -/
def homRhdSolAct (_ : Unit) (g : HomRhdSol) : ℝ := homRhdY g

/-- The character coordinate a = −r. -/
def homRhdSolChar (_ : Unit) (g : HomRhdSol) : ℝ := -homRhdR g

/-- The rational group, with y in ℤ, r = 0 and b in 2ℤ. -/
noncomputable def homRhdSolRational : Subgroup HomRhdSol where
  carrier := {g | (∃ n : ℤ, (n : ℝ) = homRhdY g) ∧ homRhdR g = 0 ∧ ∃ m : ℤ, 2 * (m : ℝ) = homRhdB g}
  one_mem' := ⟨⟨0, by simp⟩, rfl, ⟨0, by simp⟩⟩
  mul_mem' := by
    rintro g k ⟨⟨n, hn⟩, h0, m, hm⟩ ⟨⟨n', hn'⟩, h0', m', hm'⟩
    exact ⟨⟨n + n', by simp [← hn, ← hn', h0']⟩, by simp [h0, h0'],
      m + m', by simp [← hm, ← hm', h0', mul_add]⟩
  inv_mem' := by
    rintro g ⟨⟨n, hn⟩, h0, m, hm⟩
    exact ⟨⟨-n, by simp [← hn, h0]⟩, by simp [h0], -m, by simp [← hm, h0]⟩

/-- The rational stabilizer, b in 2ℤ. -/
noncomputable def homRhdSolGamma : Subgroup HomRhdSol := homRhdSolRational ⊓ homRhdSolStab

instance : Countable homRhdSolGamma := by
  refine Function.Injective.countable
    (f := fun g : homRhdSolGamma => ⌊homRhdB g / 2⌋) ?_
  rintro ⟨g, ⟨hg, h0, m, hm⟩, hy⟩ ⟨g', ⟨hg', h0', m', hm'⟩, hy'⟩ he
  have h3 : ⌊homRhdB g / 2⌋ = ⌊homRhdB g' / 2⌋ := he
  rw [← hm, ← hm', mul_div_cancel_left₀ _ (two_ne_zero' ℝ), mul_div_cancel_left₀ _ (two_ne_zero' ℝ),
    Int.floor_intCast, Int.floor_intCast] at h3
  have h4 : homRhdB g = homRhdB g' := by rw [← hm, ← hm', h3]
  have h1 : homRhdY g = 0 := hy
  have h2 : homRhdY g' = 0 := hy'
  exact Subtype.ext (hom_rhd_sol_ext (h1.trans h2.symm) (h0.trans h0'.symm) h4)

/-- The class of k in the circle, the class of b/2. -/
noncomputable def homRhdSolClass (k : homRhdSolLog.ker) : UnitAddCircle :=
  ((homRhdB k.val / 2 : ℝ) : UnitAddCircle)

/-- The circle is the quotient of the kernel by the rational stabilizer. -/
theorem hom_rhd_class_eq (k k' : homRhdSolLog.ker) : homRhdSolClass k = homRhdSolClass k' ↔
    (k'.val : HomRhdSol) * (k.val : HomRhdSol)⁻¹ ∈ homRhdSolGamma := by
  have h1 := hom_rhd_ker_r k
  have h2 := hom_rhd_ker_r k'
  have h3 := hom_rhd_stab_y k.val
  have h4 := hom_rhd_stab_y k'.val
  have h5 : homRhdB ((k'.val : HomRhdSol) * (k.val : HomRhdSol)⁻¹) =
      homRhdB k'.val - homRhdB k.val := by simp [h1, sub_eq_add_neg]
  have h6 : homRhdSolClass k = homRhdSolClass k' ↔
      ((homRhdB k'.val / 2 - homRhdB k.val / 2 : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero, eq_comm]
    rfl
  rw [h6, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    rw [zsmul_one] at hn
    refine ⟨⟨⟨0, by simp [h3, h4]⟩, by simp [h1, h2], n, ?_⟩, ?_⟩
    · rw [h5, hn]; ring
    · change homRhdY _ = 0
      simp [h3, h4]
  · rintro ⟨⟨-, -, n, hn⟩, -⟩
    rw [h5] at hn
    exact ⟨n, by rw [zsmul_one]; linarith⟩

/-- The representative of a point of the circle lies in (0, 1]. -/
theorem hom_rhd_circle_mem (x : UnitAddCircle) :
    0 < (AddCircle.equivIoc (1 : ℝ) 0 x : ℝ) ∧ (AddCircle.equivIoc (1 : ℝ) 0 x : ℝ) ≤ 1 :=
  have h := (AddCircle.equivIoc (1 : ℝ) 0 x).property
  ⟨h.1, h.2.trans_eq (zero_add 1)⟩

/-- The period data. The kernel quotient is the circle, with its measure of mass one. The
representatives of the circle are the points with 0 < b ≤ 2. -/
noncomputable def homRhdModel : HomPeriodModel homRhdSolAct homRhdSolChar
    (Quotient.mk (QuotientGroup.rightRel homRhdSolRational)) (fun _ : Unit => homRhdSolStab)
    (fun _ => UnitAddCircle) where
  ι _ := homRhdSolStab.subtype
  L _ := homRhdSolLog
  q _ := homRhdSolClass
  s _ x := homRhdKerEquiv (2 * (AddCircle.equivIoc (1 : ℝ) 0 x : ℝ))
  T _ k := MeasurableEquiv.addRight (homRhdSolClass k)
  π _ := volume
  fiber _ g g' := by
    constructor
    · intro h
      have h1 : homRhdY g' = homRhdY g := h
      refine ⟨⟨g' * g⁻¹, ?_⟩, inv_mul_cancel_right _ _⟩
      change homRhdY (g' * g⁻¹) = 0
      simp [h1]
    · rintro ⟨k, rfl⟩
      change homRhdY (k.val * g) = homRhdY g
      simp [hom_rhd_stab_y]
  shift _ k g := by
    change -(homRhdR k.val + homRhdR g) = -homRhdR g - homRhdR k.val
    ring
  right_inverse _ x := by
    change ((2 * (AddCircle.equivIoc (1 : ℝ) 0 x : ℝ) / 2 : ℝ) : UnitAddCircle) = x
    rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
    exact (AddCircle.equivIoc (1 : ℝ) 0).symm_apply_apply x
  translate _ k k' := by
    change homRhdSolClass k + homRhdSolClass k' = homRhdSolClass (k * k')
    have h1 : homRhdB (k * k').val = homRhdB k.val + homRhdB k'.val := by
      simp [hom_rhd_ker_r]
    rw [homRhdSolClass, homRhdSolClass, homRhdSolClass, h1, add_div, AddCircle.coe_add]
  probability _ := ⟨by simp⟩
  invariant _ k := measurePreserving_add_right volume (homRhdSolClass k)
  measurable_section _ :=
    measurable_subtype_coe.comp (measurable_subtype_coe.comp (homRhdKerEquiv.measurable.comp
      (measurable_const.mul (measurable_subtype_coe.comp
        (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable))))
  descend _ k k' he g := by
    refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
    have h1 : homRhdSolStab.subtype k'.val * g * (homRhdSolStab.subtype k.val * g)⁻¹ =
        (k'.val : HomRhdSol) * (k.val : HomRhdSol)⁻¹ := by
      rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
      rfl
    rw [h1]
    exact ((hom_rhd_class_eq k k').mp he).1

/-- The exponent κ(λ(g)) with κ(y, a) = y − a. -/
noncomputable def homRhdSolExp (z : Unit) (g : HomRhdSol) : ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
    ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).symm (homRhdSolAct z g, homRhdSolChar z g))

/-- The exponent is y + r. It depends on the orbit and on the stabilizer. -/
theorem hom_rhd_sol_exp (z : Unit) (g : HomRhdSol) :
    homRhdSolExp z g = homRhdY g + homRhdR g := sub_neg_eq_add _ _

/-- The orbit measure exp(−y) dy. -/
noncomputable def homRhdSolBase : Measure ℝ :=
  (volume : Measure ℝ).withDensity fun y => ENNReal.ofReal (Real.exp (-y))

instance : SigmaFinite homRhdSolBase := SigmaFinite.withDensity_ofReal _

/-- The orbit is the whole line. -/
theorem hom_rhd_sol_range (z : Unit) : range (homRhdSolAct z) = univ :=
  eq_univ_of_forall fun y => ⟨homRhdPt y 0 0, rfl⟩

/-- The law of the metric measure: g acts on the orbit by y ↦ exp(−r) y + y'. -/
theorem hom_rhd_sol_metric (z : Unit) :
    HomRhdMetric (homRhdSolAct z) (homRhdSolExp z) homRhdSolBase := by
  intro x
  have ht : Measurable fun y => Real.exp (-homRhdR x) * y + homRhdY x := by fun_prop
  have hj : Measurable fun y => y - Real.exp (homRhdR x) * (y - homRhdY x) + homRhdR x := by
    fun_prop
  refine ⟨_, _, ht, hj, fun g => rfl, fun g => ?_, ?_⟩
  · simp only [hom_rhd_sol_exp, homRhdSolAct, hom_rhd_y_mul, hom_rhd_r_mul, hom_rhd_y_inv,
      hom_rhd_r_inv, neg_neg]
    ring
  have h0 : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (-y)) := by fun_prop
  rw [hom_rhd_sol_range, Measure.restrict_univ]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hj' := hj.exp.ennreal_ofReal
  have h1 : Measurable fun u => ENNReal.ofReal (Real.exp (-(Real.exp (homRhdR x) *
      (u - homRhdY x)))) * f u := by fun_prop
  have hft : Measurable fun y => f (Real.exp (-homRhdR x) * y + homRhdY x) := hf.comp ht
  have hjf : Measurable ((fun y => ENNReal.ofReal (Real.exp
      (y - Real.exp (homRhdR x) * (y - homRhdY x) + homRhdR x))) * f) := hj'.mul hf
  rw [lintegral_map hf ht, lintegral_withDensity_eq_lintegral_mul _ hj' hf, homRhdSolBase,
    lintegral_withDensity_eq_lintegral_mul _ h0 hft,
    lintegral_withDensity_eq_lintegral_mul _ h0 hjf]
  have h2 := hom_rhd_scale h1 (-homRhdR x) (homRhdY x)
  rw [neg_neg, ← lintegral_const_mul _ h1] at h2
  refine Eq.trans (lintegral_congr fun y => ?_) (h2.trans (lintegral_congr fun y => ?_))
  · simp only [Pi.mul_apply, add_sub_cancel_right, ← mul_assoc,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  · simp only [Pi.mul_apply, ← mul_assoc]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← Real.exp_add]
    congr 3
    ring

/-- The section y ↦ (y, 0, 0) of the orbit map. -/
def homRhdSolSection (y : range (homRhdSolAct ())) : HomRhdSol := homRhdPt y 0 0

/-- The exponent is measurable. -/
theorem hom_rhd_exp_measurable (z : Unit) : Measurable (homRhdSolExp z) := by
  rw [funext (hom_rhd_sol_exp z)]
  exact (hom_rhd_y_continuous.add hom_rhd_r_continuous).measurable

/-- The integral over the stabilizer at one point of the orbit, with the density exp(y + r). -/
theorem hom_rhd_sol_fiber {f : HomRhdSol → ℝ≥0∞} (hf : Measurable f) (y : ℝ) :
    ∫⁻ h : homRhdSolStab, ENNReal.ofReal (Real.exp (homRhdSolExp () (h.val * homRhdPt y 0 0))) *
        f (h.val * homRhdPt y 0 0) ∂homRhdStabHaar =
      ENNReal.ofReal (Real.exp y) * ∫⁻ r, ∫⁻ b, f (homRhdPt y r b) := by
  have hm : Measurable fun h : homRhdSolStab => h.val * homRhdPt y 0 0 :=
    measurable_subtype_coe.mul_const _
  have hA : Measurable fun p : ℝ × ℝ => f (homRhdPt y p.1 p.2) :=
    hf.comp (hom_rhd_pt_continuous continuous_const continuous_fst continuous_snd).measurable
  have hA' : Measurable fun r => ∫⁻ b, f (homRhdPt y r b) := hA.lintegral_prod_right'
  have hI : Measurable fun h : homRhdSolStab =>
      ENNReal.ofReal (Real.exp (homRhdSolExp () (h.val * homRhdPt y 0 0))) *
        f (h.val * homRhdPt y 0 0) :=
    ((hom_rhd_exp_measurable ()).comp hm).exp.ennreal_ofReal.mul (hf.comp hm)
  rw [hom_rhd_stab_lintegral hI,
    ← lintegral_const_mul _ hA']
  refine lintegral_congr fun a => ?_
  have hb : Measurable fun b => f (homRhdPt y a b) := hA.comp (measurable_prodMk_left (x := a))
  have hb' : Measurable fun k => f (homRhdPt y a (Real.exp a * k + 0)) :=
    hb.comp ((measurable_const_mul _).add_const _)
  have h1 (k : ℝ) : (homRhdStabPt a (Real.exp a * k)).val * homRhdPt y 0 0 =
      homRhdPt y a (Real.exp a * k + 0) := by
    refine hom_rhd_sol_ext ?_ ?_ ?_ <;> simp [homRhdStabPt]
  simp only [h1, hom_rhd_sol_exp, hom_rhd_y_pt, hom_rhd_r_pt]
  rw [lintegral_const_mul _ hb', hom_rhd_scale hb, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel_right]

/-- The right side of (13.5) in the model, computed by substitution: it is dy dr db. -/
theorem hom_rhd_sol_density : homRhdMeasure homRhdSolStab.subtype homRhdSolSection homRhdSolLog
    (fun a => homRhdStabPt a 0) (homRhdSolBase.comap ((↑) : range (homRhdSolAct ()) → ℝ)) volume
    homRhdKerHaar (homRhdSolExp ()) = homRhdSolHaar := by
  have hr : MeasurableSet (range (homRhdSolAct ())) := by
    rw [hom_rhd_sol_range]; exact MeasurableSet.univ
  let e₀ : ℝ → range (homRhdSolAct ()) := fun y => ⟨y, homRhdPt y 0 0, rfl⟩
  have he : Measurable e₀ := measurable_id.subtype_mk
  have h1 : homRhdSolBase.comap ((↑) : range (homRhdSolAct ()) → ℝ) = homRhdSolBase.map e₀ := by
    rw [← (MeasurableEmbedding.subtype_coe hr).comap_map (homRhdSolBase.map e₀),
      Measure.map_map measurable_subtype_coe he]
    exact congrArg _ Measure.map_id.symm
  have hσ : Measurable homRhdSolSection :=
    (hom_rhd_pt_continuous continuous_subtype_val continuous_const continuous_const).measurable
  have h0 : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (-y)) := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  obtain ⟨h2, h3⟩ := hom_rhd_measure_lintegral homRhdSolStab.subtype measurable_subtype_coe hσ
    (L := homRhdSolLog) (d := fun a => homRhdStabPt a 0) (hom_rhd_exp_measurable ())
    (homRhdSolBase.map e₀) volume homRhdKerHaar hf
  have hA : Measurable fun p : (ℝ × ℝ) × ℝ => f (homRhdPt p.1.1 p.1.2 p.2) :=
    hf.comp (hom_rhd_pt_continuous (continuous_fst.comp continuous_fst)
      (continuous_snd.comp continuous_fst) continuous_snd).measurable
  have hB : Measurable fun y => ∫⁻ r, ∫⁻ b, f (homRhdPt y r b) :=
    hA.lintegral_prod_right'.lintegral_prod_right'
  rw [h1, h3, lintegral_map h2 he]
  refine (lintegral_congr fun y => hom_rhd_sol_fiber hf y).trans ?_
  rw [homRhdSolBase, lintegral_withDensity_eq_lintegral_mul _ h0
    (Real.measurable_exp.ennreal_ofReal.mul hB), hom_rhd_sol_lintegral hf]
  refine lintegral_congr fun y => ?_
  rw [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]

/-- The elementary data of the model. -/
noncomputable def homRhdModelData : HomRhdData homRhdModel homRhdSolHaar homRhdSolBase
    (volume : Measure ℝ) homRhdSolExp (fun _ => homRhdSolGamma) where
  σ _ := homRhdSolSection
  d _ a := homRhdStabPt a 0
  μ _ := homRhdKerHaar
  lift _ _ := rfl
  log _ _ := rfl
  measurable_σ _ :=
    (hom_rhd_pt_continuous continuous_subtype_val continuous_const continuous_const).measurable
  measurable_d _ := hom_rhd_stab_measurable measurable_id measurable_const
  measurable_act _ := hom_rhd_y_continuous.measurable
  measurable_range z := by rw [hom_rhd_sol_range]; exact MeasurableSet.univ
  measurable_L _ := hom_rhd_r_continuous.measurable.comp measurable_subtype_coe
  measurable_q _ := (AddCircle.measurable_mk' (a := (1 : ℝ))).comp
    ((hom_rhd_b_continuous.measurable.comp
      (measurable_subtype_coe.comp measurable_subtype_coe)).div_const 2)
  measurable_c := hom_rhd_exp_measurable
  embedding _ := MeasurableEmbedding.subtype_coe
    (hom_rhd_y_continuous.measurable (measurableSet_singleton 0))
  sigmaFinite _ := inferInstanceAs (SigmaFinite homRhdKerHaar)
  right_invariant _ := inferInstanceAs homRhdKerHaar.IsMulRightInvariant
  rational _ := by
    rintro g ⟨⟨-, h0, -⟩, hy⟩
    exact ⟨⟨g, hy⟩, h0, rfl⟩
  quotient _ k k' := by
    refine (hom_rhd_class_eq k k').trans ⟨fun h => ⟨_, h, inv_mul_cancel_right _ _⟩, ?_⟩
    rintro ⟨γ, hγ, he⟩
    have h1 : γ = (k'.val : HomRhdSol) * (k.val : HomRhdSol)⁻¹ := eq_mul_inv_of_mul_eq he
    rwa [← h1]
  metric := hom_rhd_sol_metric
  normalized _ := by
    refine ⟨{g | homRhdY g ∈ Ioc 0 1 ∧ homRhdR g ∈ Ioc 0 1 ∧ homRhdB g ∈ Ioc 0 1}, ?_⟩
    have h1 := hom_rhd_sol_box 0 1 0 1 0 1
    simp only [sub_zero, ENNReal.ofReal_one, mul_one] at h1
    have h2 := hom_rhd_sol_density
    refine ⟨(congrArg (fun m : Measure HomRhdSol => m _) h2).symm, ?_, ?_⟩
    · exact fun h3 => one_ne_zero (h1.symm.trans
        ((congrArg (fun m : Measure HomRhdSol => m _) h2).symm.trans h3))
    · exact fun h3 => ENNReal.one_ne_top (h1.symm.trans
        ((congrArg (fun m : Measure HomRhdSol => m _) h2).symm.trans h3))

/-- The stabilizer mass of the model is 2. -/
theorem hom_rhd_model_mass (z : Unit) : homRhdModelData.mass z = 2 := by
  have h1 : homRhdKerEquiv ⁻¹' range (homRhdModel.s z) = Ioc 0 2 := by
    ext b
    constructor
    · rintro ⟨x, hx⟩
      have h2 : 2 * (AddCircle.equivIoc (1 : ℝ) 0 x : ℝ) = b := homRhdKerEquiv.injective hx
      have h3 := hom_rhd_circle_mem x
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
    · rintro ⟨h2, h3⟩
      have h4 := (AddCircle.equivIoc (1 : ℝ) 0).apply_symm_apply
        ⟨b / 2, by linarith, by linarith⟩
      refine ⟨(AddCircle.equivIoc (1 : ℝ) 0).symm ⟨b / 2, by linarith, by linarith⟩, ?_⟩
      refine congrArg homRhdKerEquiv ?_
      rw [h4]
      ring
  change (((volume : Measure ℝ).map homRhdKerEquiv) (range (homRhdModel.s z))).toReal = 2
  rw [homRhdKerEquiv.map_apply, h1, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal zero_le_two]

/-- The fundamental domain of the model is 0 < exp(−r) b ≤ 2. -/
theorem hom_rhd_model_domain (g : HomRhdSol) : g ∈ homRhdModelData.domain () ↔
    Real.exp (-homRhdR g) * homRhdB g ∈ Ioc (0 : ℝ) 2 := by
  have h0 (y a k : ℝ) : homRhdPt 0 0 k * (homRhdPt 0 a 0 * homRhdPt y 0 0) =
      homRhdPt y a (Real.exp a * k) := by
    refine hom_rhd_sol_ext ?_ ?_ ?_ <;> simp
  constructor
  · rintro ⟨⟨⟨y, a⟩, x⟩, rfl⟩
    have h1 := h0 y a (2 * (AddCircle.equivIoc (1 : ℝ) 0 x : ℝ))
    have h3 := hom_rhd_circle_mem x
    change Real.exp (-homRhdR (homRhdPt 0 0 _ * (homRhdPt 0 a 0 * homRhdPt y 0 0))) *
      homRhdB (homRhdPt 0 0 _ * (homRhdPt 0 a 0 * homRhdPt y 0 0)) ∈ _
    rw [h1, hom_rhd_r_pt, hom_rhd_b_pt, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul]
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  · rintro ⟨h2, h3⟩
    have h4 := (AddCircle.equivIoc (1 : ℝ) 0).apply_symm_apply
      ⟨Real.exp (-homRhdR g) * homRhdB g / 2, by linarith, by linarith⟩
    refine ⟨((⟨homRhdY g, g, rfl⟩, homRhdR g), (AddCircle.equivIoc (1 : ℝ) 0).symm
      ⟨Real.exp (-homRhdR g) * homRhdB g / 2, by linarith, by linarith⟩), ?_⟩
    have h5 := h0 (homRhdY g) (homRhdR g) (Real.exp (-homRhdR g) * homRhdB g)
    change homRhdPt 0 0 (2 * ((AddCircle.equivIoc (1 : ℝ) 0 _ : Ioc _ _) : ℝ)) *
      (homRhdPt 0 (homRhdR g) 0 * homRhdPt (homRhdY g) 0 0) = g
    rw [h4, mul_div_cancel₀ _ (two_ne_zero' ℝ), h5, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul]
    rfl

/-- **An instance of `HomUnfoldingData`** with a noncommutative unimodular group, a stabilizer that
is not unimodular, mass 2 and exponent κ(y, a) = y − a. Its field `haar` comes from
`hom_rhd_haar`. -/
noncomputable def homRhdModelUnfolding : HomUnfoldingData homRhdModel homRhdSolHaar homRhdSolBase
    (volume : Measure ℝ) (fun _ => 2) homRhdSolExp (fun _ => homRhdSolGamma) where
  σ := homRhdModelData.σ
  d := homRhdModelData.d
  dom := homRhdModelData.domain
  lift := homRhdModelData.lift
  log := homRhdModelData.log
  measurable_σ := homRhdModelData.measurable_σ
  measurable_d := (homRhdUnfolding homRhdModelData).measurable_d
  domain := (homRhdUnfolding homRhdModelData).domain
  haar z := by
    have h1 := (hom_rhd_haar homRhdModelData z).2.2.1
    rwa [hom_rhd_model_mass] at h1

/-- The product measure in the coordinates h̄ d(ℓ) σ(y) of the model. -/
noncomputable def homRhdModelProduct : Measure HomRhdSol :=
  (((homRhdSolBase.comap ((↑) : range (homRhdSolAct ()) → ℝ)).prod volume).prod
    (homRhdModel.π ())).map fun w => homRhdModel.ι () (homRhdModel.s () w.2).val *
      (homRhdModel.ι () (homRhdModelUnfolding.d () w.1.2) * homRhdModelUnfolding.σ () w.1.1)

/-- **No other mass is possible.** If (13.5) holds in the model with the mass T, then T = 2. In
particular it fails for T = 2⁻¹ and for T = 2². -/
theorem hom_rhd_model_mass_forced {T : ℝ}
    (h : homRhdSolHaar.restrict (homRhdModelUnfolding.dom ()) =
      (ENNReal.ofReal T • homRhdModelProduct).withDensity
        fun g => ENNReal.ofReal (Real.exp (homRhdSolExp () g))) : T = 2 := by
  refine hom_rhd_mass_unique (S := homRhdModelUnfolding.dom ()) ?_ h (homRhdModelUnfolding.haar ())
  have h1 := hom_rhd_sol_box 0 1 0 1 0 1
  simp only [sub_zero, ENNReal.ofReal_one, mul_one] at h1
  intro h2
  have h3 := measure_mono_null (fun g hg => (hom_rhd_model_domain g).mpr ?_) h2 (s := {g |
    homRhdY g ∈ Ioc 0 1 ∧ homRhdR g ∈ Ioc 0 1 ∧ homRhdB g ∈ Ioc 0 1})
  · exact one_ne_zero (h1.symm.trans h3)
  · obtain ⟨-, ⟨h4, -⟩, h5, h6⟩ := hg
    have h7 : Real.exp (-homRhdR g) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact ⟨mul_pos (Real.exp_pos _) h5, by nlinarith [Real.exp_pos (-homRhdR g)]⟩

/-- With the mass 2, (13.5) fails in the model for every exponent b that is at most y + r − 2 where
0 < y ≤ 1 and 1 < r ≤ 2. The two tests of the sign follow. -/
theorem hom_rhd_model_exponent {b : HomRhdSol → ℝ}
    (hb : ∀ g, homRhdY g ∈ Ioc 0 1 → homRhdR g ∈ Ioc 1 2 → b g ≤ homRhdY g + homRhdR g - 2) :
    homRhdSolHaar.restrict (homRhdModelUnfolding.dom ()) ≠
      (ENNReal.ofReal 2 • homRhdModelProduct).withDensity
        fun g => ENNReal.ofReal (Real.exp (b g)) := by
  intro h
  let S : Set HomRhdSol := {g | homRhdY g ∈ Ioc 0 1 ∧ homRhdR g ∈ Ioc 1 2 ∧ homRhdB g ∈ Ioc 0 1}
  have hS : MeasurableSet S := hom_rhd_sol_box_measurable 0 1 1 2 0 1
  have hsub : S ⊆ homRhdModelUnfolding.dom () := by
    rintro g ⟨-, ⟨h4, -⟩, h5, h6⟩
    have h7 : Real.exp (-homRhdR g) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact (hom_rhd_model_domain g).mpr
      ⟨mul_pos (Real.exp_pos _) h5, by nlinarith [Real.exp_pos (-homRhdR g)]⟩
  have h1 : homRhdSolHaar.restrict (homRhdModelUnfolding.dom ()) S = 1 := by
    rw [Measure.restrict_eq_self _ hsub]
    refine (hom_rhd_sol_box 0 1 1 2 0 1).trans ?_
    norm_num
  have h2 : homRhdSolHaar.restrict (homRhdModelUnfolding.dom ()) S =
      ∫⁻ g in S, ENNReal.ofReal (Real.exp (homRhdSolExp () g))
        ∂(ENNReal.ofReal 2 • homRhdModelProduct) :=
    (congrArg (fun m : Measure HomRhdSol => m S) (homRhdModelUnfolding.haar ())).trans
      (withDensity_apply _ hS)
  have h3 := (congrArg (fun m : Measure HomRhdSol => m S) h).trans (withDensity_apply _ hS)
  have hc : Measurable fun g => ENNReal.ofReal (Real.exp (homRhdSolExp () g)) :=
    (homRhdModelData.measurable_c ()).exp.ennreal_ofReal
  have h4 : homRhdSolHaar.restrict (homRhdModelUnfolding.dom ()) S ≤
      ENNReal.ofReal (Real.exp (-2)) *
        homRhdSolHaar.restrict (homRhdModelUnfolding.dom ()) S := by
    conv_lhs => rw [h3]
    rw [h2, ← lintegral_const_mul _ hc]
    refine setLIntegral_mono (hc.const_mul _) fun g hg => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hom_rhd_sol_exp]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    linarith [hb g hg.1 hg.2.1]
  rw [h1, mul_one, ENNReal.one_le_ofReal, Real.one_le_exp_iff] at h4
  norm_num at h4

/-- **The sign of the exponent on the stabilizer.** The mass is 2, and only the stabilizer part of κ
is reversed: κ(y, a) = y + a in place of y − a. Then (13.5) fails in the model. -/
theorem hom_rhd_model_sign : homRhdSolHaar.restrict (homRhdModelUnfolding.dom ()) ≠
    (ENNReal.ofReal 2 • homRhdModelProduct).withDensity
      fun g => ENNReal.ofReal (Real.exp (homRhdSolAct () g + homRhdSolChar () g)) := by
  refine hom_rhd_model_exponent fun g _ hr => ?_
  change homRhdY g + -homRhdR g ≤ _
  linarith [hr.1]

/-- **The sign of the whole exponent.** With the mass 2 and exp(−κ∘λ) in place of exp(κ∘λ), (13.5)
fails in the model. -/
theorem hom_rhd_model_sign_full : homRhdSolHaar.restrict (homRhdModelUnfolding.dom ()) ≠
    (ENNReal.ofReal 2 • homRhdModelProduct).withDensity
      fun g => ENNReal.ofReal (Real.exp (-homRhdSolExp () g)) := by
  refine hom_rhd_model_exponent fun g hy hr => ?_
  rw [hom_rhd_sol_exp]
  linarith [hy.1, hr.1]

/-- **The order of the factors.** With d(ℓ) h̄ σ(y) in place of h̄ d(ℓ) σ(y), (13.5) fails in the
model on the same fundamental domain, for every mass and every exponent. The reason is the support:
the elements d(ℓ) h̄ σ(y) have 0 < b ≤ 2 and miss a part of that domain. Without the quotient, on
the whole group, the swapped order satisfies an identity with the exponent y in place of y + r. So
what the swapped order loses is the modulus. This last remark is not proved here. -/
theorem hom_rhd_model_order (T : ℝ) (b : HomRhdSol → ℝ) :
    homRhdSolHaar.restrict (homRhdModelUnfolding.dom ()) ≠ (ENNReal.ofReal T •
      (((homRhdSolBase.comap ((↑) : range (homRhdSolAct ()) → ℝ)).prod volume).prod
        (homRhdModel.π ())).map fun w => homRhdModel.ι () (homRhdModelUnfolding.d () w.1.2) *
          (homRhdModel.ι () (homRhdModel.s () w.2).val *
            homRhdModelUnfolding.σ () w.1.1)).withDensity
      fun g => ENNReal.ofReal (Real.exp (b g)) := by
  intro h
  let S : Set HomRhdSol := {g | homRhdY g ∈ Ioc 0 1 ∧ homRhdR g ∈ Ioc 1 2 ∧ homRhdB g ∈ Ioc 2 4}
  have hS : MeasurableSet S := hom_rhd_sol_box_measurable 0 1 1 2 2 4
  have hsub : S ⊆ homRhdModelUnfolding.dom () := by
    rintro g ⟨-, ⟨h4, -⟩, h5, h6⟩
    have h7 : Real.exp (-homRhdR g) * 2 ≤ 1 := by
      have h8 : Real.exp (-homRhdR g) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      have h9 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
      have h10 := Real.add_one_le_exp (1 : ℝ)
      nlinarith [Real.exp_pos (-1)]
    exact (hom_rhd_model_domain g).mpr
      ⟨mul_pos (Real.exp_pos _) (by linarith), by nlinarith [Real.exp_pos (-homRhdR g)]⟩
  have h1 : homRhdSolHaar.restrict (homRhdModelUnfolding.dom ()) S ≠ 0 := by
    rw [Measure.restrict_eq_self _ hsub]
    refine (hom_rhd_sol_box 0 1 1 2 2 4).trans_ne ?_
    norm_num
  refine h1 ?_
  rw [h]
  refine withDensity_absolutelyContinuous _ _ ?_
  have hm : Measurable fun w : (range (homRhdSolAct ()) × ℝ) × UnitAddCircle =>
      homRhdModel.ι () (homRhdModelUnfolding.d () w.1.2) *
        (homRhdModel.ι () (homRhdModel.s () w.2).val * homRhdModelUnfolding.σ () w.1.1) :=
    ((homRhdModelUnfolding.measurable_d ()).comp (measurable_snd.comp measurable_fst)).mul
      (((homRhdModel.measurable_section ()).comp measurable_snd).mul
        ((homRhdModelUnfolding.measurable_σ ()).comp (measurable_fst.comp measurable_fst)))
  rw [Measure.smul_apply, Measure.map_apply hm hS]
  refine (congrArg _ (measure_mono_null (t := ∅) ?_ measure_empty)).trans (smul_zero _)
  rintro ⟨⟨y, a⟩, x⟩ ⟨-, -, h5, -⟩
  have h3 := hom_rhd_circle_mem x
  have h6 : homRhdB (homRhdPt 0 a 0 * (homRhdPt 0 0 (2 * (AddCircle.equivIoc (1 : ℝ) 0 x : ℝ)) *
      homRhdPt y 0 0)) = 2 * (AddCircle.equivIoc (1 : ℝ) 0 x : ℝ) := by simp
  have h7 : 2 < 2 * (AddCircle.equivIoc (1 : ℝ) 0 x : ℝ) := by rw [← h6]; exact h5
  linarith [h3.2]

/-- Proposition 13.1 in the model, from `hom_unfold_orbit`: the mass 2 stands once in front of the
integral with the normalized period. -/
theorem hom_rhd_model_unfold {φ : ℝ → ℂ} (hφ : Continuous φ) {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (t : ℝ × ℝ) {Ψ : Quotient (QuotientGroup.rightRel homRhdSolRational) → ℝ}
    (hΨ : Measurable fun x => Ψ (Quotient.mk _ x))
    (hi : IntegrableOn (fun k => homUnfoldTest (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ))
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) id id homRhdSolAct
      homRhdSolChar φ g t () k * (Ψ (Quotient.mk _ k) : ℂ)) (homRhdModelUnfolding.dom ())
      homRhdSolHaar) :
    ∫ k in homRhdModelUnfolding.dom (), homUnfoldTest (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ))
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) id id homRhdSolAct
      homRhdSolChar φ g t () k * (Ψ (Quotient.mk _ k) : ℂ) ∂homRhdSolHaar =
      ((2 : ℝ) : ℂ) * ∫ y in range (homRhdSolAct ()), ∫ a,
        φ y * (g ((y, a) - t) : ℂ) * homRhdModel.period Ψ () y a ∂volume ∂homRhdSolBase := by
  refine Eq.trans (b := ((2 : ℝ) : ℂ) * ∫ y in range (homRhdSolAct ()), ∫ a,
    φ (id y) * (g ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).symm
      ((id y, a) - ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) t)) : ℂ) *
        homRhdModel.period Ψ () y a ∂volume ∂homRhdSolBase) ?_ (congrArg _ ?_)
  · exact hom_unfold_orbit (e := ContinuousLinearEquiv.refl ℝ (ℝ × ℝ))
      (κ := ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) (ξ := id) (u := id)
      homRhdModelUnfolding (fun _ => hom_rhd_y_continuous.measurable)
      (fun _ => hom_rhd_r_continuous.measurable.neg) homRhdModelData.measurable_range
      (fun _ => two_pos) measurable_id measurable_id hφ hg t hΨ () hi
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  have h1 : (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).symm
      ((y, a) - ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) t) = (y, a) - t := rfl
  simp only [id_eq, h1]

end Example

end Manin
