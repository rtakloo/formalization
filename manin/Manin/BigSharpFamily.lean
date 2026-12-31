import Manin.GaloisReciprocals
import Manin.NilFamily
import Manin.NonIntegral

/-! Proposition 11.2. The exceptional set for each character is independent
of the height bound. The count of residue points concerns the ambient
component, whereas the total mass is that of the tilted fiber. -/

namespace Manin
open MeasureTheory Filter Asymptotics Set IsDedekindDomain
open scoped Classical NumberField

section Mass

variable {K : Type} [Field K] [NumberField K]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {V : ℕ → HeightOneSpectrum (𝓞 K)}
    {I : Type*} [Fintype I] [DecidableEq I]
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    {X : ℕ → Type} [∀ v, MeasurableSpace (X v)]
    {μ : ∀ v, Measure (X v)} [∀ v, IsFiniteMeasure (μ v)]
    {u : ∀ v, X v → I → ℝ} {ε : ℝ}

/-- The critical measure may have an error exponent smaller than one half. -/
theorem big_sharp_total_mass (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)
    (hε : 0 < ε) (hu : ∀ v, Measurable (u v))
    (he : LocalEstimate (placeNorm V) ε (fun j => fieldRow (F j) hcov) μ u
      (fun _ _ => 1)) :
    (fun v => (μ v).real univ - 1) =O[atTop] (fun v => (placeNorm V v)⁻¹) := by
  have hscale : (fun v => placeNorm V v ^ (-(1 + ε))) =O[atTop]
      (fun v => (placeNorm V v)⁻¹) := by
    refine isBigO_of_le atTop fun v => ?_
    have hq := (one_lt_placeNorm V v).le
    have hq' := zero_le_one.trans hq
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hq' _), Real.norm_of_nonneg (inv_nonneg.mpr hq'),
      ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hq (by linarith only [hε])
  let a := fun v => firstContact (placeNorm V) (fun j => fieldRow (F j) hcov) v univ
  obtain ⟨δ,hδ,ho⟩ := he
  have he' : (fun v => ((μ v).real univ : ℂ) - a v) =O[atTop] δ := by
    refine isBigO_of_le atTop fun v => ?_
    have h := hδ v 1 (fun _ => univ) (fun _ => MeasurableSet.univ)
      (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    simp only [Fin.sum_univ_one, VectorMeasure.sub_apply, boxMeasure_apply (hu v)
      (integrable_const _) MeasurableSet.univ, indicator_univ, one_mul, integral_const,
      Complex.real_smul, mul_one] at h
    exact h.trans (Real.le_norm_self _)
  have ha : (fun v => a v - 1) =O[atTop] (fun v => (placeNorm V v)⁻¹) := by
    refine IsBigO.of_bound ((∑ j, Module.finrank K (F j) : ℕ) : ℝ) (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (inv_pos.mpr (zero_lt_one.trans (one_lt_placeNorm V v))).le]
    exact norm_firstContact_univ_sub_one_le F hcov v
  have h := (he'.trans (ho.trans hscale)).add ha
  simp only [sub_add_sub_cancel] at h
  have h' := isBigO_norm_left.mpr h
  rw [← isBigO_norm_left]
  exact h'.congr_left fun v => by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]

theorem big_sharp_mass_of_localEstimate {T : Type} [Fintype T] {a : NilPlace K T → ℝ}
    (hV : Function.Injective V) (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)
    (hε : 0 < ε) (hu : ∀ v, Measurable (u v))
    (he : LocalEstimate (placeNorm V) ε (fun j => fieldRow (F j) hcov) μ u
      (fun _ _ => 1)) (hval : ∀ n, a (.inl (V n)) = (μ n).real univ)
    (P : Set (NilPlace K T)) :
    (fun v : P => a v.val - 1) =O[cofinite] (fun v : P => (nilNorm v.val)⁻¹) := by
  refine nil_error_of_listing hV hcov (a := fun v => a v - 1) ?_ P
  simp_rw [hval]
  exact big_sharp_total_mass F hcov hε hu he

end Mass

variable {X Z : Type*} {D : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace D]
    {π : Measure X} [IsProbabilityMeasure π] {x : D → X} {dg : Measure D}
    {H : D → ℝ} {R : Z → X → X} {χ : Z → ℂ} {d m : ℕ}

section Family

variable {ι : Type*} {Y : ι → Type*} {O : ι → Type}
    [∀ v, Group (O v)] [∀ v, TopologicalSpace (O v)] [∀ v, MeasurableSpace (O v)]
    {y : D → (∀ v, Y v)} {L : ι → Set (X → X)}
    {η : ∀ v, O v → Y v} {μ : ∀ v, Measure (O v)}
    {P : Set ι} {Q : Set ℕ} {q N J : ι → ℝ} {S : ∀ v, Set (O v)}

/-- A single tube per place works for all sufficiently large residue
cardinalities. It can be set to the empty set at every excluded place. -/
theorem big_split_of_sharp_family
    (hQ : ¬ Summable (fun p : Q => (p.val : ℝ)⁻¹)) (hd : 1 ≤ d) (hm : 0 < m)
    (hp : ∀ᶠ r : Q in cofinite, ∃ v : P, q v = (r.val : ℝ))
    (hq : Tendsto (fun v : P => q v) cofinite atTop)
    (hω : (fun v : P => (μ v).real univ - 1) =O[cofinite] (fun v : P => (q v)⁻¹))
    (hN : (fun v : P => N v - q v ^ (d - 1)) =O[cofinite]
      (fun v : P => q v ^ (d - 1) * Real.sqrt (q v)⁻¹))
    (hJ : (fun v : P => J v) =O[cofinite] (fun v : P => q v ^ (d - 1) / q v))
    (hl : ∀ᶠ v : P in cofinite, ∀ A C : ℝ,
      2 ≤ q v → 4 * (2*C + 2*m) ≤ q v → 0 < m → 0 < q v ^ (d - 1) →
      (2*A)^2 ≤ q v →
      |N v - q v ^ (d - 1)| ≤ A * q v ^ (d - 1) * Real.sqrt (q v)⁻¹ →
      0 ≤ C → J v ≤ C * q v ^ (d - 1) / q v →
      MeasurableSet (S v) ∧ (μ v).real (S v) = N v * (q v - 1) / q v ^ (d + 1) ∧
      ∀ bad, NilTubeAt dg π x y H R χ L bad (1 / 2) v (η v) (S v)) :
    NilSplitTubes dg π x y H R χ L μ η := by
  obtain ⟨A,C,hC,hs⟩ := nil_shell_sizes (p := fun v : P => q v) (N := fun v => N v)
    (E := fun v => J v) (d := d) m hq hN hJ
  let good := fun v => v ∈ P ∧ MeasurableSet (S v) ∧
    (μ v).real (S v) = N v * (q v - 1) / q v ^ (d + 1) ∧
    ∀ bad, NilTubeAt dg π x y H R χ L bad (1 / 2) v (η v) (S v)
  have hg : ∀ᶠ v : P in cofinite, good v := by
    filter_upwards [hs,hl] with v hv hmodel
    obtain ⟨hp',hlg,hpos,ha,hn,hb⟩ := hv
    exact ⟨v.property,hmodel A C hp' hlg hm hpos ha hn hC hb⟩
  let bad := (eventually_cofinite.mp hg).toFinset.image Subtype.val
  let V := fun v => if good v then S v else ∅
  refine ⟨P,Q,d,q,N,V,1/2,bad,hQ,hd,hp,hq,hω,hN,?_,?_,?_,by norm_num,by norm_num,?_⟩
  · filter_upwards [hg] with v hv
    exact ⟨S v,by simp [V,hv],hv.2.1,hv.2.2.1⟩
  · intro v
    by_cases hv : good v
    · simpa only [V,if_pos hv] using hv.2.1
    · simp [V,hv]
  · intro v hv
    exact if_neg (fun h => hv h.1)
  · intro v hv hb
    have hx : good v := by
      by_contra hnot
      exact hb (Finset.mem_image.mpr ⟨⟨v,hv⟩,(eventually_cofinite.mp hg).mem_toFinset.mpr hnot,rfl⟩)
    rw [show V v = S v from if_pos hx]
    exact hx.2.2.2 bad

end Family

variable {K T : Type} [Field K] [NumberField K] [Fintype T]
    {Y : NilPlace K T → Type*} {O : NilPlace K T → Type}
    [∀ v, Group (O v)] [∀ v, TopologicalSpace (O v)] [∀ v, MeasurableSpace (O v)]
    {y : D → (∀ v, Y v)} {L : NilPlace K T → Set (X → X)}
    {η : ∀ v, O v → Y v} {μ : ∀ v, Measure (O v)}
    {N J : NilPlace K T → ℝ} {S : ∀ v, Set (O v)}

/-- For places with residue cardinality a rational prime splitting
completely in E, no prime-density estimate remains as an input. -/
theorem big_split_of_sharp_primes (E : Type) [Field E] [NumberField E] [Algebra K E]
    [IsGalois ℚ E] (hd : 1 ≤ d) (hm : 0 < m)
    (hω : (fun v : nilOverPrimes K T (nilSplitPrimes E) => (μ v).real univ - 1) =O[cofinite]
      (fun v : nilOverPrimes K T (nilSplitPrimes E) => (nilNorm v.val)⁻¹))
    (hN : (fun v : nilOverPrimes K T (nilSplitPrimes E) => N v - nilNorm v.val ^ (d - 1))
      =O[cofinite] (fun v : nilOverPrimes K T (nilSplitPrimes E) =>
        nilNorm v.val ^ (d - 1) * Real.sqrt (nilNorm v.val)⁻¹))
    (hJ : (fun v : nilOverPrimes K T (nilSplitPrimes E) => J v) =O[cofinite]
      (fun v : nilOverPrimes K T (nilSplitPrimes E) => nilNorm v.val ^ (d - 1) / nilNorm v.val))
    (hl : ∀ᶠ v : nilOverPrimes K T (nilSplitPrimes E) in cofinite, ∀ A C : ℝ,
      2 ≤ nilNorm v.val → 4 * (2*C + 2*m) ≤ nilNorm v.val →
      0 < m → 0 < nilNorm v.val ^ (d - 1) → (2*A)^2 ≤ nilNorm v.val →
      |N v - nilNorm v.val ^ (d - 1)| ≤ A * nilNorm v.val ^ (d - 1) * Real.sqrt (nilNorm v.val)⁻¹ →
      0 ≤ C → J v ≤ C * nilNorm v.val ^ (d - 1) / nilNorm v.val →
      MeasurableSet (S v) ∧
      (μ v).real (S v) = N v * (nilNorm v.val - 1) / nilNorm v.val ^ (d + 1) ∧
      ∀ bad, NilTubeAt dg π x y H R χ L bad (1 / 2) v (η v) (S v)) :
    NilSplitTubes dg π x y H R χ L μ η :=
  big_split_of_sharp_family (P := nilOverPrimes K T (nilSplitPrimes E))
    (q := nilNorm) (N := N) (J := J) (S := S) (galois_split_reciprocals E) hd hm
    (nil_place_of_norm (Eventually.of_forall (nil_norm_place_split K E)))
    (nil_norm_tendsto _) hω hN hJ hl

end Manin
