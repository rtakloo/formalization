import Manin.UnitaryExhaust
import Manin.UnitaryStrata

/-! A21. The idèles invisible on the retained coordinates form a compact
subgroup. Finite cylinders are open in the idèle topology. -/

namespace Manin

open NumberField IsDedekindDomain Filter Topology
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

private theorem kernel_mul_inv (x : NarrowIdele K) (v : HeightOneSpectrum (𝓞 K)) :
    x.val.2 v * x.inv.2 v = 1 :=
  congrArg (fun a : AdeleRing (𝓞 K) K => a.2 v) x.val_inv

noncomputable def unitaryKernel (D : Finset (HeightOneSpectrum (𝓞 K))) : Subgroup (NarrowIdele K) where
  carrier := {x | x.val.1 = 1 ∧ (∀ v, Valued.v (x.val.2 v) = 1) ∧ ∀ v ∈ D, x.val.2 v = 1}
  one_mem' := ⟨rfl, fun _ => map_one _, fun _ _ => rfl⟩
  mul_mem' := by
    intro x y hx hy
    refine ⟨?_, fun v => ?_, fun v hv => ?_⟩
    · change x.val.1 * y.val.1 = 1
      rw [hx.1, hy.1, one_mul]
    · change Valued.v (x.val.2 v * y.val.2 v) = 1
      rw [map_mul, hx.2.1 v, hy.2.1 v, one_mul]
    · change x.val.2 v * y.val.2 v = 1
      rw [hx.2.2 v hv, hy.2.2 v hv, one_mul]
  inv_mem' := by
    intro x hx
    refine ⟨?_, fun v => ?_, fun v hv => ?_⟩
    · have h : x.val.1 * x.inv.1 = 1 :=
        congrArg (fun a : AdeleRing (𝓞 K) K => a.1) x.val_inv
      rw [hx.1, one_mul] at h
      exact h
    · have h := congrArg (fun z : v.adicCompletion K => Valued.v z) (kernel_mul_inv x v)
      dsimp only at h
      rw [map_mul, hx.2.1 v, one_mul, map_one] at h
      exact h
    · have h := kernel_mul_inv x v
      rw [hx.2.2 v hv, one_mul] at h
      exact h

private abbrev KernelUnits (v : HeightOneSpectrum (𝓞 K)) :=
  {u : (v.adicCompletion K)ˣ // Valued.v u.val = 1}

private theorem kernel_local_compact (v : HeightOneSpectrum (𝓞 K))
    (h : IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K))) :
    CompactSpace (KernelUnits v) := by
  let U : Set (v.adicCompletion K)ˣ := {x | Valued.v x.val = 1}
  change CompactSpace ↥U
  rw [← isCompact_iff_compactSpace, Units.isEmbedding_val₀.isCompact_iff]
  have he : Units.val '' U = (v.adicCompletionIntegers K : Set (v.adicCompletion K)) \
      {x | Valued.v x < 1} := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      change Valued.v u.val = 1 at hu
      exact ⟨hu.le, not_lt_of_ge hu.ge⟩
    · rintro ⟨hx, hn⟩
      have he : Valued.v x = 1 := le_antisymm hx (le_of_not_gt hn)
      have hz : x ≠ 0 := by
        intro e
        rw [e, map_zero] at he
        exact zero_ne_one he
      exact ⟨Units.mk0 x hz, he, rfl⟩
  rw [he]
  exact h.diff (Valued.isOpen_ball _ _)

private abbrev KernelFamily (K : Type) [Field K] [NumberField K] :=
  ∀ v : HeightOneSpectrum (𝓞 K), KernelUnits v

variable (D : Finset (HeightOneSpectrum (𝓞 K)))

private noncomputable def kernelValue (f : KernelFamily K) (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletion K)ˣ :=
  if v ∈ D then 1 else (f v).val

private theorem kernel_value_one (f : KernelFamily K) (v : HeightOneSpectrum (𝓞 K)) :
    Valued.v (kernelValue D f v).val = 1 := by
  unfold kernelValue
  split
  · exact map_one _
  · exact (f v).property

private theorem kernel_inv_one (f : KernelFamily K) (v : HeightOneSpectrum (𝓞 K)) :
    Valued.v (kernelValue D f v).inv = 1 := by
  have h := congrArg (fun z : v.adicCompletion K => Valued.v z) (kernelValue D f v).val_inv
  dsimp only at h
  rw [map_mul, kernel_value_one, one_mul, map_one] at h
  exact h

private noncomputable def kernelAdele (g : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K)
    (hg : ∀ v, Valued.v (g v) = 1) : AdeleRing (𝓞 K) K :=
  (1, RestrictedProduct.structureMap (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
    (fun v => v.adicCompletionIntegers K) cofinite (fun v => ⟨g v, (hg v).le⟩))

private theorem kernel_adele_continuous
    (g : KernelFamily K → ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K)
    (hg : ∀ f v, Valued.v (g f v) = 1) (hc : ∀ v, Continuous (fun f => g f v)) :
    Continuous (fun f => kernelAdele (g f) (hg f)) := by
  refine continuous_const.prodMk (RestrictedProduct.isEmbedding_structureMap.continuous.comp ?_)
  exact continuous_pi fun v => (hc v).subtype_mk _

private noncomputable def kernelIdele (f : KernelFamily K) : NarrowIdele K where
  val := kernelAdele (fun v => (kernelValue D f v).val) (kernel_value_one D f)
  inv := kernelAdele (fun v => (kernelValue D f v).inv) (kernel_inv_one D f)
  val_inv := by
    apply Prod.ext
    · exact one_mul _
    apply FiniteAdeleRing.ext K
    intro v
    exact (kernelValue D f v).val_inv
  inv_val := by
    apply Prod.ext
    · exact one_mul _
    apply FiniteAdeleRing.ext K
    intro v
    exact (kernelValue D f v).inv_val

private theorem kernel_idele_continuous : Continuous (kernelIdele D) := by
  have hc (v : HeightOneSpectrum (𝓞 K)) : Continuous (fun f => kernelValue D f v) := by
    by_cases hv : v ∈ D
    · simp only [kernelValue, if_pos hv]
      exact continuous_const
    · simp only [kernelValue, if_neg hv]
      exact continuous_subtype_val.comp (continuous_apply v)
  apply Units.continuous_iff.mpr
  exact ⟨kernel_adele_continuous (fun f v => (kernelValue D f v).val)
      (kernel_value_one D) (fun v => Units.continuous_val.comp (hc v)),
    kernel_adele_continuous (fun f v => (kernelValue D f v).inv)
      (kernel_inv_one D) (fun v => Units.continuous_coe_inv.comp (hc v))⟩

theorem unitaryKernel_compact
    (hl : ∀ v : HeightOneSpectrum (𝓞 K),
      IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K))) :
    CompactSpace ↥(unitaryKernel D) := by
  letI : ∀ v : HeightOneSpectrum (𝓞 K), CompactSpace (KernelUnits v) :=
    fun v => kernel_local_compact v (hl v)
  have he : Set.range (kernelIdele D) = (unitaryKernel D : Set (NarrowIdele K)) := by
    ext x
    constructor
    · rintro ⟨f, rfl⟩
      refine ⟨rfl, kernel_value_one D f, fun v hv => ?_⟩
      change (kernelValue D f v).val = 1
      rw [kernelValue, if_pos hv]
      rfl
    · intro hx
      let f : KernelFamily K := fun v =>
        ⟨⟨x.val.2 v, x.inv.2 v, kernel_mul_inv x v,
          (mul_comm _ _).trans (kernel_mul_inv x v)⟩, hx.2.1 v⟩
      refine ⟨f, Units.ext (Prod.ext hx.1.symm ?_)⟩
      apply FiniteAdeleRing.ext K
      intro v
      change (kernelValue D f v).val = x.val.2 v
      by_cases hv : v ∈ D
      · rw [kernelValue, if_pos hv]
        exact (hx.2.2 v hv).symm
      · rw [kernelValue, if_neg hv]
  have h := isCompact_range (kernel_idele_continuous D)
  rw [he] at h
  exact isCompact_iff_compactSpace.mp h

private theorem kernel_integral_near_one (K : Type) [Field K] [NumberField K] :
    ∀ᶠ x : NarrowIdele K in 𝓝 1, ∀ v, Valued.v (x.val.2 v) = 1 := by
  let U : Set (FiniteAdeleRing (𝓞 K) K) := {a | ∀ v, a v ∈ v.adicCompletionIntegers K}
  have ho : IsOpen U :=
    RestrictedProduct.isOpen_forall_mem
      (R := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
      (A := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletionIntegers K)
      (fun _ => Valued.valuationSubring_isOpen _)
  have h : (1 : FiniteAdeleRing (𝓞 K) K) ∈ U := fun _ => one_mem _
  have hf : Continuous (fun x : NarrowIdele K => x.val.2) := Units.continuous_val.snd
  have hi : Continuous (fun x : NarrowIdele K => x.inv.2) := Units.continuous_coe_inv.snd
  filter_upwards [(ho.preimage hf).mem_nhds (x := 1) h,
    (ho.preimage hi).mem_nhds (x := 1) h] with x hx hy
  intro v
  have hinv : Valued.v (x.inv.2 v) ≤ 1 := hy v
  refine le_antisymm (hx v) ?_
  calc
    1 = Valued.v (x.val.2 v) * Valued.v (x.inv.2 v) := by
      rw [← map_mul, kernel_mul_inv, map_one]
    _ ≤ Valued.v (x.val.2 v) * 1 := mul_le_mul_left' hinv _
    _ = Valued.v (x.val.2 v) := mul_one _

theorem unitaryCylinder_open {q : (Ideal (𝓞 K))⁰} (S : Finset (PrimeAway q)) :
    IsOpen (unitaryCylinder S) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have ht : Tendsto (fun y => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
    simpa only [inv_mul_cancel] using (continuous_const.mul continuous_id :
      Continuous (fun y => x⁻¹ * y)).tendsto x
  filter_upwards [ht.eventually (kernel_integral_near_one K)] with y hy
  intro P hp
  rw [← mul_inv_cancel_left x y]
  change Valued.v (x.val.2 (narrowPlace P) * (x⁻¹ * y).val.2 (narrowPlace P)) = 1
  rw [map_mul, hx P hp, hy _, one_mul]

end Manin
