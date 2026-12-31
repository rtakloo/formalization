import Manin.UnitaryParameters
import Manin.UnitaryGlobal
import Mathlib.Algebra.BigOperators.Pi

/-! A15. Split the archimedean part of an idèle into real and complex
units and evaluate its character one place at a time. -/

namespace Manin

open NumberField InfinitePlace InfinitePlace.Completion IsDedekindDomain
open scoped Classical

/-- A character on a finite product is the product of its restrictions to
the coordinate subgroups. Each restriction inherits continuity and modulus one. -/
private theorem product_parameters {ι G A B : Type} [Fintype ι] [CommMonoid G]
    [TopologicalSpace G] (p : A → B → G → ℂ)
    (classify : ∀ ψ : G →* ℂ, Continuous ψ → (∀ x, ‖ψ x‖ = 1) →
      ∃ a b, ∀ x, ψ x = p a b x)
    (χ : (ι → G) →* ℂ) (hc : Continuous χ) (hn : ∀ x, ‖χ x‖ = 1) :
    ∃ (a : ι → A) (b : ι → B), ∀ x, χ x = ∏ i, p (a i) (b i) (x i) := by
  let f (i : ι) : G →* ℂ := χ.comp (MonoidHom.mulSingle (fun _ : ι => G) i)
  have H (i : ι) : ∃ a b, ∀ x, f i x = p a b x :=
    classify (f i) (hc.comp (continuous_mulSingle (π := fun _ : ι => G) i)) (fun _ => hn _)
  choose a b hab using H
  refine ⟨a, b, fun x => ?_⟩
  calc
    χ x = χ (∏ i, Pi.mulSingle i (x i)) := congrArg χ (Finset.univ_prod_mulSingle x).symm
    _ = _ := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun i _ => hab i (x i)

variable {K : Type} [Field K] [NumberField K]

private abbrev RealUnits (K : Type) [Field K] [NumberField K] :=
  {v : InfinitePlace K // IsReal v} → ℝˣ

private abbrev ComplexUnits (K : Type) [Field K] [NumberField K] :=
  {v : InfinitePlace K // IsComplex v} → ℂˣ

private noncomputable def mixedVal (K : Type) [Field K] [NumberField K] :
    (RealUnits K × ComplexUnits K) →* mixedEmbedding.mixedSpace K where
  toFun y := (fun v => (y.1 v).val, fun v => (y.2 v).val)
  map_one' := rfl
  map_mul' _ _ := rfl

private noncomputable def archComponents (K : Type) [Field K] [NumberField K] :
    (RealUnits K × ComplexUnits K) →* NarrowIdele K :=
  MonoidHom.toHomUnits
    { toFun := fun y => ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (mixedVal K y), 1)
      map_one' := by rw [map_one, map_one]; rfl
      map_mul' := fun x y => by rw [map_mul, map_mul]; exact Prod.ext rfl (one_mul 1).symm }

private theorem continuous_mixed_symm (K : Type) [Field K] [NumberField K] :
    Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm := by
  let f := (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
  have he (y : mixedEmbedding.mixedSpace K) :
      InfiniteAdeleRing.ringEquiv_mixedSpace K (f y) = y :=
    (InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply y
  change Continuous (fun y => (f y : (v : InfinitePlace K) → v.Completion))
  apply continuous_pi
  intro v
  by_cases hv : IsReal v
  · apply (isometry_extensionEmbedding_of_isReal hv).comp_continuous_iff.mp
    have h (y : mixedEmbedding.mixedSpace K) :
        extensionEmbeddingOfIsReal hv (f y v) = y.1 ⟨v, hv⟩ :=
      congrFun (congrArg Prod.fst (he y)) ⟨v, hv⟩
    simp only [Function.comp_def, h]
    exact (continuous_apply (π := fun _ : {w : InfinitePlace K // IsReal w} => ℝ)
      ⟨v, hv⟩).comp continuous_fst
  · apply (isometry_extensionEmbedding v).comp_continuous_iff.mp
    have h (y : mixedEmbedding.mixedSpace K) : extensionEmbedding v (f y v) =
        y.2 ⟨v, not_isReal_iff_isComplex.mp hv⟩ :=
      congrFun (congrArg Prod.snd (he y)) ⟨v, not_isReal_iff_isComplex.mp hv⟩
    simp only [Function.comp_def, h]
    exact (continuous_apply (π := fun _ : {w : InfinitePlace K // IsComplex w} => ℂ)
      ⟨v, not_isReal_iff_isComplex.mp hv⟩).comp continuous_snd

private theorem archComponents_continuous (K : Type) [Field K] [NumberField K] :
    Continuous (archComponents K) := by
  have hm : Continuous (mixedVal K) := by
    change Continuous (fun y : RealUnits K × ComplexUnits K =>
      (fun v => (y.1 v).val, fun v => (y.2 v).val))
    refine Continuous.prodMk (continuous_pi fun v => ?_) (continuous_pi fun v => ?_)
    · exact Units.continuous_val.comp ((continuous_apply
        (π := fun _ : {w : InfinitePlace K // IsReal w} => ℝˣ) v).comp continuous_fst)
    · exact Units.continuous_val.comp ((continuous_apply
        (π := fun _ : {w : InfinitePlace K // IsComplex w} => ℂˣ) v).comp continuous_snd)
  have ha : Continuous (fun y => (archComponents K y).val) :=
    ((continuous_mixed_symm K).comp hm).prodMk (continuous_const (y := (1 : FiniteAdeleRing (𝓞 K) K)))
  exact Units.continuous_iff.mpr ⟨ha, ha.comp continuous_inv⟩

private theorem archComponents_surjective (x : NarrowIdele K) (hx : x.val.2 = 1) :
    ∃ y : RealUnits K × ComplexUnits K, archComponents K y = x := by
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
  have h : e x.val.1 * e x.inv.1 = 1 := by
    have he : x.val.1 * x.inv.1 = 1 :=
      congrArg (fun z : AdeleRing (𝓞 K) K => z.1) x.val_inv
    rw [← map_mul, he, map_one]
  have hr (v : {v : InfinitePlace K // IsReal v}) :
      (e x.val.1).1 v * (e x.inv.1).1 v = 1 := congrFun (congrArg Prod.fst h) v
  have hc (v : {v : InfinitePlace K // IsComplex v}) :
      (e x.val.1).2 v * (e x.inv.1).2 v = 1 := congrFun (congrArg Prod.snd h) v
  let y : RealUnits K × ComplexUnits K :=
    (fun v => ⟨_, _, hr v, (mul_comm _ _).trans (hr v)⟩,
     fun v => ⟨_, _, hc v, (mul_comm _ _).trans (hc v)⟩)
  refine ⟨y, Units.ext (Prod.ext ?_ hx.symm)⟩
  change e.symm (e x.val.1) = x.val.1
  exact e.symm_apply_apply _

/-- Existence of all archimedean parameters, with one common identity on
the entire subgroup of idèles whose finite part is the identity. -/
theorem unitary_matches_exists (χ : NarrowIdele K →* ℂ)
    (hc : Continuous χ) (hn : ∀ x, ‖χ x‖ = 1) :
    ∃ d : UnitaryArchData K, UnitaryMatches χ d := by
  let ψ := χ.comp (archComponents K)
  have hp : Continuous ψ := hc.comp (archComponents_continuous K)
  let r := ψ.comp (MonoidHom.inl (RealUnits K) (ComplexUnits K))
  let c := ψ.comp (MonoidHom.inr (RealUnits K) (ComplexUnits K))
  have hr : Continuous r := hp.comp (continuous_id.prodMk continuous_const)
  have hc' : Continuous c := hp.comp (continuous_const.prodMk continuous_id)
  obtain ⟨δ, t, hreal⟩ := product_parameters
    (fun (d : Bool) (u : ℝ) (x : ℝˣ) => (Real.sign (x : ℝ) : ℂ) ^ d.toNat *
      ((|(x : ℝ)| : ℝ) : ℂ) ^ (Complex.I * u))
    unitary_real_parameter r hr (fun _ => hn _)
  obtain ⟨m, b, hcomplex⟩ := product_parameters
    (fun (k : ℤ) (u : ℝ) (x : ℂˣ) => ((x : ℂ) / (‖(x : ℂ)‖ : ℂ)) ^ k *
      ((‖(x : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (Complex.I * u))
    unitary_complex_parameter c hc' (fun _ => hn _)
  refine ⟨⟨δ, t, m, b⟩, ?_⟩
  intro x hx
  obtain ⟨y, rfl⟩ := archComponents_surjective x hx
  have he : InfiniteAdeleRing.ringEquiv_mixedSpace K (archComponents K y).val.1 = mixedVal K y :=
    (InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply _
  rw [he]
  have hprod : ψ y = r y.1 * c y.2 := by
    change ψ y = ψ (y.1, 1) * ψ (1, y.2)
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  exact hprod.trans (congrArg₂ (· * ·) (hreal y.1) (hcomplex y.2))

end Manin
