import HilbertHarmonicArchAdmission

/-! §22, lines 5026–5039. Transport actual holomorphic admission
and the local classes under a quadratic idèle class character. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right
  trace_product_haar adelicMeas adelicBorel localMeas localBorel localProper hHaar mixedUnitBorel
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
  (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "P" => FinitePlace F
local notation "Y" => AdeleRing (𝓞 F) F
local notation "μ" => finitePGLHaar F

theorem harmonic_totally_real_classes {ι : Type}
    (Q : ι → Submodule ℂ H) (ξ : Measure Y) (C : Set Y)
    (spec : HarmonicSpectrum (traceRight μ ν) (harmonicCuspSpace μ ν ξ C) Q)
    (χ : mellinClass F →* ℂˣ) (hs : ∀ u, χ u ^ 2 = 1)
    (E : Finset P) (n : P → ℕ) (hn : ∀ v ∉ E, n v = 0)
    (fc : ∀ y : Yˣ, adjointRayIdele n y → χ (y : mellinClass F) = 1)
    {τ : ∀ v : P, fieldAt v → ℂ} {d : P → ℕ}
    (M : ∀ v, TracePlace v (τ v) (d v))
    (A : ∀ v, MixedFamily v (M v)) (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (irr : ∀ v i, harmonicHilbertIrred (M v).D i)
    (V : ∀ v i, (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X (t v i))
    (inter : ∀ v a (m : InvertibleAt v) (y : Yˣ),
      (∀ j, 0 < (mellinRealUnit j y).val) → (mellinFiniteUnit v y).val = m.val.det →
      (∀ j : P, j ≠ v → mellinFiniteUnit j y = 1) →
      ∀ z, (M v).D.ρ (t v a) ((M v).H.e (projAt v m)) (V v a z) =
        (χ (y : mellinClass F)).val • V v a ((M v).D.ρ a ((M v).H.e (projAt v m)) z))
    (x : ∀ v, ι → (M v).D.Ω) (k : ℕ → InfinitePlace F → ℕ)
    (slices : ∀ v i n, harmonicArchAdmission ν (Q i) (k n) →
      harmonicHasSlice v (M v) μ ν (Q i) (x v i))
    (sep : ∀ v i b, ∀ T : (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X b,
      (∀ g z, (M v).D.ρ b g (T z) = T ((M v).D.ρ i g z)) → i = b) :
    let adm := fun n i => harmonicArchAdmission ν (Q i) (k n)
    let L := fun v i => (A v).label (x v i)
    let T := fun v i => (A v).label (t v (x v i))
    ∃ (tw : ι → ι) (f : TraceQuotient F → ℂ) (U : H ≃ₗᵢ[ℂ] H)
      (ψ : ∀ v : P, fieldAt v →*₀ ℂ),
      Continuous f ∧ Function.Involutive tw ∧ Function.Involutive U ∧
      (∀ i z, U z ∈ Q (tw i) ↔ z ∈ Q i) ∧
      (∀ z, ∀ᵐ y ∂traceVolume μ ν, U z y = f y * z y) ∧
      (∀ y : Yˣ, f (leftProjection (diagonalPGL F).range (mellinRepresentative y)) =
        (χ (y : mellinClass F)).val) ∧
      (∀ (v : P) (y : Yˣ), (∀ j, 0 < (mellinRealUnit j y).val) →
        (∀ j : P, j ≠ v → mellinFiniteUnit j y = 1) →
        ψ v (mellinFiniteUnit v y).val = (χ (y : mellinClass F)).val) ∧
      (∀ v ∉ E, ∀ z, ‖z‖ = 1 → ψ v z = 1) ∧
      (∀ v m z, traceRight μ ν (harmonicInsert v m) (U z) =
        ψ v m.val.det • U (traceRight μ ν (harmonicInsert v m) z)) ∧
      (∀ v, (∀ z ≠ 0, ψ v z ^ 2 = 1) ∧
        ∀ i m z, (M v).D.ρ (t v i) ((M v).H.e (projAt v m)) (V v i z) =
          ψ v m.val.det • V v i ((M v).D.ρ i ((M v).H.e (projAt v m)) z)) ∧
      (∀ r i, adm r i → ∀ v, x v (tw i) = t v (x v i)) ∧
      (∀ n i, adm n i ↔ adm n (tw i)) ∧
      (∀ n i, adm n i → ∀ v, L v (tw i) = T v i) ∧
      (∀ r i, adm r i → ∀ v ∉ E, (L v (tw i)).1 = (L v i).1 ∧
        (labelSign (L v (tw i)).2 : ℂ) = ψ v (A v).family.a ^ (L v i).1 *
          (labelSign (L v i).2 : ℂ)) := by
  intro adm L T
  obtain ⟨Ξ,ψ,hc,sq,hΓ,hdiag,hdet,hsψ,hu,he⟩ :=
    harmonic_determinant_character χ hs E n hn fc
  obtain ⟨f,U,hf,hl,iu,mul,tr,_⟩ := harmonic_automorphic_twist (diagonalPGL F).range
    ((μ).prod (Measure.pi ν)) Ξ hc sq hΓ
  obtain ⟨tw,inv,mem,_⟩ := harmonic_summand_involution μ ν ξ C Q spec Ξ sq f hf hl U iu mul tr
  have forward (n i) : adm n i → adm n (tw i) :=
    harmonic_admission_transfer ν Ξ sq U tr (Q i) (Q (tw i)) (fun z => (mem i z).mpr) (k n)
  have hw (n i) : adm n i ↔ adm n (tw i) :=
    ⟨forward n i,fun h => by simpa only [inv i] using forward n (tw i) h⟩
  have act (v) (m : InvertibleAt v) (z) :
      traceRight μ ν (harmonicInsert v m) (U z) =
        ψ v m.val.det • U (traceRight μ ν (harmonicInsert v m) z) := by
    rw [← hdet]
    exact tr _ _
  have localact (v : P) : (∀ z ≠ 0, ψ v z ^ 2 = 1) ∧
      ∀ i m z, (M v).D.ρ (t v i) ((M v).H.e (projAt v m)) (V v i z) =
        ψ v m.val.det • V v i ((M v).D.ρ i ((M v).H.e (projAt v m)) z) := by
    refine ⟨hsψ v,?_⟩
    intro a m z
    obtain ⟨y,hy,ey,ho⟩ := adjoint_local_idele v (Units.mk0 _ m.property)
    have hpos : ∀ j, 0 < (mellinRealUnit j y).val := by simp [hy]
    have e : (mellinFiniteUnit v y).val = m.val.det := by rw [ey]; rfl
    have h := he v y hpos ho
    rw [e] at h
    rw [h]
    exact inter v a m y hpos e ho z
  have classes (r i) (hi : adm r i) (v) :
      x v (tw i) = t v (x v i) := by
    obtain ⟨Z,hZ⟩ := harmonic_action_project v (M v) (A v) μ ν _ Q spec i (tw i)
      (x v i) (x v (tw i)) (irr v _) (irr v _) (slices v i r hi)
      (slices v _ r ((hw r i).mp hi)) U (fun z => (mem i z).mpr)
      (fun m => ψ v m.val.det) (fun m => (localact v).1 _ m.prop) (act v)
    apply sep v _ _ (Z.symm.trans (V v (x v i)))
    intro g z
    obtain ⟨m,rfl⟩ := harmonic_action_surj v (M v) g
    obtain ⟨y,rfl⟩ := Z.surjective z
    rw [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply,
      (localact v).2,hZ,map_smul,LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply]
  refine ⟨tw,f,U,ψ,hf,inv,iu,mem,mul,fun y => (hl _).trans (hdiag y),he,hu,act,localact,
    classes,hw,fun n i hi v => congrArg (A v).label (classes n i hi v),?_⟩
  intro n i hi v hd
  unfold L
  rw [classes n i hi v]
  exact harmonic_unramified_profile v (M v) (A v) _ _ (ψ v) (hsψ v) (hu v hd)
    (harmonic_local_twist_witness v (M v) (A v) _ _ (ψ v)
      (V v (x v i)) ((localact v).2 (x v i)))

end QuadraticTwists.Hilbert.Hecke
