import HilbertHarmonicRationalAction
import HilbertHarmonicRayFibers
import HilbertHarmonicCartanOccurrence
import HilbertHarmonicSmoothIrreducible
import HilbertHarmonicTwistEuler

/-! §29, lines 6845–6855. A twist between two spherical classes
is trivial on local units, by cyclicity and Cartan reduction. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Classical InnerProductSpace
attribute [local instance] localMeas localBorel localProper hHaar
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 300000

theorem harmonic_cyclic_pair (D : TestDual) (j : D.Ω) (irr : harmonicHilbertIrred D j)
    (x y : D.X j) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g, ⟪x,D.ρ j g y⟫_ℂ ≠ 0 := by
  by_contra! h
  have le : Submodule.span ℂ (Set.range (fun g => D.ρ j g y)) ≤
      LinearMap.ker (innerSL ℂ x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact h g
  have full := Submodule.topologicalClosure_minimal _ le (ContinuousLinearMap.isClosed_ker (innerSL ℂ x))
  rw [harmonic_local_cyclic D j irr y hy] at full
  exact inner_self_ne_zero.mpr hx (show ⟪x,x⟫_ℂ = 0 from full (Submodule.mem_top (x:=x)))

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "Y" => (AdeleRing (𝓞 F) F)ˣ
local notation "P" => FinitePlace F

theorem harmonic_witness_unramified (w : P)
    {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d) (A : MixedFamily w L)
    (i j : L.D.Ω) (hi : (A.label i).1 = 0) (hj : (A.label j).1 = 0)
    (irr : harmonicHilbertIrred L.D j) (χ : mellinClass F →* ℂˣ)
    (U : L.D.X i ≃ₗᵢ[ℂ] L.D.X j)
    (tw : ∀ (m : InvertibleAt w) (y : Y), (∀ v, 0 < (mellinRealUnit v y).val) →
      (mellinFiniteUnit w y).val = m.val.det → (∀ v ≠ w, mellinFiniteUnit v y = 1) →
      ∀ z, L.D.ρ j (L.H.e (projAt w m)) (U z) =
        (χ (y:mellinClass F)).val • U (L.D.ρ i (L.H.e (projAt w m)) z))
    (y : Y) (pos : ∀ v, 0 < (mellinRealUnit v y).val)
    (unit : ‖(mellinFiniteUnit w y).val‖ = 1) (off : ∀ v ≠ w, mellinFiniteUnit v y = 1) :
    χ (y : mellinClass F) = 1 := by
  let a := oldVector (A.family.table i).table 0
  let b := oldVector (A.family.table j).table 0
  obtain ⟨ha,fa,_⟩ := harmonic_new_line w L A i 0 hi
  obtain ⟨hb,fb,_⟩ := harmonic_new_line w L A j 0 hj
  let R := fun g => L.D.ρ j (originalEquiv w L g)
  have rep (g h) (x : L.D.X j) : R (g*h) x = R g (R h x) := by
    simp only [R,map_mul,L.D.rep]
  have ui (g) (x z : L.D.X j) : ⟪R g x,R g z⟫_ℂ = ⟪x,z⟫_ℂ :=
    ambient_unitary w L.D L.ψ L.P L.h L.H j _ x z
  obtain ⟨g,hg⟩ := harmonic_cyclic_pair L.D j irr (U a) b
    (fun h => ha (U.injective (h.trans (map_zero _).symm))) hb
  obtain ⟨g,rfl⟩ := (originalEquiv w L).surjective g
  obtain ⟨l,hl,r,hr,z,hz⟩ := harmonic_cartan w g
  have fix (k) (hk : k ∈ unitAt w) : R k b = b := by
    rw [← level_zero_unit,Set.mem_preimage] at hk
    obtain ⟨m,hm,he⟩ := hk
    change L.D.ρ j (L.H.e ((pglAtHomeo w).symm k)) b = b
    rw [← he]
    exact fb _ ((A.family.member 0 _).mpr ⟨m,hm,rfl⟩)
  have scalar : ∃ c : ℂ, R l (U a) = c • U a := by
    rw [← level_zero_unit,Set.mem_preimage] at hl
    obtain ⟨m,hm,he⟩ := hl
    obtain ⟨x,hx,hw,ho⟩ := adjoint_local_idele w (Units.mk0 _ m.prop)
    refine ⟨(χ (x:mellinClass F)).val,?_⟩
    change L.D.ρ j (L.H.e ((pglAtHomeo w).symm l)) (U a) = _
    rw [← he,tw m x (by simp [hx]) (congrArg Units.val hw) ho a]
    exact congrArg (fun t => (χ (x:mellinClass F)).val • U t)
      (fa _ ((A.family.member 0 _).mpr ⟨m,hm,rfl⟩))
  let Z := localClass (mellinUnit z)
  have nz : ⟪U a,R Z b⟫_ℂ ≠ 0 := by
    obtain ⟨c,hc⟩ := scalar
    have eq : R Z b = R l (R g b) := by
      change l * g * r = Z at hz
      rw [← hz,rep,fix r hr,rep]
    intro h
    apply hg
    change ⟪U a,R g b⟫_ℂ = 0
    rw [← ui l,hc,← eq,inner_smul_left,h,mul_zero]
  let u := mellinFiniteUnit w y
  let m : InvertibleAt w := ⟨(mellinUnit u).val,by simp [mellinUnit,detUnit_val,Matrix.det_fin_two]⟩
  have hm : m.val.det = u.val := by simp [m,mellinUnit,detUnit_val,Matrix.det_fin_two]
  have hm₀ : levelRep w 0 m := by
    have hu : ‖u.val‖ = 1 := unit
    simp [levelRep,m,mellinUnit,detUnit_val,Matrix.det_fin_two,hu]
  let k := localClass (mellinUnit u)
  have ev : originalEquiv w L k = L.H.e (projAt w m) := by
    change L.H.e ((pglAtHomeo w).symm (pglAtHomeo w (projAt w m))) = _
    rw [Homeomorph.symm_apply_apply]
  have comm : k * Z = Z * k := by
    unfold k Z
    rw [← map_mul,← map_mul,← mellinUnit_mul,← mellinUnit_mul,mul_comm]
  have fixed : R k (R Z b) = R Z b := by
    rw [← rep,comm,rep]
    apply congrArg (R Z)
    unfold R
    rw [ev]
    exact fb _ ((A.family.member 0 _).mpr ⟨m,hm₀,rfl⟩)
  have eig : R k (U a) = (χ (y:mellinClass F)).val • U a := by
    unfold R
    rw [ev,tw m y pos hm.symm off a]
    exact congrArg (fun t => (χ (y:mellinClass F)).val • U t)
      (fa _ ((A.family.member 0 _).mpr ⟨m,hm₀,rfl⟩))
  have eq := ui k (R Z b) (U a)
  rw [fixed,eig,inner_smul_right] at eq
  have ne : ⟪R Z b,U a⟫_ℂ ≠ 0 := fun h => nz (inner_eq_zero_symm.mp h)
  exact Units.ext (mul_right_cancel₀ ne (eq.trans (one_mul _).symm))

/-- Two inputs for the ray fiber bound. Multiplicity one is used
only after canceling the common twisting scalar at every place. -/
theorem harmonic_witness_fibers {ι : Type} (Ω : Finset ι) (E : Finset P)
    {τ : ∀ v : P, fieldAt v → ℂ} {d : P → ℕ}
    (M : ∀ v, TracePlace v (τ v) (d v)) (A : ∀ v, MixedFamily v (M v))
    (x : ∀ v, ι → (M v).D.Ω)
    (level : ∀ i ∈ Ω, ∀ v ∉ E, ((A v).label (x v i)).1 = 0)
    (irr : ∀ v ∉ E, ∀ j ∈ Ω, harmonicHilbertIrred (M v).D (x v j))
    (sep : ∀ v a b, ∀ T : (M v).D.X a ≃ₗᵢ[ℂ] (M v).D.X b,
      (∀ g z, (M v).D.ρ b g (T z) = T ((M v).D.ρ a g z)) → a = b)
    (mult : ∀ j ∈ Ω, ∀ k ∈ Ω, (∀ v, x v j = x v k) → j = k)
    (twisted : (mellinClass F →* ℂˣ) → ι → ι → Prop)
    (act : ∀ χ i j, twisted χ i j → j ∈ Ω → ∀ v,
      ∃ U : (M v).D.X (x v i) ≃ₗᵢ[ℂ] (M v).D.X (x v j),
        ∀ (m : InvertibleAt v) (y : Y), (∀ l, 0 < (mellinRealUnit l y).val) →
          (mellinFiniteUnit v y).val = m.val.det → (∀ l ≠ v, mellinFiniteUnit l y = 1) →
          ∀ z, (M v).D.ρ (x v j) ((M v).H.e (projAt v m)) (U z) =
            (χ (y:mellinClass F)).val • U ((M v).D.ρ (x v i) ((M v).H.e (projAt v m)) z)) :
    (∀ χ i, ∀ j ∈ Ω, ∀ k ∈ Ω, twisted χ i j → twisted χ i k → j = k) ∧
    (∀ χ i j, i ∈ Ω → j ∈ Ω → twisted χ i j →
      ∀ w ∉ E, ∀ y : Y, (∀ v, 0 < (mellinRealUnit v y).val) →
        ‖(mellinFiniteUnit w y).val‖ = 1 →
        (∀ u, u ≠ w → mellinFiniteUnit u y = 1) → χ (y : mellinClass F) = 1) := by
  constructor
  · intro χ i j hj k hk h₁ h₂
    apply mult j hj k hk
    intro v
    obtain ⟨U,hu⟩ := act χ i j h₁ hj v
    obtain ⟨V,hv⟩ := act χ i k h₂ hk v
    apply sep v _ _ (U.symm.trans V)
    intro g z
    obtain ⟨m,rfl⟩ := harmonic_action_surj v (M v) g
    obtain ⟨u,rfl⟩ := U.surjective z
    obtain ⟨y,hy,he,ho⟩ := adjoint_local_idele v (Units.mk0 _ m.prop)
    have pos : ∀ l, 0 < (mellinRealUnit l y).val := by simp [hy]
    rw [LinearIsometryEquiv.trans_apply,U.symm_apply_apply,
      hv m y pos (congrArg Units.val he) ho,hu m y pos (congrArg Units.val he) ho,
      map_smul,LinearIsometryEquiv.trans_apply,U.symm_apply_apply]
  intro χ i j hi hj h w hw
  obtain ⟨U,hu⟩ := act χ i j h hj w
  exact harmonic_witness_unramified w (M w) (A w) _ _ (level i hi w hw)
    (level j hj w hw) (irr w hw j hj) χ U hu

end QuadraticTwists.Hilbert.Hecke
