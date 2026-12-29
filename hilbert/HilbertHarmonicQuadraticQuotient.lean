import HilbertHarmonicQuadraticRows
import HilbertHarmonicLocalEpsilon
import Mathlib.Topology.LocallyConstant.Basic

/-! §29, 6880–6889. The image of the inserted quadratic character is
the common reciprocity quotient for inertia and the uniformizer. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped Classical InnerProductSpace
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "P" => FinitePlace F
local notation "Y" => AdeleRing (𝓞 F) F
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

theorem harmonic_quotient_character (χ : mellinClass F →* ℂˣ)
    (hs : ∀ u, χ u ^ 2 = 1) (E : Finset P) (r : P → ℕ) (hr : ∀ w ∉ E, r w = 0)
    (fc : ∀ y : Yˣ, adjointRayIdele r y → χ (y : mellinClass F) = 1) (w : P) :
    ∃ φ : (fieldAt w)ˣ →* ℂˣ,
      (∀ u, φ u = harmonicRecValue χ w u) ∧ Finite φ.range ∧
      (∀ u, ‖(φ u : ℂ)‖ = 1) ∧ IsLocallyConstant φ ∧
      (w ∉ E → ∀ u : (fieldAt w)ˣ, ‖u.val‖ = 1 → φ u = 1) ∧
      ∀ ψ : (fieldAt w)ˣ →* ℂ,
        (∀ y : Yˣ, (∀ j, 0 < (mellinRealUnit j y).val) →
          (∀ j : P, j ≠ w → mellinFiniteUnit j y = 1) →
          ψ (mellinFiniteUnit w y) = (χ (y : mellinClass F)).val) ↔
          ψ = (Units.coeHom ℂ).comp φ := by
  obtain ⟨φ,_,val,unram⟩ := adjoint_hecke_components χ E r hr fc
  have law (u) : φ w u = harmonicRecValue χ w u := by
    have h := (adjoint_local_idele w u).choose_spec
    exact val w u (adjoint_local_idele w u).choose (by simp [h.1]) h.2.1 h.2.2
  have sign (u) : (φ w u : ℂ) = 1 ∨ (φ w u : ℂ) = -1 := by
    apply sq_eq_one_iff.mp
    rw [← Units.val_pow_eq_pow_val,law,harmonicRecValue,hs,Units.val_one]
  have eps (ψ : (fieldAt w)ˣ →* ℂ) :
      (∀ y : Yˣ, (∀ j, 0 < (mellinRealUnit j y).val) →
        (∀ j : P, j ≠ w → mellinFiniteUnit j y = 1) →
        ψ (mellinFiniteUnit w y) = (χ (y : mellinClass F)).val) ↔
        ψ = (Units.coeHom ℂ).comp (φ w) := by
    constructor
    · intro hψ
      ext u
      obtain ⟨y,hy,hu,ho⟩ := adjoint_local_idele w u
      have pos : ∀ j, 0 < (mellinRealUnit j y).val := by simp [hy]
      change ψ u = (φ w u).val
      rw [val w u y pos hu ho,← hψ y pos ho,hu]
    rintro rfl y pos ho
    exact congrArg Units.val (val w _ y pos rfl ho)
  refine ⟨φ w,law,?_,?_,?_,unram w,eps⟩
  · let code : (φ w).range → Bool := fun a => decide ((a.val : ℂ) = 1)
    have classify (a : (φ w).range) : (a.val : ℂ) = if code a then 1 else -1 := by
      obtain ⟨u,rfl⟩ := (φ w).rangeRestrict_surjective a
      change (φ w u : ℂ) = if decide ((φ w u : ℂ) = 1) then 1 else -1
      rcases sign u with e|e <;> rw [e] <;> norm_num
    apply Finite.of_injective code
    intro a b h
    apply Subtype.ext
    apply Units.ext
    exact (classify a).trans ((congrArg (fun d : Bool => if d then (1:ℂ) else -1) h).trans
      (classify b).symm)
  · intro u
    rcases sign u with e|e <;> simp [e]
  obtain ⟨ν,_,cont,_,_,ev⟩ := harmonic_det_components χ hs E r hr fc
  have he := (eps (ν w)).mp (ev w)
  have hcont : Continuous (fun u => (φ w u : ℂ)) := by
    have h := cont w
    rw [he] at h
    exact h
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro u
  rcases sign u with hu|hu
  · filter_upwards [hcont.continuousAt.eventually_ne (show (φ w u : ℂ) ≠ -1 by rw [hu]; norm_num)]
      with v hv
    exact Units.ext ((sign v).resolve_right hv |>.trans hu.symm)
  filter_upwards [hcont.continuousAt.eventually_ne (show (φ w u : ℂ) ≠ 1 by rw [hu]; norm_num)]
    with v hv
  exact Units.ext ((sign v).resolve_left hv |>.trans hu.symm)

/-- Representatives of inertia need only respect multiplication and
Frobenius conjugation after evaluation by the local character. -/
def harmonicInsertedWD (χ : mellinClass F →* ℂˣ) (hs : ∀ u, χ u ^ 2 = 1)
    (w : P) (A B : ℝ) (D D₁ : ℂ → ℂ) (ex overlap : Prop) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G) (ρ : G →* Matˣ) (N : Mat)
    (J : ℕ → Subgroup G) (r : ℕ),
    IsNilpotent N ∧
    A = harmonicTraceConductor ρ N J r ∧
    adjointWDConductor (harmonicWDStandard ρ) (Matrix.toLin' N) J r ≤ B ∧
    (∀ i, (ρ i).val.det = 1) ∧
    (ex →
      let σ := fun i : J 0 => (ρ i.val).val
      ∃ (g : Matˣ)
        (hi : ∀ i, ∃ j, (g⁻¹).val * σ i * g.val = σ j)
        (back : (g⁻¹).val * N * g.val = (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) • N),
        (N = 0 → ∃ (S : Matˣ) (d : Fin 2 → ℂ),
          S.val * g.val * (S⁻¹).val = Matrix.diagonal d ∧ ∀ i, ‖d i‖ = 1) ∧
        (∀ z : ℂ, D z = LinearMap.det ((LinearMap.id : Module.End ℂ ↥(adjointInertialTraceFree σ N)) - z •
          adjointFrobeniusOn g (adjointInertialTraceFree σ N) (adjoint_frobenius_trace_free σ N g hi ⟨_,back⟩))) ∧
        ∃ (u : G → (fieldAt w)ˣ) (π₀ : (fieldAt w)ˣ)
          (mul : ∀ i j, harmonicRecValue χ w (u (i*j)) =
            harmonicRecValue χ w (u i) * harmonicRecValue χ w (u j)),
          (∀ i : J 0, ‖(u i.val).val‖ = 1) ∧
          ‖π₀.val‖ = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
          (∀ i, ∃ j, (g⁻¹).val * σ i * g.val = σ j ∧
            harmonicRecValue χ w (u i.val) = harmonicRecValue χ w (u j.val)) ∧
          (overlap →
            let ξ := MonoidHom.mk' (fun i => harmonicRecValue χ w (u i)) mul
            let τ := harmonicWDCharacter ρ ξ (fun _ => hs _)
            let t := harmonicWDScalar (harmonicRecValue χ w π₀) (hs _) g
            let U := adjointInertialTraceFree (fun i : J 0 => (τ i.val).val) N
            ∀ ht : ∀ x ∈ U, t.val * x * (t⁻¹).val ∈ U,
              ∀ z : ℂ, D₁ z = LinearMap.det ((LinearMap.id : Module.End ℂ ↥U) - z • adjointFrobeniusOn t U ht)))

theorem harmonic_inserted_wd (χ : mellinClass F →* ℂˣ) (hs : ∀ u, χ u ^ 2 = 1)
    (E : Finset P) (r : P → ℕ) (hr : ∀ w ∉ E, r w = 0)
    (fc : ∀ y : Yˣ, adjointRayIdele r y → χ (y : mellinClass F) = 1)
    (w : P) (A B : ℝ) (D D₁ : ℂ → ℂ) (ex overlap : Prop)
    (data : harmonicInsertedWD χ hs w A B D D₁ ex overlap) :
    harmonicReciprocalWD χ hs w A B D D₁ ex overlap := by
  obtain ⟨φ,law,fin,_⟩ := harmonic_quotient_character χ hs E r hr fc w
  letI : Finite φ.range := fin
  letI : Fintype φ.range := Fintype.ofFinite _
  obtain ⟨G,gr,fg,ρ,N,J,l,nil,eq,cap,det,step⟩ := data
  refine ⟨G,gr,fg,ρ,N,J,l,nil,eq,cap,det,?_⟩
  intro h
  obtain ⟨g,hi,back,temp,match₀,u,π₀,mul,unit,uniform,compat,over⟩ := step h
  let art := φ.rangeRestrict
  let ψ := φ.range.subtype
  let inertia : G →* φ.range := MonoidHom.mk' (fun i => art (u i)) (by
    intro i j
    apply Subtype.ext
    change φ (u (i*j)) = φ (u i) * φ (u j)
    rw [law,law,law,mul])
  have sq := harmonic_reciprocal_sq χ hs w art φ.rangeRestrict_surjective ψ law
  refine ⟨g,hi,back,temp,match₀,φ.range,inferInstance,inferInstance,art,
    φ.rangeRestrict_surjective,ψ,law,inertia,π₀,fun i => ⟨u i.val,unit i,rfl⟩,uniform,?_,?_⟩
  · intro i
    obtain ⟨j,hj,hv⟩ := compat i
    refine ⟨j,hj,Subtype.ext ?_⟩
    change φ (u i.val) = φ (u j.val)
    rw [law,law,hv]
  intro hover
  have twist : harmonicWDCharacter ρ (ψ.comp inertia) (fun i => sq (inertia i)) =
      harmonicWDCharacter ρ (MonoidHom.mk' (fun i => harmonicRecValue χ w (u i)) mul)
        (fun _ => hs _) := by
    apply MonoidHom.ext
    intro i
    apply Units.ext
    change (φ (u i)).val • (ρ i).val = (harmonicRecValue χ w (u i)).val • (ρ i).val
    rw [law]
  have frob : harmonicWDScalar (ψ (art π₀)) (sq (art π₀)) g =
      harmonicWDScalar (harmonicRecValue χ w π₀) (hs _) g := by
    apply Units.ext
    change (φ π₀).val • g.val = (harmonicRecValue χ w π₀).val • g.val
    rw [law]
  let detLaw (τ : G →* Matˣ) (t : Matˣ) : Prop :=
    let U := adjointInertialTraceFree (fun i : J 0 => (τ i.val).val) N
    ∀ ht : ∀ x ∈ U, t.val * x * (t⁻¹).val ∈ U,
      ∀ z : ℂ, D₁ z = LinearMap.det ((LinearMap.id : Module.End ℂ ↥U) - z •
        adjointFrobeniusOn t U ht)
  change detLaw (harmonicWDCharacter ρ (ψ.comp inertia) (fun i => sq (inertia i)))
    (harmonicWDScalar (ψ (art π₀)) (sq (art π₀)) g)
  rw [twist,frob]
  exact over hover

end QuadraticTwists.Hilbert.Hecke
