import HilbertHarmonicQuadraticQuotient
import HilbertHarmonicNewvectorShifts

/-! §29, lines 6880–6889. At a place of level zero for the twisting character,
even an exceptional place for the original representation, inertia needs no
auxiliary character data. The Frobenius scalar is independent of uniformizer. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "P" => FinitePlace F
local notation "Y" => AdeleRing (𝓞 F) F
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

/-- The prescribed global ray level kills the local ray units at every place. -/
theorem harmonic_rec_ray (χ : mellinClass F →* ℂˣ)
    (r : P → ℕ) (fc : ∀ y : Yˣ, adjointRayIdele r y → χ (y : mellinClass F) = 1)
    (w : P) (u : (fieldAt w)ˣ) (hu : adjointRayUnit w (r w) u) :
    harmonicRecValue χ w u = 1 := by
  have h := (adjoint_local_idele w u).choose_spec
  apply fc (adjoint_local_idele w u).choose
  refine ⟨by simp [h.1],?_⟩
  intro v
  by_cases hv : v = w
  · subst v
    rw [h.2.1]
    exact hu
  rw [h.2.2 v hv]
  exact adjoint_ray_one v _

/-- Equality on every norm shell, including the uniformizer shell. -/
theorem harmonic_rec_norm (χ : mellinClass F →* ℂˣ) (hs : ∀ u, χ u ^ 2 = 1)
    (E : Finset P) (r : P → ℕ) (hr : ∀ w ∉ E, r w = 0)
    (fc : ∀ y : Yˣ, adjointRayIdele r y → χ (y : mellinClass F) = 1)
    (w : P) (hw : r w = 0) (a b : (fieldAt w)ˣ) (hab : ‖a.val‖ = ‖b.val‖) :
    harmonicRecValue χ w a = harmonicRecValue χ w b := by
  obtain ⟨φ,law,_⟩ := harmonic_quotient_character χ hs E r hr fc w
  have eq : φ (a⁻¹ * b) = 1 := by
    rw [law]
    apply harmonic_rec_ray χ r fc
    rw [hw]
    apply adjoint_ray_level_zero
    rw [Units.val_mul,Units.val_inv_eq_inv_val,norm_mul,norm_inv,hab,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr b.ne_zero)]
  rw [map_mul,map_inv] at eq
  rw [← law,← law]
  exact inv_mul_eq_one.mp eq

/-- The original inertia and the scalar-twisted Frobenius suffice for the
overlap determinant. No choice of inertia representatives is required. -/
theorem harmonic_unramified_reciprocal_wd
    (χ : mellinClass F →* ℂˣ) (hs : ∀ u, χ u ^ 2 = 1)
    (E : Finset P) (r : P → ℕ) (hr : ∀ w ∉ E, r w = 0)
    (fc : ∀ y : Yˣ, adjointRayIdele r y → χ (y : mellinClass F) = 1)
    (w : P) (hw : r w = 0) (A B : ℝ) (D D₁ : ℂ → ℂ) (ex overlap : Prop)
    (G : Type) [Group G] [Fintype G] (ρ : G →* Matˣ) (N : Mat)
    (J : ℕ → Subgroup G) (l : ℕ)
    (nil : IsNilpotent N) (cost : A = harmonicTraceConductor ρ N J l)
    (cap : adjointWDConductor (harmonicWDStandard ρ) (Matrix.toLin' N) J l ≤ B)
    (det : ∀ i, (ρ i).val.det = 1)
    (step : ex →
      let σ := fun i : J 0 => (ρ i.val).val
      ∃ (g : Matˣ)
        (hi : ∀ i, ∃ j, (g⁻¹).val * σ i * g.val = σ j)
        (back : (g⁻¹).val * N * g.val = (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) • N),
        (N = 0 → ∃ (S : Matˣ) (d : Fin 2 → ℂ),
          S.val * g.val * (S⁻¹).val = Matrix.diagonal d ∧ ∀ i, ‖d i‖ = 1) ∧
        (∀ z : ℂ, D z = LinearMap.det
          ((LinearMap.id : Module.End ℂ ↥(adjointInertialTraceFree σ N)) - z •
            adjointFrobeniusOn g (adjointInertialTraceFree σ N)
              (adjoint_frobenius_trace_free σ N g hi ⟨_,back⟩))) ∧
        (overlap → ∃ π₁ : (fieldAt w)ˣ,
          ‖π₁.val‖ = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
          let t := harmonicWDScalar (harmonicRecValue χ w π₁) (hs _) g
          let U := adjointInertialTraceFree σ N
          ∃ ht : ∀ x ∈ U, t.val * x * (t⁻¹).val ∈ U,
            ∀ z : ℂ, D₁ z = LinearMap.det
              ((LinearMap.id : Module.End ℂ ↥U) - z • adjointFrobeniusOn t U ht))) :
    (∀ u : (fieldAt w)ˣ, ‖u.val‖ = 1 → harmonicRecValue χ w u = 1) ∧
    harmonicReciprocalWD χ hs w A B D D₁ ex overlap ∧
    (ex → overlap → D = D₁) := by
  have unit (u : (fieldAt w)ˣ) (hu : ‖u.val‖ = 1) : harmonicRecValue χ w u = 1 := by
    apply harmonic_rec_ray χ r fc
    rw [hw]
    exact adjoint_ray_level_zero w u hu
  suffices h : harmonicReciprocalWD χ hs w A B D D₁ ex overlap from
    ⟨unit,h,(harmonic_quadratic_wd w A B D D₁ ex overlap
      (harmonic_reciprocal_wd χ hs w A B D D₁ ex overlap h)).2⟩
  apply harmonic_inserted_wd χ hs E r hr fc
  refine ⟨G,inferInstance,inferInstance,ρ,N,J,l,nil,cost,cap,det,?_⟩
  intro he
  obtain ⟨g,hi,back,temp,match₀,over⟩ := step he
  obtain ⟨p,hp⟩ := harmonic_inverse_uniformizer w
  let π₀ := p⁻¹
  have uniform : ‖π₀.val‖ = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := by
    rw [show π₀ = p⁻¹ from rfl,Units.val_inv_eq_inv_val,norm_inv,hp]
  let u : G → (fieldAt w)ˣ := fun _ => 1
  have hu (i : G) : ‖(u i).val‖ = 1 := by simp [u]
  have ev (i : G) := unit (u i) (hu i)
  have mul (i j : G) : harmonicRecValue χ w (u (i*j)) =
      harmonicRecValue χ w (u i) * harmonicRecValue χ w (u j) := by
    simp only [ev,one_mul]
  refine ⟨g,hi,back,temp,match₀,u,π₀,mul,fun i => hu i.val,uniform,?_,?_⟩
  · intro i
    obtain ⟨j,hj⟩ := hi i
    exact ⟨j,hj,(ev i.val).trans (ev j.val).symm⟩
  intro ho
  obtain ⟨π₁,h₁,_stable,match₁⟩ := over ho
  let ξ := MonoidHom.mk' (fun i => harmonicRecValue χ w (u i)) mul
  have twist : harmonicWDCharacter ρ ξ (fun _ => hs _) = ρ := by
    apply MonoidHom.ext
    intro i
    apply Units.ext
    change (harmonicRecValue χ w (u i)).val • (ρ i).val = (ρ i).val
    rw [ev i,Units.val_one,one_smul]
  have frob : harmonicWDScalar (harmonicRecValue χ w π₀) (hs _) g =
      harmonicWDScalar (harmonicRecValue χ w π₁) (hs _) g := by
    apply Units.ext
    change (harmonicRecValue χ w π₀).val • g.val = (harmonicRecValue χ w π₁).val • g.val
    rw [harmonic_rec_norm χ hs E r hr fc w hw π₀ π₁ (uniform.trans h₁.symm)]
  let detLaw (τ : G →* Matˣ) (t : Matˣ) : Prop :=
    let U := adjointInertialTraceFree (fun i : J 0 => (τ i.val).val) N
    ∀ ht : ∀ x ∈ U, t.val * x * (t⁻¹).val ∈ U,
      ∀ z : ℂ, D₁ z = LinearMap.det ((LinearMap.id : Module.End ℂ ↥U) - z •
        adjointFrobeniusOn t U ht)
  change detLaw (harmonicWDCharacter ρ ξ (fun _ => hs _))
    (harmonicWDScalar (harmonicRecValue χ w π₀) (hs _) g)
  rw [twist,frob]
  intro _
  exact match₁

end QuadraticTwists.Hilbert.Hecke
