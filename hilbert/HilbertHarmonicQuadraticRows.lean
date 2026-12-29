import HilbertHarmonicQuadraticWD
import HilbertHarmonicRankinFactorization

/-! §29, 6880–6889. Scalar twists prescribed by local reciprocity
and simultaneous extension of all original rows. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel


attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace F
local notation "m₀" => finitePGLHaar F
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

/-- Restrict the given global character by insertion at w. -/
def harmonicRecValue (χ : mellinClass F →* ℂˣ) (w : P) (u : (fieldAt w)ˣ) : ℂˣ :=
  χ ((adjoint_local_idele w u).choose : mellinClass F)

omit [Countable F] in
theorem harmonic_reciprocal_sq (χ : mellinClass F →* ℂˣ) (hs : ∀ u, χ u ^ 2 = 1)
    (w : P) {B : Type} [CommGroup B] (art : (fieldAt w)ˣ →* B)
    (surj : Function.Surjective art) (ψ : B →* ℂˣ)
    (law : ∀ u, ψ (art u) = harmonicRecValue χ w u) (b : B) : ψ b ^ 2 = 1 := by
  obtain ⟨u,rfl⟩ := surj b
  rw [law]
  exact hs _

/-- Local input on a finite abelian reciprocity quotient. Inertia comes from
units and Frobenius from a uniformizer. The overlap matches a determinant,
without a comparison of the two polynomials as a hypothesis. -/
def harmonicReciprocalWD (χ : mellinClass F →* ℂˣ) (hs : ∀ u, χ u ^ 2 = 1)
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
        ∃ (C : Type) (_ : CommGroup C) (_ : Fintype C)
          (art : (fieldAt w)ˣ →* C) (surj : Function.Surjective art)
          (ψ : C →* ℂˣ) (law : ∀ u, ψ (art u) = harmonicRecValue χ w u)
          (inertia : G →* C) (π₀ : (fieldAt w)ˣ),
          (∀ i : J 0, ∃ u : (fieldAt w)ˣ, ‖u.val‖ = 1 ∧ art u = inertia i.val) ∧
          ‖π₀.val‖ = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
          (∀ i, ∃ j, (g⁻¹).val * σ i * g.val = σ j ∧ inertia i.val = inertia j.val) ∧
          (overlap →
            let sq := harmonic_reciprocal_sq χ hs w art surj ψ law
            let τ := harmonicWDCharacter ρ (ψ.comp inertia) (fun i => sq (inertia i))
            let t := harmonicWDScalar (ψ (art π₀)) (sq (art π₀)) g
            let U := adjointInertialTraceFree (fun i : J 0 => (τ i.val).val) N
            ∀ ht : ∀ x ∈ U, t.val * x * (t⁻¹).val ∈ U,
              ∀ z : ℂ, D₁ z = LinearMap.det ((LinearMap.id : Module.End ℂ ↥U) - z • adjointFrobeniusOn t U ht)))

omit [Countable F] in
theorem harmonic_reciprocal_wd (χ : mellinClass F →* ℂˣ) (hs : ∀ u, χ u ^ 2 = 1)
    (w : P) (A B : ℝ) (D D₁ : ℂ → ℂ) (ex overlap : Prop)
    (data : harmonicReciprocalWD χ hs w A B D D₁ ex overlap) :
    harmonicQuadraticWD w A B D D₁ ex overlap := by
  obtain ⟨G,gr,fg,ρ,N,J,r,nil,eq,cap,det,step⟩ := data
  refine ⟨G,gr,fg,ρ,N,J,r,nil,eq,cap,det,?_⟩
  intro h
  obtain ⟨g,hi,back,temp,match₀,C,cg,cf,art,surj,ψ,law,inertia,π₀,_,_,conj₀,over⟩ := step h
  have sq := harmonic_reciprocal_sq χ hs w art surj ψ law
  refine ⟨g,hi,back,temp,match₀,ψ.comp inertia,fun i => sq (inertia i),
    ψ (art π₀),sq _,?_,over⟩
  intro i
  obtain ⟨j,hj,he⟩ := conj₀ i
  exact ⟨j,hj,congrArg ψ he⟩

variable (E : Finset (FinitePlace F)) (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (Y₀ : ∀ w : FinitePlace F, HarmonicKirillovData w)
local notation "L" => (fun w => harmonicKirillovPlace w (Y₀ w))
variable (x : ∀ w, ι → (harmonicKirillovPlace w (Y₀ w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (D : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y₀ w)))
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
local notation "adm" => (fun k i => harmonicArchAdmission η (Q i) (H k))
local notation "n₀" => (fun k j => 2*H k j-1)
local notation "α₀" => (fun (_ : ℕ) i w => harmonicClassAlpha w (L w) (D w) (x w i))
variable (ξ : Measure (AdeleRing (𝓞 F) F)) (s : Set (AdeleRing (𝓞 F) F))
    (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure]
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ)

theorem harmonic_quadratic_rows {Λ : Type}
    (χ : mellinClass F →* ℂˣ) (hs : ∀ u, χ u ^ 2 = 1)
    (N : Ideal (𝓞 F)) (ρ : ℕ → Finset ι) (tw : ι → ι) (ht : Function.Involutive tw)
    (cusp : Λ → Prop)
    (pol₀ : ℕ → ι → P → ℂ → ℂ) (other : ℕ → ι → ℂ → ℂ)
    (places : ℕ → ι → Finset P) (cost : ℕ → ι → P → ℝ)
    (lifts : ℕ → ι → Λ)
    (β : Λ → P × Fin 3 → ℂ)
    (bad : ∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) → ∀ w ∈ E, ∀ z : ℂ,
      pol₀ j i w z = Polynomial.eval z (Matrix.diagonal (fun l => β (lifts j i) (w,l))).charpoly.reverse)
    (parameters : ∀ᶠ k in atTop, ∀ i ∈ ρ k,
      E ⊆ places k i ∧
      (∀ w ∈ places k i, harmonicReciprocalWD χ hs w (cost k i w)
        (if w ∈ E then (localExponent N w : ℝ) else 0) (pol₀ k i w) (pol₀ k (tw i) w) (w ∈ E) (tw i ∈ ρ k)) ∧
      (¬ cusp (lifts k i) → Differentiable ℂ (other k i) ∧
        ∃ β' : P × Fin 3 → ℂ, adjointFullRay β' (other k i) ∧
          (∀ w ∉ E, (Matrix.diagonal (fun l => β' (w,l))).charpoly =
            (Matrix.diagonal (harmonicSatakeThree (α₀ k i w))).charpoly) ∧
          ∀ w ∈ E, ∀ z : ℂ, pol₀ k i w z =
            Polynomial.eval z (Matrix.diagonal (fun l => β' (w,l))).charpoly.reverse))
    (R : ℕ → ι → ℂ → ℂ)
    (norm₀ : ∀ᶠ k in atTop, ∀ i ∈ ρ k,
      harmonicSingleMV E η ξ s H α₀ η₁ Q k (tw i) (pol₀ k i) (R k (tw i)) ν) :
    ∃ pol : ℕ → ι → P → ℂ → ℂ,
      (∀ k, ∀ i ∈ ρ k, pol k i = pol₀ k i) ∧
    (∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) → ∀ w ∈ E, ∀ z : ℂ,
      pol j i w z = Polynomial.eval z (Matrix.diagonal (fun l => β (lifts j i) (w,l))).charpoly.reverse) ∧
    (∀ᶠ k in atTop, ∀ i ∈ ρ k,
      E ⊆ places k i ∧
      (∀ w ∈ places k i, harmonicPairedParameter w (cost k i w)
        (if w ∈ E then (localExponent N w : ℝ) else 0) (pol k i w) (pol k (tw i) w) (w ∈ E)) ∧
      (¬ cusp (lifts k i) → Differentiable ℂ (other k i) ∧
        ∃ β' : P × Fin 3 → ℂ, adjointFullRay β' (other k i) ∧
          (∀ w ∉ E, (Matrix.diagonal (fun l => β' (w,l))).charpoly =
            (Matrix.diagonal (harmonicSatakeThree (α₀ k i w))).charpoly) ∧
          ∀ w ∈ E, ∀ z : ℂ, pol k i w z =
            Polynomial.eval z (Matrix.diagonal (fun l => β' (w,l))).charpoly.reverse)) ∧
    ∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      harmonicSingleMV E η ξ s H α₀ η₁ Q k i (pol k i) (R k i) ν := by
  let ok (k : ℕ) (p : ι → P → ℂ → ℂ) :=
    (∀ i ∈ ρ k, ∀ w ∈ E, p (tw i) w = pol₀ k i w) ∧
    ∀ i ∈ ρ k, ∀ w ∈ places k i, harmonicPairedParameter w (cost k i w)
      (if w ∈ E then (localExponent N w : ℝ) else 0) (p i w) (p (tw i) w) (w ∈ E)
  have eventual : ∀ᶠ k in atTop, ∃ p, (∀ i ∈ ρ k, p i = pol₀ k i) ∧ ok k p := by
    filter_upwards [parameters] with k hk
    exact harmonic_quadratic_assignment E (ρ k) tw ht (places k) (cost k)
      (fun w => localExponent N w) (pol₀ k) (fun i hi => (hk i hi).1)
      (fun i hi w hw => harmonic_reciprocal_wd χ hs w _ _ _ _ _ _ ((hk i hi).2.1 w hw))
  have all (k) : ∃ p, (∀ i ∈ ρ k, p i = pol₀ k i) ∧
      ((∃ q, (∀ i ∈ ρ k, q i = pol₀ k i) ∧ ok k q) → ok k p) := by
    by_cases h : ∃ q, (∀ i ∈ ρ k, q i = pol₀ k i) ∧ ok k q
    · obtain ⟨p,hp,hq⟩ := h
      exact ⟨p,hp,fun _ => hq⟩
    exact ⟨pol₀ k,fun _ _ => rfl,fun ex => (h ex).elim⟩
  choose pol keep extend using all
  refine ⟨pol,keep,?_,?_,?_⟩
  · filter_upwards [bad] with k hk
    intro i hi
    rw [keep k i hi]
    exact hk i hi
  · filter_upwards [parameters,eventual] with k hk he
    intro i hi
    refine ⟨(hk i hi).1,(extend k he).2 i hi,?_⟩
    rw [keep k i hi]
    exact (hk i hi).2.2
  filter_upwards [norm₀,eventual] with k hk he
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
  have factors : harmonicMVFactor E α₀ k (tw i) (pol k (tw i)) =
      harmonicMVFactor E α₀ k (tw i) (pol₀ k i) := by
    funext w
    by_cases hw : w ∈ E
    · simp only [harmonicMVFactor,if_pos hw,(extend k he).1 i hi w hw]
    simp only [harmonicMVFactor,if_neg hw]
  unfold harmonicSingleMV
  rw [factors]
  exact hk i hi

end QuadraticTwists.Hilbert.Hecke
