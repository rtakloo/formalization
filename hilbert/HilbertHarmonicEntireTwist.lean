import HilbertHarmonicSharedAdjoint
import HilbertHarmonicAlternatingConductor
import HilbertAdjointSignedShort

/-! §29, lines 6879–6889. The standard conductor bound and scalar
twist data on the same inertia quotient control the entire adjoint. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Matrix Finset
open scoped Classical
set_option maxHeartbeats 4000000
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F

def harmonicPairedParameter (w : P) (A B : ℝ) (D D₁ : ℂ → ℂ) (exceptional : Prop) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G) (ρ : G →* Mˣ) (N : M)
    (J : ℕ → Subgroup G) (r : ℕ),
    IsNilpotent N ∧
    A = harmonicTraceConductor ρ N J r ∧
    adjointWDConductor (harmonicWDStandard ρ) (toLin' N) J r ≤ B ∧
    (∀ i, (ρ i).val.det = 1) ∧
    (exceptional →
      let σ := fun i : J 0 => (ρ i.val).val
      ∃ (g : Mˣ)
        (hi : ∀ i, ∃ j, (g⁻¹).val * σ i * g.val = σ j)
        (back : (g⁻¹).val * N * g.val = (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) • N),
        (N = 0 → ∃ (S : Mˣ) (d : Fin 2 → ℂ),
          S.val * g.val * (S⁻¹).val = Matrix.diagonal d ∧ ∀ i, ‖d i‖ = 1) ∧
        (∀ z : ℂ, D z = LinearMap.det ((LinearMap.id : Module.End ℂ ↥(adjointInertialTraceFree σ N)) - z •
          adjointFrobeniusOn g (adjointInertialTraceFree σ N) (adjoint_frobenius_trace_free σ N g hi ⟨_,back⟩))) ∧
        ∃ (τ : G →* Mˣ) (t : Mˣ) (c : ℂˣ),
          (∀ i, ∃ u : ℂˣ, (τ i).val = u.val • (ρ i).val) ∧
          t.val = c.val • g.val ∧
          let V := adjointInertialTraceFree (fun i : J 0 => (τ i.val).val) N
          ∃ ht : ∀ x ∈ V, t.val * x * (t⁻¹).val ∈ V,
            ∀ z : ℂ, D₁ z = LinearMap.det ((LinearMap.id : Module.End ℂ ↥V) - z • adjointFrobeniusOn t V ht))

theorem harmonic_paired_parameter (w : P) (A B : ℝ) (D D₁ : ℂ → ℂ) (ex : Prop)
    (h : harmonicPairedParameter w A B D D₁ ex) :
    harmonicSharedParameter w A B D ex ∧ (ex → D = D₁) := by
  obtain ⟨G,gr,fg,ρ,N,J,r,nil,eq,cap,hd,pair⟩ := h
  have tr : trace N = 0 := isNilpotent_iff_eq_zero.mp (Matrix.isNilpotent_trace_of_isNilpotent nil)
  constructor
  · refine ⟨G,gr,fg,ρ,N,J,r,nil,eq,cap,?_,?_⟩
    · rw [← harmonic_alternating_conductor ρ N hd tr]
      exact cap
    intro he
    obtain ⟨g,hi,back,temp,det,_⟩ := pair he
    exact ⟨g,hi,back,temp,det⟩
  intro he
  obtain ⟨g,hi,back,_,det,τ,t,c,tw,ht,stable,dett⟩ := pair he
  funext z
  rw [det z,dett z]
  exact (harmonic_twisted_adjoint ρ τ N J r tw g t c ht).2.2
    (adjoint_frobenius_trace_free _ N g hi ⟨_,back⟩) stable z

theorem harmonic_entire_twist (E T : Finset P) (sub : E ⊆ T)
    (A level : P → ℝ) (D D₁ : P → ℂ → ℂ)
    (wd : ∀ w ∈ T, harmonicPairedParameter w (A w) (if w ∈ E then level w else 0)
      (D w) (D₁ w) (w ∈ E))
    (a b : P → ℂˣ) (f g : ℂ → ℂ)
    (signed : ∀ w ∉ E, ‖(a w:ℂ)‖ = 1 ∧
      (b w = a w ∨ b w = -a w ∨ b w = (a w)⁻¹ ∨ b w = -(a w)⁻¹))
    (df : Differentiable ℂ f) (dg : Differentiable ℂ g)
    (ray : adjointDetRay E a (harmonicScalarExtension D) f) (imageRay : adjointDetRay E b (harmonicScalarExtension D₁) g) :
    harmonicAdjointPolynomials E D ∧
    adjointDetModels E (fun w z => harmonicScalarExtension D w (adjointPrimePower w z)) ∧
    (∀ w ∈ T, adjointWDRealization (A w) (if w ∈ E then level w else 0)) ∧
    adjointFiniteCost T A ≤ adjointFiniteCost E (fun w => 4 * level w) ∧
    (∀ w ∈ E, D w = D₁ w) ∧ f = g := by
  have shared (w) (hw : w ∈ T) := harmonic_paired_parameter w _ _ _ _ _ (wd w hw)
  have eq (w) (hw : w ∈ E) := (shared w (sub hw)).2 hw
  obtain ⟨pol,models,loc,cost⟩ := harmonic_shared_adjoint E T sub A level D
    (fun w hw => (shared w hw).1)
  refine ⟨pol,models,loc,cost,eq,?_⟩
  obtain ⟨C,hf⟩ := (adjoint_signed_det_ray E a b (harmonicScalarExtension D) f signed ray).2
  obtain ⟨B,hg⟩ := imageRay
  funext z
  refine (df.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq
    (dg.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ _)
    (mixed_real_ray_freq (max C B) ?_) (Set.mem_univ z)
  intro x hx
  obtain ⟨hc,hb⟩ := max_lt_iff.mp hx
  have ep : adjointDetProduct E (harmonicScalarExtension D) x =
      adjointDetProduct E (harmonicScalarExtension D₁) x := by
    apply prod_congr rfl
    intro w hw
    unfold harmonicScalarExtension
    rw [eq w hw]
  rw [hf x hc,hg x hb,ep]

end QuadraticTwists.Hilbert.Hecke
