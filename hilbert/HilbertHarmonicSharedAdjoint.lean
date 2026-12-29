import HilbertHarmonicTraceFreeWD
import HilbertHarmonicIndexedRankin

/-! §29, 6736–6739 and 6879–6889. One finite inertia quotient,
monodromy and Frobenius for the adjoint determinant and conductor. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Matrix Finset
open scoped Classical
set_option maxHeartbeats 3000000
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

theorem harmonic_scalar_centralizer {I : Type} (ρ τ : I → M) (N : M)
    (tw : ∀ i, ∃ c : ℂˣ, τ i = c.val • ρ i) :
    adjointInertialKernel τ N = adjointInertialKernel ρ N ∧
    adjointInertialTraceFree τ N = adjointInertialTraceFree ρ N := by
  have eq : adjointInertialKernel τ N = adjointInertialKernel ρ N := by
    ext x
    change ((∀ i, τ i * x = x * τ i) ∧ N * x = x * N) ↔
      ((∀ i, ρ i * x = x * ρ i) ∧ N * x = x * N)
    refine and_congr (forall_congr' fun i => ?_) Iff.rfl
    obtain ⟨c,h⟩ := tw i
    rw [h,smul_mul_assoc,mul_smul_comm]
    exact (smul_right_injective M c.ne_zero).eq_iff
  exact ⟨eq,by rw [adjointInertialTraceFree,adjointInertialTraceFree,eq]⟩

theorem harmonic_scalar_trace_conductor {G : Type} [Group G] (ρ τ : G →* Mˣ)
    (N : M) (J : ℕ → Subgroup G) (r : ℕ)
    (tw : ∀ i, ∃ c : ℂˣ, (τ i).val = c.val • (ρ i).val) :
    harmonicTraceConductor τ N J r = harmonicTraceConductor ρ N J r := by
  have eq (H : Subgroup G) (A : M) :=
    (harmonic_scalar_centralizer (fun i : H => (ρ i.val).val)
      (fun i : H => (τ i.val).val) A (fun i => tw i.val)).2
  unfold harmonicTraceConductor
  rw [eq (J 0) N]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [eq (J (i+1)) 0]

theorem harmonic_scalar_frobenius (U V : Submodule ℂ M) (h : U = V)
    (g t : Mˣ) (c : ℂˣ) (ht : t.val = c.val • g.val)
    (hg : ∀ x ∈ U, g.val * x * (g⁻¹).val ∈ U)
    (hs : ∀ x ∈ V, t.val * x * (t⁻¹).val ∈ V) (z : ℂ) :
    LinearMap.det (LinearMap.id - z • adjointFrobeniusOn g U hg) =
    LinearMap.det (LinearMap.id - z • adjointFrobeniusOn t V hs) := by
  subst V
  have eq : adjointFrobeniusOn g U hg = adjointFrobeniusOn t U hs := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change g.val * x.val * (g⁻¹).val = t.val * x.val * (t⁻¹).val
    suffices e : g.val * x.val * (g⁻¹).val * t.val = t.val * x.val by
      rw [← e,mul_assoc _ t.val,Units.mul_inv,mul_one]
    rw [ht,mul_smul_comm,smul_mul_assoc,mul_assoc _ (g⁻¹).val,Units.inv_mul,mul_one]
  rw [eq]

/-- On a common quotient the twist can change the standard conductor,
while preserving the trace-free Euler polynomial and adjoint conductor. -/
theorem harmonic_twisted_adjoint {G : Type} [Group G] (ρ τ : G →* Mˣ)
    (N : M) (J : ℕ → Subgroup G) (r : ℕ)
    (tw : ∀ i, ∃ c : ℂˣ, (τ i).val = c.val • (ρ i).val)
    (g t : Mˣ) (c : ℂˣ) (ht : t.val = c.val • g.val) :
    let U := adjointInertialTraceFree (fun i : J 0 => (ρ i.val).val) N
    let V := adjointInertialTraceFree (fun i : J 0 => (τ i.val).val) N
    harmonicTraceConductor τ N J r = harmonicTraceConductor ρ N J r ∧ U = V ∧
    ∀ (hg : ∀ x ∈ U, g.val * x * (g⁻¹).val ∈ U)
      (hs : ∀ x ∈ V, t.val * x * (t⁻¹).val ∈ V) (z : ℂ),
    LinearMap.det (LinearMap.id - z • adjointFrobeniusOn g U hg) =
    LinearMap.det (LinearMap.id - z • adjointFrobeniusOn t V hs) := by
  intro U V
  have eq : U = V := (harmonic_scalar_centralizer (fun i : J 0 => (ρ i.val).val)
    (fun i : J 0 => (τ i.val).val) N (fun i => tw i.val)).2.symm
  exact ⟨harmonic_scalar_trace_conductor ρ τ N J r tw,eq,harmonic_scalar_frobenius U V eq g t c ht⟩

variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F

/-- The determinant is on the trace-free common centralizer of inertia
and monodromy. Its inertia action is the very restriction used for
the tame term in the conductor. -/
def harmonicSharedParameter (w : P) (A B : ℝ) (D : ℂ → ℂ) (exceptional : Prop) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G) (ρ : G →* Mˣ) (N : M)
    (J : ℕ → Subgroup G) (r : ℕ),
    IsNilpotent N ∧
    A = harmonicTraceConductor ρ N J r ∧
    adjointWDConductor (harmonicWDStandard ρ) (toLin' N) J r ≤ B ∧
    adjointWDConductor (harmonicWDDual ρ) (toLin' (-N)ᵀ) J r ≤ B ∧
    (exceptional →
      let σ := fun i : J 0 => (ρ i.val).val
      ∃ (g : Mˣ)
        (hi : ∀ i, ∃ j, (g⁻¹).val * σ i * g.val = σ j)
        (back : (g⁻¹).val * N * g.val = (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) • N),
        (N = 0 → ∃ (S : Mˣ) (d : Fin 2 → ℂ),
          S.val * g.val * (S⁻¹).val = Matrix.diagonal d ∧ ∀ i, ‖d i‖ = 1) ∧
        ∀ z : ℂ, D z = LinearMap.det ((LinearMap.id : Module.End ℂ ↥(adjointInertialTraceFree σ N)) - z •
          adjointFrobeniusOn g (adjointInertialTraceFree σ N) (adjoint_frobenius_trace_free σ N g hi ⟨_,back⟩)))

theorem harmonic_shared_adjoint (E T : Finset P) (sub : E ⊆ T)
    (A level : P → ℝ) (D : P → ℂ → ℂ)
    (wd : ∀ w ∈ T, harmonicSharedParameter w (A w) (if w ∈ E then level w else 0) (D w) (w ∈ E)) :
    harmonicAdjointPolynomials E D ∧
    adjointDetModels E (fun w z => harmonicScalarExtension D w (adjointPrimePower w z)) ∧
    (∀ w ∈ T, adjointWDRealization (A w) (if w ∈ E then level w else 0)) ∧
    adjointFiniteCost T A ≤ adjointFiniteCost E (fun w => 4 * level w) := by
  have pol : harmonicAdjointPolynomials E D := by
    intro w hw
    obtain ⟨G,gr,fg,ρ,N,J,r,nil,_,_,_,data⟩ := wd w (sub hw)
    obtain ⟨g,hi,back,temp,det⟩ := data hw
    exact ⟨↥(J 0),fun i => (ρ i.val).val,N,g,hi,back,nil,temp,det⟩
  have loc (w) (hw : w ∈ T) : adjointWDRealization (A w) (if w ∈ E then level w else 0) := by
    obtain ⟨G,gr,fg,ρ,N,J,r,_,eq,h₁,h₂,_⟩ := wd w hw
    rw [eq]
    exact harmonic_trace_realization ρ N J r _ h₁ h₂
  refine ⟨pol,?_,loc,adjoint_finite_cap E T sub A level loc⟩
  intro w hw
  obtain ⟨I,ρ,N,g,hi,back,nil,temp,det⟩ := harmonic_scalar_extension E D pol w hw
  exact ⟨I,ρ,N,g,hi,back,nil,temp,fun z => det (adjointPrimePower w z)⟩

end QuadraticTwists.Hilbert.Hecke
