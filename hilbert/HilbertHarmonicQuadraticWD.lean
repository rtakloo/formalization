import HilbertHarmonicEntireTwist

/-! §29, 6880–6889. A quadratic twist on a common inertia quotient
and extension of the original polynomials to the union of the two rows. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Matrix Finset
open scoped Classical
set_option maxHeartbeats 4000000
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F

def harmonicWDScalar (c : ℂˣ) (hc : c ^ 2 = 1) (g : Mˣ) : Mˣ :=
  have h : c.val * c.val = 1 := by
    rw [← pow_two,← Units.val_pow_eq_pow_val,hc]; rfl
  ⟨c.val • g.val,c.val • (g⁻¹).val,
    by rw [smul_mul_assoc,mul_smul_comm,smul_smul,h,one_smul,Units.mul_inv],
    by rw [smul_mul_assoc,mul_smul_comm,smul_smul,h,one_smul,Units.inv_mul]⟩

def harmonicWDCharacter {G : Type} [Group G] (ρ : G →* Mˣ)
    (χ : G →* ℂˣ) (sq : ∀ i, χ i ^ 2 = 1) : G →* Mˣ where
  toFun i := harmonicWDScalar (χ i) (sq i) (ρ i)
  map_one' := by
    apply Units.ext
    change (χ 1).val • (ρ 1).val = (1 : M)
    simp
  map_mul' i j := by
    apply Units.ext
    change (χ (i*j)).val • (ρ (i*j)).val =
      ((χ i).val • (ρ i).val) * ((χ j).val • (ρ j).val)
    rw [map_mul,map_mul,Units.val_mul,Units.val_mul,smul_mul_assoc,mul_smul_comm,smul_smul]

/-- The second match is required only when the twist is itself on the original row.
It uses the actual scalar twist on the same quotient, without asserting equality
of the two local factors. -/
def harmonicQuadraticWD (w : P) (A B : ℝ) (D D₁ : ℂ → ℂ) (ex overlap : Prop) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G) (ρ : G →* Mˣ) (N : M)
    (J : ℕ → Subgroup G) (r : ℕ),
    IsNilpotent N ∧
    A = harmonicTraceConductor ρ N J r ∧
    adjointWDConductor (harmonicWDStandard ρ) (toLin' N) J r ≤ B ∧
    (∀ i, (ρ i).val.det = 1) ∧
    (ex →
      let σ := fun i : J 0 => (ρ i.val).val
      ∃ (g : Mˣ)
        (hi : ∀ i, ∃ j, (g⁻¹).val * σ i * g.val = σ j)
        (back : (g⁻¹).val * N * g.val = (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) • N),
        (N = 0 → ∃ (S : Mˣ) (d : Fin 2 → ℂ),
          S.val * g.val * (S⁻¹).val = Matrix.diagonal d ∧ ∀ i, ‖d i‖ = 1) ∧
        (∀ z : ℂ, D z = LinearMap.det ((LinearMap.id : Module.End ℂ ↥(adjointInertialTraceFree σ N)) - z •
          adjointFrobeniusOn g (adjointInertialTraceFree σ N) (adjoint_frobenius_trace_free σ N g hi ⟨_,back⟩))) ∧
        ∃ (χ : G →* ℂˣ) (sq : ∀ i, χ i ^ 2 = 1) (c : ℂˣ) (hc : c ^ 2 = 1),
          (∀ i, ∃ j, (g⁻¹).val * σ i * g.val = σ j ∧ χ i.val = χ j.val) ∧
          (overlap →
            let τ := harmonicWDCharacter ρ χ sq
            let t := harmonicWDScalar c hc g
            let V := adjointInertialTraceFree (fun i : J 0 => (τ i.val).val) N
            ∀ ht : ∀ x ∈ V, t.val * x * (t⁻¹).val ∈ V,
              ∀ z : ℂ, D₁ z = LinearMap.det ((LinearMap.id : Module.End ℂ ↥V) - z • adjointFrobeniusOn t V ht)))

theorem harmonic_quadratic_wd (w : P) (A B : ℝ) (D D₁ : ℂ → ℂ) (ex overlap : Prop)
    (wd : harmonicQuadraticWD w A B D D₁ ex overlap) :
    harmonicPairedParameter w A B D D ex ∧ (ex → overlap → D = D₁) := by
  obtain ⟨G,gr,fg,ρ,N,J,r,nil,eq,cap,hd,pair⟩ := wd
  by_cases h : ex
  · obtain ⟨g,hi,back,temp,det,χ,sq,c,hc,conj,matched⟩ := pair h
    let τ := harmonicWDCharacter ρ χ sq
    let t := harmonicWDScalar c hc g
    let σ := fun i : J 0 => (ρ i.val).val
    let ψ := fun i : J 0 => (τ i.val).val
    have cancel (x : M) : (t⁻¹).val * x * t.val = (g⁻¹).val * x * g.val := by
      change (c.val • (g⁻¹).val) * x * (c.val • g.val) = _
      rw [smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,← pow_two,
        ← Units.val_pow_eq_pow_val,hc,Units.val_one,one_smul]
    have hi' (i : J 0) : ∃ j, (t⁻¹).val * ψ i * t.val = ψ j := by
      obtain ⟨j,hj,eqχ⟩ := conj i
      refine ⟨j,?_⟩
      rw [cancel]
      change (g⁻¹).val * ((χ i.val).val • σ i) * g.val = (χ j.val).val • σ j
      rw [mul_smul_comm,smul_mul_assoc,eqχ]
      exact congrArg (fun a : M => (χ j.val).val • a) hj
    have stable := adjoint_frobenius_trace_free ψ N t hi' ⟨_,(cancel N).trans back⟩
    have tw (i) : ∃ u : ℂˣ, (τ i).val = u.val • (ρ i).val := ⟨χ i,rfl⟩
    have compare := (harmonic_twisted_adjoint ρ τ N J r tw g t c rfl).2.2
      (adjoint_frobenius_trace_free σ N g hi ⟨_,back⟩) stable
    exact ⟨⟨G,gr,fg,ρ,N,J,r,nil,eq,cap,hd,fun _ =>
      ⟨g,hi,back,temp,det,τ,t,c,tw,rfl,stable,fun z => (det z).trans (compare z)⟩⟩,
      fun _ ho => funext fun z => ((det z).trans (compare z)).trans (matched ho stable z).symm⟩
  exact ⟨⟨G,gr,fg,ρ,N,J,r,nil,eq,cap,hd,fun he => (h he).elim⟩,fun he => (h he).elim⟩

theorem harmonic_quadratic_assignment {ι : Type} (E : Finset P) (s : Finset ι)
    (tw : ι → ι) (inv : Function.Involutive tw)
    (T : ι → Finset P) (A : ι → P → ℝ) (B : P → ℝ) (D : ι → P → ℂ → ℂ)
    (sub : ∀ i ∈ s, E ⊆ T i)
    (wd : ∀ i ∈ s, ∀ w ∈ T i, harmonicQuadraticWD w (A i w) (if w ∈ E then B w else 0)
      (D i w) (D (tw i) w) (w ∈ E) (tw i ∈ s)) :
    ∃ pol : ι → P → ℂ → ℂ, (∀ i ∈ s, pol i = D i) ∧
      (∀ i ∈ s, ∀ w ∈ E, pol (tw i) w = D i w) ∧
      ∀ i ∈ s, ∀ w ∈ T i, harmonicPairedParameter w (A i w) (if w ∈ E then B w else 0)
        (pol i w) (pol (tw i) w) (w ∈ E) := by
  have model i hi w hw := harmonic_quadratic_wd w _ _ _ _ _ _ (wd i hi w hw)
  let pol := fun i => if i ∈ s then D i else D (tw i)
  have keep (i) (hi : i ∈ s) : pol i = D i := if_pos hi
  have image (i) (hi : i ∈ s) (w) (hw : w ∈ E) : pol (tw i) w = D i w := by
    by_cases hj : tw i ∈ s
    · rw [keep _ hj]
      exact ((model i hi w (sub i hi hw)).2 hw hj).symm
    simp only [pol,if_neg hj,inv i]
  refine ⟨pol,keep,image,?_⟩
  intro i hi w hw
  rw [keep i hi]
  have hp := (model i hi w hw).1
  by_cases he : w ∈ E
  · rw [image i hi w he]
    exact hp
  obtain ⟨G,gr,fg,ρ,N,J,r,nil,eq,cap,hd,_⟩ := hp
  exact ⟨G,gr,fg,ρ,N,J,r,nil,eq,cap,hd,fun h => (he h).elim⟩

end QuadraticTwists.Hilbert.Hecke
