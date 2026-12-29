import HilbertHarmonicCompletedEdges
import HilbertAdjointConductorCap
import HilbertAdjointNilpotent

/-! §29, lines 6879–6891. In the squarefree rational case the
Steinberg monodromy contributes exactly two to the adjoint conductor.
The real parameters come from Γℝ(s+1) Γℂ(s+k−1). -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Topology Finset Asymptotics Module
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

theorem harmonic_adjoint_rank {I : Type} (ρ : I → Mat) (inert : ∀ i, ρ i = 1)
    (N : Mat) (nil : IsNilpotent N) :
    finrank ℂ (adjointInertialTraceFree ρ N) = if N = 0 then 3 else 1 := by
  split
  · rename_i h
    subst N
    have eq : adjointInertialKernel ρ 0 = ⊤ := by
      ext X
      change ((∀ i, ρ i * X = X * ρ i) ∧ (0:Mat) * X = X * 0) ↔ _
      simp [inert]
    obtain ⟨e,_⟩ := adjoint_invariant_split (adjointInertialKernel ρ 0)
      (adjointInertialTraceFree ρ 0) (by rw [eq]; trivial) (fun _ => Iff.rfl)
    have dim := e.finrank_eq
    rw [finrank_prod,finrank_self,eq,finrank_top,finrank_matrix,finrank_self,Fintype.card_fin] at dim
    omega
  rename_i nz
  have eq : adjointInertialTraceFree ρ N = Submodule.span ℂ {N} := by
    apply le_antisymm
    · intro X hx
      obtain ⟨a,rfl⟩ := adjoint_nilpotent_line N X nil nz hx.2 hx.1.2
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    refine Submodule.span_le.mpr ?_
    rintro X (rfl : X = N)
    exact ⟨⟨fun i => by simp [inert],rfl⟩,(Matrix.isNilpotent_trace_of_isNilpotent nil).eq_zero⟩
  rw [eq,finrank_span_singleton nz]

/-- The local formula is the loss of inertia-fixed dimension under
monodromy. Extra places with zero monodromy do not change the product. -/
def harmonicSquarefreeFinite (N : ℕ) (Q : ℝ) : Prop :=
  ∃ (T : Finset ℕ) (e : ℕ → ℕ), N.primeFactors ⊆ T ∧ Q = ∏ p ∈ T, (p:ℝ)^e p ∧
    ∀ p ∈ T, ∃ (I : Type) (ρ : I → Mat) (U : Mat),
      (∀ i, ρ i = 1) ∧ IsNilpotent U ∧ (U ≠ 0 ↔ p ∈ N.primeFactors) ∧
      e p = finrank ℂ (adjointInertialTraceFree ρ 0) -
        finrank ℂ (adjointInertialTraceFree ρ U)

theorem harmonic_squarefree_finite {N : ℕ} (hN : Squarefree N) {Q : ℝ}
    (wd : harmonicSquarefreeFinite N Q) : Q = (N:ℝ)^2 := by
  obtain ⟨T,e,sub,rfl,data⟩ := wd
  have exponent (p) (hp : p ∈ T) : e p = if p ∈ N.primeFactors then 2 else 0 := by
    obtain ⟨I,ρ,U,hρ,nil,ne,he⟩ := data p hp
    rw [he,harmonic_adjoint_rank ρ hρ 0 (show IsNilpotent (0:Mat) from ⟨1,pow_one _⟩),
      harmonic_adjoint_rank ρ hρ U nil]
    by_cases hz : U = 0
    · simp [hz,mt ne.mpr (not_not.mpr hz)]
    simp [hz,ne.mp hz]
  rw [← prod_subset sub (fun p hp hn => by rw [exponent p hp,if_neg hn,pow_zero])]
  calc
    _ = ∏ p ∈ N.primeFactors, (p:ℝ)^2 :=
      prod_congr rfl fun p hp => by rw [exponent p (sub hp),if_pos hp]
    _ = (N:ℝ)^2 := by rw [prod_pow,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hN]

local notation "V" => InfinitePlace ℚ

theorem harmonic_real_conductor {Q B : ℝ} (hq : 0 ≤ Q) (cap : Q ≤ B)
    (c : ℝ) (hc : 0 ≤ c) (k : V → ℕ) (hk : ∀ v, 3 ≤ k v)
    (param : V → Fin 3 → ℝ)
    (shifts : ∀ v, param v = ![1,(k v:ℝ)-1,(k v:ℝ)]) :
    Q * (∏ v, ∏ i, (c + |param v i|)) ≤
      B * ((c+1)^3)^Fintype.card V * (∏ v, (k v:ℝ))^2 := by
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hq)
    (mul_le_mul_of_nonneg_right cap (by positivity))
  refine le_trans (le_of_eq ?_) (adjoint_arch_cap c hc k (fun v => le_trans (by decide) (hk v)))
  apply prod_congr rfl
  intro v _
  simp [shifts,Fin.prod_univ_succ,adjointArchCost,mul_assoc]

theorem harmonic_squarefree_arch {N : ℕ} (hN : Squarefree N) {Q : ℝ}
    (wd : harmonicSquarefreeFinite N Q) (c : ℝ) (hc : 0 ≤ c)
    (k : V → ℕ) (hk : ∀ v, 3 ≤ k v)
    (param : V → Fin 3 → ℝ)
    (shifts : ∀ v, param v = ![1,(k v:ℝ)-1,(k v:ℝ)]) :
    1 ≤ Q ∧ Q = (N:ℝ)^2 ∧
    Q * (∏ v, ∏ i, (c + |param v i|)) ≤
      (N:ℝ)^2 * ((c+1)^3)^Fintype.card V * (∏ v, (k v:ℝ))^2 := by
  rw [harmonic_squarefree_finite hN wd]
  have hn : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN.ne_zero
  refine ⟨one_le_pow₀ hn,rfl,?_⟩
  exact harmonic_real_conductor (sq_nonneg _) le_rfl c hc k hk param shifts

local notation "P" => FinitePlace ℚ
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel

theorem harmonic_conductor_edges {ι Λ : Type}
    (E : Finset P)
    (M : ∀ v : P, TracePlace v (mixedTraceChar v) (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (A : ∀ v, MixedFamily v (M v)) (x : ∀ v, ι → (M v).D.Ω)
    (s : ℕ → Finset ι) (K : ℕ → ℝ) (grow : Tendsto K atTop atTop)
    (weight : ℕ → V → ℕ) (size : ∀ k, ∏ v, (weight k v:ℝ) = K k)
    (hk : ∀ k v, 3 ≤ weight k v)
    (lift : ℕ → ι → Λ) (cusp : Λ → Prop) (central : Λ → ℝ → ℂ)
    (cond : Λ → ℝ) (full : Λ → ℂ → ℂ)
    (entire : ∀ u, cusp u → (∀ y : ℝ, 0 < y → central u y = 1) → Differentiable ℂ (full u))
    (N : ℕ) (hN : Squarefree N) (c : ℝ) (hc : 0 ≤ c)
    (completed : ∀ᶠ k in atTop,
      let a := fun i v => harmonicClassAlpha v (M v) (A v) (x v i)
      ∀ i ∈ s k, cusp (lift k i) →
        (∀ y : ℝ, 0 < y → central (lift k i) y = 1) ∧
        ∃ R : P → ℂ → ℂ, let f := full (lift k i)
        adjointDetModels E (fun v z => R v (adjointPrimePower v z)) ∧
        adjointDetRay E (a i) R f ∧
        ∃ (ε : ℂ) (Q H b : ℝ) (param : V → Fin 3 → ℝ),
        harmonicSquarefreeFinite N Q ∧ (∀ v, param v = ![1,(weight k v:ℝ)-1,(weight k v:ℝ)]) ∧
        cond (lift k i) = Q * (∏ v, ∏ j, (c + |param v j|)) ∧ ‖ε‖ = 1 ∧ 0 ≤ b ∧
        (∀ z : ℂ, -1 < z.re → z.re < 2 → ‖f z‖ ≤ H * Real.exp (b * ‖z‖^2)) ∧
        ∀ z : ℂ, z.re = -1 → z ≠ -1 →
          (Q:ℂ)^(z/2) * adjointGammaFactor (weight k) z * f z =
            ε * ((Q:ℂ)^((1-z)/2) * adjointGammaFactor (weight k) (1-z) * f (1-z))) :
    let C := (N:ℝ)^2 * ((c+1)^3)^Fintype.card V
    ∀ᶠ k in atTop,
      let a := fun i v => harmonicClassAlpha v (M v) (A v) (x v i)
      ∀ i ∈ s k, cusp (lift k i) →
        (∀ y : ℝ, 0 < y → central (lift k i) y = 1) ∧ cond (lift k i) ≤ C * (K k)^2 ∧
        ∃ R : P → ℂ → ℂ, let f := full (lift k i)
        adjointDetModels E (fun v z => R v (adjointPrimePower v z)) ∧
        adjointDetRay E (a i) (R) f ∧
        (∃ c < Real.pi/3, ∃ B₁, f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
          𝓟 (Complex.re ⁻¹' Set.Ioo (-1) 2)] fun z => Real.exp (B₁ * Real.exp (c * |z.im|))) ∧
        (∀ z : ℂ, z.re = 2 → ‖f z‖ ≤ (K k)^(6:ℝ)) ∧
        (∀ z : ℂ, z.re = -1 → ‖f z‖ ≤ (K k)^(6:ℝ) * (2+|z.im|)^(5*Fintype.card V)) := by
  intro C
  apply harmonic_squarefree_edges E M A x s K grow weight size hk lift cusp central cond full
    entire C ((N:ℝ)^2)
  filter_upwards [completed] with k data
  intro a i hi hu
  obtain ⟨cent,R,det,ray,ε,Q,H,b,param,wd,shifts,ac,unit,hb,ord,fe⟩ := data i hi hu
  obtain ⟨one,finite,cap⟩ := harmonic_squarefree_arch hN wd c hc (weight k) (hk k) param shifts
  rw [size] at cap
  exact ⟨cent,ac.le.trans cap,R,det,ray,ε,Q,H,b,unit,one,finite.le,hb,ord,fe⟩

end QuadraticTwists.Hilbert.Hecke
