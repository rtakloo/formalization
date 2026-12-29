import HilbertAdjointTrivialZero
import HilbertHarmonicSquarefreeLift

/-! §29, lines 6879–6919 and 6935–6939. Uniform estimates on the
two boundary lines of the adjoint strip from the completed equation.
The finite conductor and analytic conductor have separate bounds. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Topology Finset Asymptotics
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

section
variable {F : Type} [Field F] [NumberField F]

theorem harmonic_completed_edges {V : Type} [Fintype V] [Nonempty V]
    (E : Finset (FinitePlace F))
    (a : FinitePlace F → ℂˣ) (ha : ∀ w ∉ E, ‖(a w:ℂ)‖ = 1)
    (D : FinitePlace F → ℂ → ℂ)
    (models : adjointDetModels E (fun w s => D w (adjointPrimePower w s)))
    (k : V → ℕ) (hk : ∀ v, 3 ≤ k v) (full : ℂ → ℂ) (hf : Differentiable ℂ full)
    (ray : adjointDetRay E a D full)
    (ε : ℂ) (hε : ‖ε‖ = 1) (N K : ℝ) (weight : ∏ v, (k v:ℝ) = K)
    (hN : 1 ≤ N) (cap : N ≤ K)
    (large : Real.exp (adjointLogCap E 2) * (4/3:ℝ)^(E.card*3) ≤ K)
    (fe : ∀ s : ℂ, s.re = -1 → s ≠ -1 →
      (N:ℂ)^(s/2) * adjointGammaFactor k s * full s =
        ε * ((N:ℂ)^((1-s)/2) * adjointGammaFactor k (1-s) * full (1-s)))
    (C c : ℝ) (hc : 0 ≤ c)
    (order : ∀ z : ℂ, -1 < z.re → z.re < 2 → ‖full z‖ ≤ C * Real.exp (c * ‖z‖^2)) :
    (∃ b < Real.pi/3, ∃ B, full =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
      𝓟 (Complex.re ⁻¹' Set.Ioo (-1) 2)] fun z => Real.exp (B * Real.exp (b * |z.im|))) ∧
    (∀ z : ℂ, z.re = 2 → ‖full z‖ ≤ K^(6:ℝ)) ∧
    (∀ z : ℂ, z.re = -1 → ‖full z‖ ≤ K^(6:ℝ) * (2+|z.im|)^(5 * Fintype.card V)) := by
  obtain ⟨β,hb,hm,hr,_⟩ := adjoint_det_ray_table E a D full models ha ray
  have right (z : ℂ) (hz : z.re = 2) : ‖full z‖ ≤ K :=
    (adjoint_full_right_edge E a ha β hb full z hz
      (adjoint_ray_product E ha hb hm hf hr z (by rw [hz]; norm_num))).trans large
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hK := hN.trans cap
  have hK0 : 0 < K := hN0.trans_le cap
  have quotient : ∀ s : ℂ, s.re = -1 → full s = ε * (N:ℂ)^(1/2 - s) *
      (∏ v, adjointGammaQuotient (k v) s) * full (1-s) := by
    intro s hs
    by_cases h : s = -1
    · have z0 := adjoint_trivial_zero k hk full hf.continuous ε hε N hN0 _ right fe
      have q0 : adjointGammaQuotient (k (Classical.arbitrary V)) (-1) = 0 := by
        have b := adjoint_gamma_quotient_sq (k (Classical.arbitrary V))
          (hk (Classical.arbitrary V)) 0
        rw [show (-1 + ((0:ℝ):ℂ)*Complex.I) = -1 by simp,abs_zero,zero_mul] at b
        exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (le_antisymm b (by positivity)))
      rw [h,z0,Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary V)) q0,mul_zero,zero_mul]
    · exact adjoint_fe_quotient k hk full ε N hN0 s hs h (fe s hs h)

  refine ⟨strip_order_of_quadratic full C c hc order,?_,?_⟩
  · intro z hz
    exact (right z hz).trans ((Real.rpow_one K).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le hK (by norm_num)))
  have gamma (z : ℂ) (hz : z.re = -1) :
      ‖∏ v, adjointGammaQuotient (k v) z‖ ≤ K^3 * (2+|z.im|)^(5*Fintype.card V) := by
    simpa only [weight] using adjoint_gamma_product k hk z hz
  have hn : N^(3/2:ℝ) ≤ K^2 :=
    calc
      _ ≤ N^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
      _ = N^2 := Real.rpow_two _
      _ ≤ K^2 := pow_le_pow_left₀ hN0.le cap 2
  intro z hz
  refine (adjoint_left_edge full full _ ε hε N K (K^3) hN0 _ quotient right gamma z hz).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ K*K^3)).trans_eq ?_
  rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  ring

end

local notation "P" => FinitePlace ℚ
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel

theorem harmonic_squarefree_edges {ι Λ V : Type} [Fintype V] [Nonempty V]
    (E : Finset P)
    (M : ∀ v : P, TracePlace v (mixedTraceChar v) (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (A : ∀ v, MixedFamily v (M v)) (x : ∀ v, ι → (M v).D.Ω)
    (s : ℕ → Finset ι) (K : ℕ → ℝ) (grow : Tendsto K atTop atTop)
    (weight : ℕ → V → ℕ) (size : ∀ k, ∏ v, (weight k v:ℝ) = K k)
    (hk : ∀ k v, 3 ≤ weight k v)
    (lift : ℕ → ι → Λ) (cusp : Λ → Prop) (central : Λ → ℝ → ℂ)
    (cond : Λ → ℝ) (full : Λ → ℂ → ℂ)
    (entire : ∀ u, cusp u → (∀ y : ℝ, 0 < y → central u y = 1) → Differentiable ℂ (full u))
    (C B : ℝ)
    (completed : ∀ᶠ k in atTop,
      let a := fun i v => harmonicClassAlpha v (M v) (A v) (x v i)
      ∀ i ∈ s k, cusp (lift k i) →
        (∀ y : ℝ, 0 < y → central (lift k i) y = 1) ∧ cond (lift k i) ≤ C * (K k)^2 ∧
        ∃ R : P → ℂ → ℂ, let f := full (lift k i)
        adjointDetModels E (fun v z => R v (adjointPrimePower v z)) ∧
        adjointDetRay E (a i) R f ∧
        ∃ (ε : ℂ) (N H b : ℝ), ‖ε‖ = 1 ∧ 1 ≤ N ∧ N ≤ B ∧ 0 ≤ b ∧
        (∀ z : ℂ, -1 < z.re → z.re < 2 → ‖f z‖ ≤ H * Real.exp (b * ‖z‖^2)) ∧
        ∀ z : ℂ, z.re = -1 → z ≠ -1 →
          (N:ℂ)^(z/2) * adjointGammaFactor (weight k) z * f z =
            ε * ((N:ℂ)^((1-z)/2) * adjointGammaFactor (weight k) (1-z) * f (1-z))) :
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
  filter_upwards [completed,grow.eventually (eventually_ge_atTop B),
    grow.eventually (eventually_ge_atTop (Real.exp (adjointLogCap E 2) *
      (4/3:ℝ)^(E.card*3)))] with k data cap large
  intro a i hi hc
  obtain ⟨cent,ac,R,model,ray,ε,N,H,b,he,hn,hB,hb,ord,fe⟩ := data i hi hc
  have unit (v : P) (_ : v ∉ E) : ‖(a i v:ℂ)‖ = 1 := by
    dsimp only [a,harmonicClassAlpha]
    split
    · rename_i h
      exact (harmonic_class_spherical v (M v) (A v) (x v i) h).choose_spec.1
    simp
  exact ⟨cent,ac,R,model,ray,harmonic_completed_edges E (a i) unit R model (weight k) (hk k)
    (full (lift k i)) (entire _ hc cent) ray ε he N (K k) (size k) hn (hB.trans cap)
    large fe H b hb ord⟩

end QuadraticTwists.Hilbert.Hecke
