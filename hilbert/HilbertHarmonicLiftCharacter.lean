import HilbertHarmonicSquarefreeLift
import HilbertHarmonicNoSelfTwist
import HilbertHarmonicRationalAction

/-! §29, lines 6840–6868 and 6889–6895. Character witnesses for
noncuspidality and equal lifts over ℚ. The Ramakrishnan theorem,
dihedral criterion and character classification remain inputs. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
local notation "P" => FinitePlace ℚ
local notation "Y" => AdeleRing (𝓞 ℚ) ℚ
local notation "Cχ" => mellinClass ℚ →* ℂˣ

variable (M : ∀ v : P, TracePlace v (mixedTraceChar v)
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (a b : ∀ v, (M v).D.Ω)

def harmonicLiftWitness (χ : Cχ) : Prop :=
  ∀ v, ∃ U : (M v).D.X (a v) ≃ₗᵢ[ℂ] (M v).D.X (b v),
    ∀ (m : InvertibleAt v) (y : Yˣ), (∀ l, 0 < (mellinRealUnit l y).val) →
      (mellinFiniteUnit v y).val = m.val.det → (∀ l : P, l ≠ v → mellinFiniteUnit l y = 1) →
      ∀ z, (M v).D.ρ (b v) ((M v).H.e (projAt v m)) (U z) =
        (χ (y:mellinClass ℚ)).val • U ((M v).D.ρ (a v) ((M v).H.e (projAt v m)) z)

theorem harmonic_lift_trivial
    (sep : ∀ v i k, ∀ U : (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X k,
      (∀ g z, (M v).D.ρ k g (U z) = U ((M v).D.ρ i g z)) → i = k)
    (tw : harmonicLiftWitness M a b 1) : ∀ v, a v = b v := by
  intro v
  obtain ⟨U,act⟩ := tw v
  apply sep v _ _ U
  intro g z
  obtain ⟨m,rfl⟩ := harmonic_action_surj v (M v) g
  obtain ⟨y,hy,hv,ho⟩ := adjoint_local_idele v (Units.mk0 m.val.det m.prop)
  simpa using act m y (by simp [hy]) (congrArg Units.val hv) ho z

theorem harmonic_lift_ramified (j : InfinitePlace ℚ) {D : ℤ}
    (hD : rationalFundamental D) (ne : D ≠ 1)
    (tw : harmonicLiftWitness M a b (harmonicIdeleClass hD j)) :
    harmonicRamifiedTwist M a b := by
  refine ⟨D,hD,ne,?_⟩
  intro p hp
  letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  obtain ⟨U,act⟩ := tw (harmonicRatPlace p)
  refine ⟨U,?_⟩
  intro m z
  obtain ⟨y,hy,hv,ho⟩ := adjoint_local_idele (harmonicRatPlace p) (Units.mk0 m.val.det m.prop)
  have e := harmonic_class_ramified hD j y ⟨p,hp⟩ (by simp [hy]) ho
  dsimp only at e
  rw [hv] at e
  rw [act m y (by simp [hy]) (congrArg Units.val hv) ho z,e]
  rfl

theorem harmonic_lift_quadratic (μ ν χ : Cχ) (same : μ = ν)
    (det : ∀ z, ν z = χ (z ^ 2) * μ z) : ∀ z, χ z ^ 2 = 1 := by
  intro z
  have h := det z
  rw [← same,map_pow] at h
  exact mul_right_cancel ((h.symm).trans (one_mul _).symm)

variable {ι Λ : Type}

theorem harmonic_lift_character (N : ℕ) (hN : Squarefree N)
    (A : ∀ v, MixedFamily v (M v)) (irr : ∀ v i, harmonicHilbertIrred (M v).D i)
    (sep : ∀ v i k, ∀ U : (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X k,
      (∀ g z, (M v).D.ρ k g (U z) = U ((M v).D.ρ i g z)) → i = k)
    (x : ∀ v, ι → (M v).D.Ω) (s : Finset ι)
    (level : ∀ i ∈ s, ∀ v, ((A v).label (x v i)).1 = N.factorization (harmonicRatNorm v))
    (mult : ∀ i ∈ s, ∀ k ∈ s, (∀ v, x v i = x v k) → i = k)
    (ω : ι → Cχ) (same : ∀ i ∈ s, ∀ k ∈ s, ω i = ω k)
    (j : InfinitePlace ℚ)
    (classify : ∀ χ : Cχ, Continuous χ → χ ≠ 1 → (∀ z, χ z ^ 2 = 1) →
      ∃ D : ℤ, ∃ hD : rationalFundamental D, D ≠ 1 ∧ χ = harmonicIdeleClass hD j)
    (lift : ι → Λ) (cusp : Λ → Prop)
    (self : ∀ i ∈ s, ¬ cusp (lift i) →
      ∃ χ : Cχ, Continuous χ ∧ χ ≠ 1 ∧ (∀ z, ω i z = χ (z ^ 2) * ω i z) ∧
        harmonicLiftWitness M (fun v => x v i) (fun v => x v i) χ)
    (ram : ∀ i ∈ s, ∀ k ∈ s, cusp (lift i) → cusp (lift k) → lift i = lift k →
      ∃ χ : Cχ, Continuous χ ∧ (∀ z, ω k z = χ (z ^ 2) * ω i z) ∧
        harmonicLiftWitness M (fun v => x v i) (fun v => x v k) χ) :
    (∀ i ∈ s, ¬ cusp (lift i) → harmonicRamifiedTwist M (fun v => x v i) (fun v => x v i)) ∧
    (∀ i ∈ s, ∀ k ∈ s, cusp (lift i) → cusp (lift k) → lift i = lift k →
      i ≠ k → harmonicRamifiedTwist M (fun v => x v i) (fun v => x v k)) ∧
    (∀ i ∈ s, cusp (lift i)) ∧ Set.InjOn lift (s : Set ι) := by
  have di (i) (hi : i ∈ s) (hn : ¬ cusp (lift i)) :
      harmonicRamifiedTwist M (fun v => x v i) (fun v => x v i) := by
    obtain ⟨χ,hc,ne,det,tw⟩ := self i hi hn
    obtain ⟨D,hD,hd,rfl⟩ := classify χ hc ne (harmonic_lift_quadratic _ _ χ rfl det)
    exact harmonic_lift_ramified M _ _ j hD hd tw
  have fiber (i) (hi : i ∈ s) (k) (hk : k ∈ s) (ci : cusp (lift i))
      (ck : cusp (lift k)) (eq : lift i = lift k) (ne : i ≠ k) :
      harmonicRamifiedTwist M (fun v => x v i) (fun v => x v k) := by
    obtain ⟨χ,hc,det,tw⟩ := ram i hi k hk ci ck eq
    have nt : χ ≠ 1 := by
      rintro rfl
      exact ne (mult i hi k hk (harmonic_lift_trivial M _ _ sep tw))
    obtain ⟨D,hD,hd,rfl⟩ := classify χ hc nt (harmonic_lift_quadratic _ _ χ (same i hi k hk) det)
    exact harmonic_lift_ramified M _ _ j hD hd tw
  exact ⟨di,fiber,harmonic_squarefree_injective N M A x s level (harmonicRamifiedTwist M)
    (harmonic_no_squarefree_twist N hN M A irr) lift cusp di fiber⟩

end QuadraticTwists.Hilbert.Hecke
