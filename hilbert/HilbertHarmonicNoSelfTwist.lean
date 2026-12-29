import HilbertHarmonicPatternRow

/-! §29, lines 6840–6868, over ℚ. A prime dividing the discriminant
forces conductor at least two for the twist of any squarefree member.
The passage from dihedrality to a classified self-twist is separate. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

theorem harmonic_discriminant_prime {D : ℤ} (hD : rationalFundamental D) (ne : D ≠ 1) :
    D.natAbs.primeFactors.Nonempty := by
  apply Nat.nonempty_primeFactors.mpr
  rcases hD with ⟨h,_⟩ | ⟨d,rfl,h,_⟩ <;> omega

variable (M : ∀ v : FinitePlace ℚ, TracePlace v (mixedTraceChar v)
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (A : ∀ v, MixedFamily v (M v))
    (irr : ∀ v i, harmonicHilbertIrred (M v).D i)
    (a b : ∀ v, (M v).D.Ω)

/-- Only the ramified components of the determinant relation are required.
The character's unramified components and infinity type are immaterial. -/
def harmonicRamifiedTwist : Prop :=
  ∃ D : ℤ, ∃ hD : rationalFundamental D, D ≠ 1 ∧
    ∀ p (hp : p ∈ D.natAbs.primeFactors),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      let w := harmonicRatPlace p
      ∃ U : (M w).D.X (a w) ≃ₗᵢ[ℂ] (M w).D.X (b w),
        ∀ m z, (M w).D.ρ (b w) ((M w).H.e (projAt w m)) (U z) =
          harmonicPadicChar hD hp ((harmonic_completion (p:=p)).choose m.val.det) •
            U ((M w).D.ρ (a w) ((M w).H.e (projAt w m)) z)

include irr in
theorem harmonic_twist_deep_prime
    (ha : ∀ v, ((A v).label (a v)).1 ≤ 1)
    (tw : harmonicRamifiedTwist M a b) :
    ∃ p : ℕ, p.Prime ∧ 2 ≤ ((A (harmonicRatPlace p)).label (b (harmonicRatPlace p))).1 := by
  obtain ⟨D,hD,ne,ram⟩ := tw
  obtain ⟨p,hp⟩ := harmonic_discriminant_prime hD ne
  have prime := Nat.prime_of_mem_primeFactors hp
  letI : Fact p.Prime := ⟨prime⟩
  letI : NeZero (rationalModulus D p) :=
    ⟨by rw [rational_modulus_pow]; exact pow_ne_zero _ prime.ne_zero⟩
  obtain ⟨U,act⟩ := ram p hp
  have eq := (harmonic_gauss_actual_scalar M A a b hD hp U (by
    intro m z
    rw [← RingHom.map_det]
    exact act m z) (irr _) (ha _)).1
  have pos : 0 < rationalExponent D p := by unfold rationalExponent; split_ifs <;> decide
  refine ⟨p,prime,?_⟩
  rw [eq]
  omega

theorem harmonic_no_squarefree_twist (N : ℕ) (hN : Squarefree N)
    (L : ∀ v : FinitePlace ℚ, TracePlace v (mixedTraceChar v)
      (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (J : ∀ v, MixedFamily v (L v)) (simple : ∀ v i, harmonicHilbertIrred (L v).D i)
    (x y : ∀ v, (L v).D.Ω)
    (hx : ∀ v, ((J v).label (x v)).1 = N.factorization (harmonicRatNorm v))
    (hy : ∀ v, ((J v).label (y v)).1 = N.factorization (harmonicRatNorm v)) :
    ¬ harmonicRamifiedTwist L x y := by
  have small (v : FinitePlace ℚ) : N.factorization (harmonicRatNorm v) ≤ 1 := by
    by_cases h : harmonicRatNorm v ∣ N
    · exact (Nat.factorization_eq_one_of_squarefree hN (harmonic_rat_prime v) h).le
    rw [Nat.factorization_eq_zero_of_not_dvd h]
    decide
  intro tw
  obtain ⟨p,_,deep⟩ := harmonic_twist_deep_prime L J simple x y
    (fun v => (hx v).trans_le (small v)) tw
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (deep.trans ((hy _).trans_le (small _)))

/- The dihedral self-twist criterion and classification of quadratic
characters are inputs on the original indices. -/
include irr in
theorem harmonic_squarefree_dihedral_empty {ι Χ : Type} [One Χ]
    (N : ℕ) (hN : Squarefree N) (s : Finset ι) (x : ∀ v, ι → (M v).D.Ω)
    (level : ∀ i ∈ s, ∀ v, ((A v).label (x v i)).1 = N.factorization (harmonicRatNorm v))
    (dihedral : ι → Prop) (fixes : Χ → ι → Prop)
    (criterion : ∀ i ∈ s, dihedral i → ∃ χ : Χ, χ ≠ 1 ∧ fixes χ i)
    (classify : ∀ i ∈ s, ∀ χ : Χ, χ ≠ 1 → fixes χ i →
      harmonicRamifiedTwist M (fun v => x v i) (fun v => x v i)) :
    (∀ i ∈ s, ∀ χ : Χ, fixes χ i → χ = 1) ∧ s.filter dihedral = ∅ := by
  have trivial (i) (hi : i ∈ s) (χ : Χ) (h : fixes χ i) : χ = 1 := by
    by_contra ne
    exact harmonic_no_squarefree_twist N hN M A irr _ _ (level i hi) (level i hi)
      (classify i hi χ ne h)
  refine ⟨trivial,filter_eq_empty_iff.mpr ?_⟩
  intro i hi hd
  obtain ⟨χ,ne,h⟩ := criterion i hi hd
  exact ne (trivial i hi χ h)

end QuadraticTwists.Hilbert.Hecke
