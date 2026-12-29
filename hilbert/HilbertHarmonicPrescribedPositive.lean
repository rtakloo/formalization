import HilbertHarmonicDivisibleQuarter

/-! §22, line 5096. Prescribe the original signs at every prime of N.
When N divides D the image signs are unchanged by all these choices. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
variable {ι : Type}

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 500000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel

local notation "P" => FinitePlace ℚ
variable (N : ℕ) (D : ℤ) (hN : Squarefree N) (hD : rationalFundamental D)
local notation "S" => patternPrimes N D
local notation "E" => harmonicRatSupport N D
local notation "ι₀" => (fun p : ↥S => harmonicRatPlace (Subtype.val p))
local notation "l" => (fun v : P => N.factorization (harmonicRatNorm v))


include hN in
theorem harmonic_prescribed_positive (dvd : (N:ℤ) ∣ D) (ε : ↥N.primeFactors → ℤˣ)
    (σ : P → ℤˣ)
    (hb : ∀ p ∈ D.natAbs.primeFactors, (σ (harmonicRatPlace p):ℤ) = rationalUnitChar D p (-1))
    (hs : ∀ p ∈ S, (σ (harmonicRatPlace p):ℤ) = rationalKronecker D p)
    (e : ↥S → ℤˣ)
    (phase : ∀ v, (harmonicImageLabel D v (l v)
      (squarefreeBool (Function.extend ι₀ e (fun _ => 1) v))).2 = squarefreeSigns ι₀ σ e v)
    (M : ∀ v : P, TracePlace v (mixedTraceChar v) (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (A : ∀ v, MixedFamily v (M v)) (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (r : P → ℕ) (data : ∀ v, harmonicRelativeInput v (M v) (A v) (t v) (r v))
    (ψ : ∀ v : P, fieldAt v →*₀ ℂ)
    (sq : ∀ v (x : (fieldAt v)ˣ), ψ v x.val ^ 2 = 1)
    (V : ∀ v i, (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X (t v i))
    (act : ∀ v i g z, (M v).D.ρ (t v i) (originalEquiv v (M v) g) (V v i z) =
      harmonicLocalDet ((ψ v).toMonoidHom.comp (Units.coeHom _)) (sq v) g •
        V v i ((M v).D.ρ i (originalEquiv v (M v) g) z))
    (un : ∀ v (hd : ¬ (harmonicRatNorm v:ℤ) ∣ D),
      ψ v = harmonicRatUnram v (harmonic_rat_unit D hD v hd).unit)
    (ram : ∀ p (hp : p ∈ D.natAbs.primeFactors),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      ∀ x, ψ (harmonicRatPlace p) x = harmonicPadicChar hD hp ((harmonic_completion (p:=p)).choose x))
    (x : ∀ v, ι → (M v).D.Ω) (adm : ℕ → ι → Prop) (s₀ : ℕ → Finset ι)
    (original : ∀ k i, i ∈ s₀ k ↔ adm k i ∧ ∀ v, ((A v).label (x v i)).1 = l v) :
    let L := fun v i => (A v).label (x v i)
    let T := fun v i => (A v).label (t v (x v i))
    let η := squarefreeSigns ι₀ σ e
    let old := harmonicLevelSigns N ε
    let U := fun v => {z | harmonicJointRule E l η old (fun _ => none) v
        (twistPair (A v).label (t v) z)}
    (∀ k i, i ∈ (s₀ k).filter (fun i => ∀ p : ↥N.primeFactors,
        squarefreeUnit (L (harmonicRatPlace p.val) i).2 = ε p) ↔
      harmonicOriginal E l η old (fun _ => none) adm L T k i) ∧
    (∀ v, (U v).Nonempty ∧ 0 < (M v).pl.real (U v)) ∧
    0 < ∏ v ∈ E, (M v).pl.real (U v) := by
  intro L T η old U
  letI : NeZero D.natAbs := ⟨by rcases hD with h|⟨d,rfl,h,_⟩ <;> omega⟩
  have localInputs := data
  choose χ₀ sq₀ sep cont exh fell irr bls maps using localInputs
  have tr (v i m z) : (M v).D.ρ (t v i) ((M v).H.e (projAt v m)) (V v i z) =
      ψ v m.val.det • V v i ((M v).D.ρ i ((M v).H.e (projAt v m)) z) := by
    have eq : originalEquiv v (M v) (pglAtHomeo v (projAt v m)) = (M v).H.e (projAt v m) := by
      change (M v).H.e ((pglAtHomeo v).symm (pglAtHomeo v _)) = _
      rw [Homeomorph.symm_apply_apply]
    have h := act v i (pglAtHomeo v (projAt v m)) z
    rw [eq] at h
    exact h
  have indexing := harmonic_pattern_row N D hN hD σ hb hs M A t irr V
    (fun v hd i m z => by rw [tr,un _ hd])
    (fun p hp i m z => by rw [tr,ram p hp]) x adm s₀ original
  let lab := fun (_ : ℕ) i p => squarefreeUnit (L (ι₀ p) i).2
  have row : ∀ k i, i ∈ s₀ k ↔
      harmonicOriginal E l η (fun _ => none) (fun _ => none) adm L T k i := by
    rw [← harmonic_divisible_row N D dvd s₀ lab e]
    exact indexing e
  constructor
  · intro k i
    rw [mem_filter,harmonic_prescribed_original N D hN hD ε η adm L T k i,row]
  have small (v : P) : l v ≤ 1 := by
    by_cases h : harmonicRatNorm v ∣ N
    · exact (Nat.factorization_eq_one_of_squarefree hN (harmonic_rat_prime v) h).le
    exact (Nat.factorization_eq_zero_of_not_dvd h).le.trans (Nat.zero_le _)
  let b := fun v => (old v).getD true
  have good (v) (hv : l v = 0) : b v = true := by
    have hp : harmonicRatNorm v ∉ N.primeFactors := by
      intro hm
      exact zero_ne_one (hv.symm.trans (Nat.factorization_eq_one_of_squarefree hN
        (harmonic_rat_prime v) (Nat.dvd_of_mem_primeFactors hm)))
    unfold b old harmonicLevelSigns
    rw [dif_neg hp]
    rfl
  have pos := harmonic_joint_positive hD M A t r data ψ sq V act un ram E l small b good
    old (fun _ => none) (fun v _ z hz => by simp [b,hz]) (by simp)
  have he : (fun v => (harmonicImageLabel D v (l v) (b v)).2) = η := by
    funext v
    refine Eq.trans ?_ (phase v)
    by_cases hd : harmonicRatNorm v ∈ D.natAbs.primeFactors
    · simp only [harmonicImageLabel,if_pos hd]
    have hn : ¬ harmonicRatNorm v ∣ N := by
      intro h
      have h' : (harmonicRatNorm v:ℤ) ∣ D := dvd_trans (by exact_mod_cast h : (harmonicRatNorm v:ℤ) ∣ N) dvd
      exact hd (Nat.mem_primeFactors.mpr ⟨harmonic_rat_prime v,
        by simpa using Int.natAbs_dvd_natAbs.mpr h',NeZero.ne _⟩)
    have out : v ∉ Set.range ι₀ := by
      rintro ⟨p,_⟩
      exact not_nonempty_iff_eq_empty.mpr (harmonic_divisible_empty N D dvd) ⟨p.val,p.property⟩
    rw [good v (Nat.factorization_eq_zero_of_not_dvd hn),Function.extend_apply' _ _ _ out]
    rfl
  dsimp only at pos
  rw [he] at pos
  exact pos

end QuadraticTwists.Hilbert.Hecke
