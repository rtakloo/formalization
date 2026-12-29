import HilbertHarmonicPatternRow

/-! §22, lines 5100–5112. Recover the local actions of a single character
on the diagonal idèles and compare the two twists on occurring classes. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel adelicMeas adelicBorel
  realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable trace_product_haar trace_product_right
local notation "P" => FinitePlace ℚ
local notation "W" => harmonicRatPlace
local notation "Y" => AdeleRing (𝓞 ℚ) ℚ
variable {D : ℤ} (hD : rationalFundamental D) (j : InfinitePlace ℚ)
    (Ξ : TraceGroup ℚ →* ℂ) (ψ : ∀ v : P, fieldAt v →*₀ ℂ)
    (tor : ∀ y : Yˣ, Ξ (mellinRepresentative y) = (harmonicIdeleClass hD j (y:mellinClass ℚ)).val)
    (det : ∀ v m, Ξ (harmonicInsert v m) = ψ v m.val.det)

include tor det in
theorem harmonic_component_value (v : P) (u : (fieldAt v)ˣ) :
    ∃ y : Yˣ, (∀ k, mellinRealUnit k y = 1) ∧ mellinFiniteUnit v y = u ∧
      (∀ k ≠ v, mellinFiniteUnit k y = 1) ∧
      ψ v u.val = (harmonicIdeleClass hD j (y:mellinClass ℚ)).val := by
  obtain ⟨y,hy,hv,ho⟩ := adjoint_local_idele v u
  let m : InvertibleAt v := ⟨!![u.val,0;0,1],by simp [Matrix.det_fin_two]⟩
  have hd : m.val.det = u.val := by simp [m,Matrix.det_fin_two]
  have eq : mellinRepresentative y = harmonicInsert v m := by
    apply Prod.ext
    · apply Subtype.ext
      funext k
      change localClass (mellinUnit (mellinFiniteUnit k y)) = (harmonicInsert v m).1 k
      by_cases hk : k = v
      · subst k
        rw [hv]
        have h : (harmonicInsert v m).1 v = pglAtHomeo v (projAt v m) :=
          Pi.mulSingle_eq_same (f:=fun i : P => LocalPGL (fieldAt i)) v _
        rw [h]
        change localClass (mellinUnit u) = localClass (detUnit m)
        exact congrArg localClass (Units.ext rfl)
      rw [ho k hk,mixed_mellin_one,map_one,harmonic_insert_other v m k hk]
    funext k
    change localClass (mellinUnit (mellinRealUnit k y)) = 1
    rw [hy,mixed_mellin_one,map_one]
  refine ⟨y,hy,hv,ho,?_⟩
  rw [← tor,eq,det,hd]

include tor det in
theorem harmonic_component_formulas :
    (∀ v (hd : ¬ (harmonicRatNorm v:ℤ) ∣ D),
      ψ v = harmonicRatUnram v (harmonic_rat_unit D hD v hd).unit) ∧
    (∀ p (hp : p ∈ D.natAbs.primeFactors),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      ∀ x, ψ (W p) x = harmonicPadicChar hD hp ((harmonic_completion (p:=p)).choose x)) := by
  constructor
  · intro v hd
    ext x
    by_cases hx : x = 0
    · rw [hx,map_zero,map_zero]
    obtain ⟨y,hy,hv,ho,e⟩ := harmonic_component_value hD j Ξ ψ tor det v (Units.mk0 x hx)
    have h := e.trans (harmonic_class_unramified hD j y v hd (by simp [hy]) ho)
    rw [hv] at h
    exact h
  intro p hp
  letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  intro x
  by_cases hx : x = 0
  · rw [hx,map_zero,map_zero,map_zero]
  obtain ⟨y,hy,hv,ho,e⟩ := harmonic_component_value hD j Ξ ψ tor det (W p) (Units.mk0 x hx)
  have h := e.trans (harmonic_class_ramified hD j y ⟨p,hp⟩ (by simp [hy]) ho)
  rw [hv] at h
  exact h

variable (M : ∀ v : P, TracePlace v (mixedTraceChar v) (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (V : ∀ v i, (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X (t v i))
    (act : ∀ v i m z, (M v).D.ρ (t v i) ((M v).H.e (projAt v m)) (V v i z) =
      Ξ (harmonicInsert v m) • V v i ((M v).D.ρ i ((M v).H.e (projAt v m)) z))

include tor det act in
theorem harmonic_occurring_agreement (v : P) (a b : (M v).D.Ω)
    (sep : ∀ i k, ∀ U : (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X k,
      (∀ g z, (M v).D.ρ k g (U z) = U ((M v).D.ρ i g z)) → i = k)
    (U : (M v).D.X a ≃ₗᵢ[ℂ] (M v).D.X b)
    (hu : ∀ (m : InvertibleAt v) (y : Yˣ), (∀ l, 0 < (mellinRealUnit l y).val) →
      (mellinFiniteUnit v y).val = m.val.det → (∀ l : P, l ≠ v → mellinFiniteUnit l y = 1) →
      ∀ z, (M v).D.ρ b ((M v).H.e (projAt v m)) (U z) =
        (harmonicIdeleClass hD j (y:mellinClass ℚ)).val • U ((M v).D.ρ a ((M v).H.e (projAt v m)) z)) :
    t v a = b := by
  apply sep _ _ ((V v a).symm.trans U)
  intro g z
  obtain ⟨m,rfl⟩ := harmonic_action_surj v (M v) g
  obtain ⟨x,rfl⟩ := (V v a).surjective z
  obtain ⟨y,hy,hv,ho,e⟩ := harmonic_component_value hD j Ξ ψ tor det v (Units.mk0 m.val.det m.prop)
  change ψ v m.val.det = _ at e
  rw [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply,
    hu m y (by simp [hy]) (congrArg Units.val hv) ho,act,det,e,map_smul,
    LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]

variable (N : ℕ)
local notation "S" => patternPrimes N D
local notation "E" => harmonicRatSupport N D
local notation "w₀" => (fun p : ↥(patternPrimes N D) => W (Subtype.val p))
local notation "l" => (fun v : P => N.factorization (harmonicRatNorm v))

include tor det act in
theorem harmonic_component_rows {ι : Type} (hN : Squarefree N)
    (σ : P → ℤˣ)
    (hb : ∀ p ∈ D.natAbs.primeFactors, (σ (W p):ℤ) = rationalUnitChar D p (-1))
    (hs : ∀ p ∈ S, (σ (W p):ℤ) = rationalKronecker D p)
    (A : ∀ v, MixedFamily v (M v)) (Z : ∀ v, HarmonicPatternLocal v (M v))
    (x : ∀ v, ι → (M v).D.Ω) (adm : ℕ → ι → Prop) (s : ℕ → Finset ι)
    (base : ∀ k i, i ∈ s k ↔ adm k i ∧ ∀ v, ((A v).label (x v i)).1 = l v)
    (u : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (U : ∀ v i, (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X (u v i))
    (hu : ∀ v i k, adm k i → ∀ (m : InvertibleAt v) (y : Yˣ),
      (∀ j, 0 < (mellinRealUnit j y).val) → (mellinFiniteUnit v y).val = m.val.det →
      (∀ j : P, j ≠ v → mellinFiniteUnit j y = 1) → ∀ z,
        (M v).D.ρ (u v (x v i)) ((M v).H.e (projAt v m)) (U v (x v i) z) =
          (harmonicIdeleClass hD j (y:mellinClass ℚ)).val •
            U v (x v i) ((M v).D.ρ (x v i) ((M v).H.e (projAt v m)) z))
    (tw : ι → ι)
    (ht : ∀ k i, adm k i → ∀ v, (A v).label (x v (tw i)) = (A v).label (u v (x v i))) :
    let L := fun v i => (A v).label (x v i)
    let lab := fun (_ : ℕ) i p => squarefreeUnit (L (w₀ p) i).2
    (∀ k i, adm k i → ∀ v, t v (x v i) = u v (x v i)) ∧
    ∀ e k i, i ∈ patternRow s lab e k ↔ harmonicOriginal E l (squarefreeSigns w₀ σ e)
      (fun _ => none) (fun _ => none) adm L (fun v a => L v (tw a)) k i := by
  intro L lab
  have eq (k i) (h : adm k i) (v) : t v (x v i) = u v (x v i) :=
    harmonic_occurring_agreement hD j Ξ ψ tor det M t V act v _ _ (Z v).sep
      (U v (x v i)) (hu v i k h)
  refine ⟨eq,?_⟩
  obtain ⟨un,ram⟩ := harmonic_component_formulas hD j Ξ ψ tor det
  have row := harmonic_pattern_row N D hN hD σ hb hs M A t (fun v => (Z v).irr) V
    (by intro v hd i m z; rw [act,det,un v hd])
    (by
      intro p hp
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      intro i m z
      rw [act,det,ram p hp]) x adm s base
  intro e k i
  refine (row e k i).trans ?_
  unfold harmonicOriginal
  apply and_congr_right
  intro hi
  apply and_congr_right
  intro _
  apply forall_congr'
  intro v
  have same : L v (tw i) = (A v).label (t v (x v i)) :=
    (ht k i hi v).trans (congrArg (A v).label (eq k i hi v).symm)
  exact iff_of_eq (congrArg (fun b => v ∈ E → harmonicPrescribe (squarefreeSigns w₀ σ e)
    (fun _ => none) (fun _ => none) v b (L v i)) same.symm)

end QuadraticTwists.Hilbert.Hecke

