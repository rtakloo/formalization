import HilbertHarmonicIdeleCharacter
import HilbertHarmonicSmoothIrreducible
import HilbertHarmonicIndexedTwist

/-! §22, lines 5035–5043 and 5100–5112. Project the global determinant
twist between local slices. The original new line and irreducibility
normalize this projection to an equivalence even at ramified places. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable trace_product_haar trace_product_right
  localMeas localBorel localProper hHaar adelicMeas adelicBorel
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 850000
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d) (D : MixedFamily w L)
local notation "g" => fun m => L.H.e (projAt w m)
local notation "ρ" => L.D.ρ

theorem harmonic_action_surj (k : L.D.G) : ∃ m : InvertibleAt w, g m = k := by
  obtain ⟨x,rfl⟩ := (originalEquiv w L).surjective k
  obtain ⟨m,rfl⟩ := pglAt_surj w x
  refine ⟨m,?_⟩
  change L.H.e _ = L.H.e ((pglAtHomeo w).symm (pglAtHomeo w _))
  rw [Homeomorph.symm_apply_apply]

theorem harmonic_action_normalize (a b : L.D.Ω)
    (ia : harmonicHilbertIrred L.D a) (ib : harmonicHilbertIrred L.D b)
    (T : L.D.X a →L[ℂ] L.D.X b) (hn : T (oldVector (D.family.table a).table 0) ≠ 0)
    (c : InvertibleAt w → ℂ) (hs : ∀ m, c m ^ 2 = 1)
    (ht : ∀ m x, T (ρ a (g m) x) = c m • ρ b (g m) (T x)) :
    ∃ V : L.D.X a ≃ₗᵢ[ℂ] L.D.X b, ∀ m x, ρ b (g m) (V x) = c m • V (ρ a (g m) x) := by
  let U := (adjoint T).comp T
  have comm (k : L.D.G) (x) : U (ρ a k x) = ρ a k (U x) := by
    obtain ⟨m,rfl⟩ := harmonic_action_surj w L k
    apply ext_inner_left ℂ
    intro y
    obtain ⟨z,rfl⟩ := (ρ a (g m)).surjective y
    refine Eq.trans ?_ (ambient_unitary w L.D L.ψ L.P L.h L.H a (g m) z (U x)).symm
    change ⟪_,adjoint T (T _)⟫_ℂ = ⟪z,adjoint T (T x)⟫_ℂ
    rw [adjoint_inner_right,adjoint_inner_right,ht,ht]
    rcases sq_eq_one_iff.mp (hs m) with h|h <;>
      simp only [h,one_smul,neg_smul,inner_neg_left,inner_neg_right,neg_neg] <;>
      exact ambient_unitary w L.D L.ψ L.P L.h L.H b (g m) (T z) (T x)
  let u := oldVector (D.family.table a).table 0
  obtain ⟨hu,hfix,hline⟩ := harmonic_new_line w L D a _ rfl
  obtain ⟨r,hr⟩ := hline (U u) (by
    intro k hk
    rw [← comm]
    exact congrArg U (hfix k hk))
  let M := U - r • ContinuousLinearMap.id ℂ (L.D.X a)
  have mem (x) : x ∈ LinearMap.ker M.toLinearMap ↔ U x = r • x := sub_eq_zero
  have all : LinearMap.ker M.toLinearMap = ⊤ := by
    apply ia
    · intro h
      have h₁ := (mem u).mpr hr.symm
      rw [h,Submodule.mem_bot] at h₁
      exact hu h₁
    · exact isClosed_eq M.continuous (continuous_const (y:=(0:L.D.X a)))
    intro k x hx
    rw [mem,comm,(mem x).mp hx,map_smul]
  have ns (x) : ‖T x‖ ^ 2 = ‖r‖ * ‖x‖ ^ 2 := by
    have he : ⟪T x,T x⟫_ℂ = r * ⟪x,x⟫_ℂ := by
      rw [← adjoint_inner_right,← inner_smul_right]
      exact congrArg (fun y => ⟪x,y⟫_ℂ) ((mem x).mp (by rw [all]; trivial))
    simpa [inner_self_eq_norm_sq_to_K,norm_mul,norm_pow] using congrArg norm he
  have hr0 : r ≠ 0 := by
    intro h
    have e := ns u
    rw [h,norm_zero,zero_mul] at e
    exact hn (norm_eq_zero.mp (sq_eq_zero_iff.mp e))
  let d₀ := Real.sqrt ‖r‖
  have hd : 0 < d₀ := Real.sqrt_pos.mpr (norm_pos_iff.mpr hr0)
  let V : L.D.X a →ₗᵢ[ℂ] L.D.X b :=
    { toLinearMap := (d₀:ℂ)⁻¹ • T.toLinearMap
      norm_map' := by
        intro x
        change ‖(d₀:ℂ)⁻¹ • T x‖ = _
        rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,
          mul_comm,← div_eq_mul_inv,div_eq_iff hd.ne',mul_comm _ d₀]
        apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hd.le (norm_nonneg _))).mp
        rw [mul_pow,ns,show d₀^2 = ‖r‖ from Real.sq_sqrt (norm_nonneg _)] }
  have eq (m) (x) : ρ b (g m) (V x) = V (c m • ρ a (g m) x) := by
    change ρ b (g m) ((d₀:ℂ)⁻¹ • T x) = (d₀:ℂ)⁻¹ • T (c m • ρ a (g m) x)
    rw [map_smul,map_smul,ht,smul_smul (c m) (c m),← sq,hs,one_smul]
  have sur : LinearMap.range V.toLinearMap = ⊤ := by
    apply ib
    · intro h
      have hv : V u ∈ LinearMap.range V.toLinearMap := ⟨u,rfl⟩
      rw [h,Submodule.mem_bot] at hv
      exact hu (V.injective (hv.trans (map_zero _).symm))
    · exact V.isometry.isClosedEmbedding.isClosed_range
    rintro k _ ⟨x,rfl⟩
    obtain ⟨m,rfl⟩ := harmonic_action_surj w L k
    exact ⟨_,(eq m x).symm⟩
  refine ⟨LinearIsometryEquiv.ofSurjective V (LinearMap.range_eq_top.mp sur),fun m x => ?_⟩
  exact (eq m x).trans (map_smul V _ _)

variable [Countable F] [IsTotallyReal F]
    (μ : Measure (FinitePGL F)) (ν : InfinitePlace F → Measure RealPGL)
    [μ.IsHaarMeasure] [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume μ ν)
local notation "R" => traceRight μ ν
local notation "I" => harmonicInsert w

include D in
theorem harmonic_action_project {ι : Type} (C : Submodule ℂ H) (Q : ι → Submodule ℂ H)
    (B : HarmonicSpectrum R C Q) (i j : ι) (a b : L.D.Ω)
    (ia : harmonicHilbertIrred L.D a) (ib : harmonicHilbertIrred L.D b)
    (ha : harmonicHasSlice w L μ ν (Q i) a) (hb : harmonicHasSlice w L μ ν (Q j) b)
    (U : H ≃ₗᵢ[ℂ] H) (hu : ∀ z ∈ Q i, U z ∈ Q j)
    (c : InvertibleAt w → ℂ) (hs : ∀ m, c m ^ 2 = 1)
    (tr : ∀ m z, R (I m) (U z) = c m • U (R (I m) z)) :
    ∃ V : L.D.X a ≃ₗᵢ[ℂ] L.D.X b, ∀ m x, ρ b (g m) (V x) = c m • V (ρ a (g m) x) := by
  obtain ⟨A,ain,ha⟩ := ha
  obtain ⟨Z,zin,hz⟩ := hb
  have hn : Z (L.h b) ≠ 0 := by
    intro h
    have e := Z.injective (h.trans (map_zero Z).symm)
    have he := L.H.unit b
    simp [e] at he
  obtain ⟨J,hJ,ht⟩ := harmonic_slice_total w μ ν L b Z.toContinuousLinearMap hz
    (Q j) (B.closed j) (B.inv j) (B.irr j) _ (zin _) hn
  let u := oldVector (D.family.table a).table 0
  have hA : U (A u) ≠ 0 := by
    intro h
    have e := U.injective (h.trans (map_zero U).symm)
    exact (harmonic_new_line w L D a _ rfl).1 (A.injective (e.trans (map_zero A).symm))
  obtain ⟨T,hT,hT'⟩ := harmonic_find_slice J _ hA (ht (hu _ (ain _)))
  let Y := U.toContinuousLinearEquiv.toContinuousLinearMap.comp A.toContinuousLinearMap
  refine harmonic_action_normalize w L D a b ia ib ((adjoint T).comp Y) hT' c hs ?_
  intro m x
  refine harmonic_slice_project T Y (R (I m)) (ρ a (g m)) (ρ b (g m))
    (ambient_unitary w L.D L.ψ L.P L.h L.H b (g m)) (c m) ?_ (hJ T hT m) x
  intro z
  change U (A _) = c m • R _ (U (A z))
  rw [ha,tr,smul_smul,← sq,hs,one_smul]

section Rational
local notation "P" => FinitePlace ℚ
local notation "A" => AdeleRing (𝓞 ℚ) ℚ
local notation "W" => harmonicRatPlace
variable {E : ℤ} (hE : rationalFundamental E) (j : InfinitePlace ℚ)
local notation "χ" => harmonicIdeleClass hE j

theorem harmonic_rational_components :
    ∃ (Ξ : TraceGroup ℚ →* ℂ) (ψ : ∀ v : P, fieldAt v →*₀ ℂ),
      Continuous Ξ ∧ (∀ x, Ξ x ^ 2 = 1) ∧
      (∀ x ∈ (diagonalPGL ℚ).range, Ξ x = 1) ∧
      (∀ y : Aˣ, Ξ (mellinRepresentative y) = (χ (y:mellinClass ℚ)).val) ∧
      (∀ y : Aˣ, (∀ v, mellinFiniteUnit v y = 1) →
        Ξ (mellinRepresentative y) = if 0 < (mellinRealUnit j y).val then 1 else (E.sign:ℂ)) ∧
      (∀ v m, Ξ (harmonicInsert v m) = ψ v m.val.det) ∧
      (∀ v (hd : ¬ (harmonicRatNorm v:ℤ) ∣ E),
        ψ v = harmonicRatUnram v (harmonic_rat_unit E hE v hd).unit) ∧
      (∀ r : E.natAbs.primeFactors,
        letI : Fact r.val.Prime := ⟨Nat.prime_of_mem_primeFactors r.property⟩
        ∀ x, ψ (W r.val) x = harmonicPadicChar hE r.property
          ((harmonic_completion (p:=r.val)).choose x)) ∧
      ∀ (v : P) (y : Aˣ), (∀ k, 0 < (mellinRealUnit k y).val) →
        (∀ k : P, k ≠ v → mellinFiniteUnit k y = 1) →
        ψ v (mellinFiniteUnit v y).val = (χ (y:mellinClass ℚ)).val := by
  obtain ⟨Ξ,ψ,hc,hs,hΓ,hdiag,hdet,_,_,he⟩ :=
    harmonic_determinant_character χ (harmonic_idele_class_sq hE j)
      (E.natAbs.primeFactors.image W) (harmonicRay E) (harmonic_ray_support (D:=E))
      (harmonic_idele_ray hE j)
  refine ⟨Ξ,ψ,hc,hs,hΓ,hdiag,fun y hy => (hdiag y).trans
    (harmonic_class_infinity hE j y hy),hdet,?_,?_,he⟩
  · intro v hd
    ext x
    by_cases hx : x = 0
    · rw [hx,map_zero,map_zero]
    obtain ⟨y,hy,hv,ho⟩ := adjoint_local_idele v (Units.mk0 x hx)
    have hp : ∀ k, 0 < (mellinRealUnit k y).val := by simp [hy]
    have h := (he v y hp ho).trans (harmonic_class_unramified hE j y v hd (hp j) ho)
    rw [hv] at h
    exact h
  intro r
  letI : Fact r.val.Prime := ⟨Nat.prime_of_mem_primeFactors r.property⟩
  intro x
  by_cases hx : x = 0
  · rw [hx,map_zero,map_zero,map_zero]
  obtain ⟨y,hy,hv,ho⟩ := adjoint_local_idele (W r.val) (Units.mk0 x hx)
  have hp : ∀ k, 0 < (mellinRealUnit k y).val := by simp [hy]
  have h := (he _ y hp ho).trans (harmonic_class_ramified hE j y r (hp j) ho)
  rw [hv] at h
  exact h


variable (μ₀ : Measure (FinitePGL ℚ)) (ν₀ : InfinitePlace ℚ → Measure RealPGL)
  [μ₀.IsHaarMeasure] [∀ v, (ν₀ v).IsHaarMeasure]
local notation "H₀" => Lp ℂ 2 (traceVolume μ₀ ν₀)
local notation "R₀" => traceRight μ₀ ν₀

/-- The twist of a realized local class is chosen once, independently
of weight and global index. Outside the realized classes the extension
is the identity and no intertwining assertion is made. -/
theorem harmonic_rational_action {ι : Type} (Q : ι → Submodule ℂ H₀)
    (ξ : Measure A) (S : Set A)
    (B : HarmonicSpectrum R₀ (harmonicCuspSpace μ₀ ν₀ ξ S) Q)
    {τ₀ : ∀ v : P, fieldAt v → ℂ} {d₀ : P → ℕ}
    (M : ∀ v, TracePlace v (τ₀ v) (d₀ v)) (J : ∀ v, MixedFamily v (M v))
    (σ : ∀ v, ι → (M v).D.Ω)
    (slices : ∀ v i k, harmonicWeight μ₀ ν₀ (Q i) k →
      harmonicHasSlice v (M v) μ₀ ν₀ (Q i) (σ v i))
    (irr : ∀ v i k, harmonicWeight μ₀ ν₀ (Q i) k → harmonicHilbertIrred (M v).D (σ v i)) :
    let wt := fun k i => harmonicWeight μ₀ ν₀ (Q i) k
    ∃ (tw : ι → ι) (f : TraceQuotient ℚ → ℂ) (U : H₀ ≃ₗᵢ[ℂ] H₀)
      (ψ : ∀ v : P, fieldAt v →*₀ ℂ)
      (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
      (V : ∀ v a, (M v).D.X a ≃ₗᵢ[ℂ] (M v).D.X (t v a)),
      Function.Involutive tw ∧ Function.Involutive U ∧
      (∀ i z, U z ∈ Q (tw i) ↔ z ∈ Q i) ∧
      (∀ z, ∀ᵐ y ∂traceVolume μ₀ ν₀, U z y = f y * z y) ∧
      (∀ y : Aˣ, f (leftProjection (diagonalPGL ℚ).range (mellinRepresentative y)) =
        (χ (y:mellinClass ℚ)).val) ∧
      (∀ k i, wt k i ↔ wt k (tw i)) ∧
      (∀ v (hd : ¬ (harmonicRatNorm v:ℤ) ∣ E),
        ψ v = harmonicRatUnram v (harmonic_rat_unit E hE v hd).unit) ∧
      (∀ r : E.natAbs.primeFactors,
        letI : Fact r.val.Prime := ⟨Nat.prime_of_mem_primeFactors r.property⟩
        ∀ x, ψ (W r.val) x = harmonicPadicChar hE r.property
          ((harmonic_completion (p:=r.val)).choose x)) ∧
      (∀ v m z, R₀ (harmonicInsert v m) (U z) = ψ v m.val.det • U (R₀ (harmonicInsert v m) z)) ∧
      (∀ v i k, wt k i → ∀ m z,
        (M v).D.ρ (t v (σ v i)) ((M v).H.e (projAt v m)) (V v (σ v i) z) =
          ψ v m.val.det • V v (σ v i) ((M v).D.ρ (σ v i) ((M v).H.e (projAt v m)) z)) ∧
      (∀ v i k, wt k i → ∀ (m : InvertibleAt v) (y : Aˣ),
        (∀ l, 0 < (mellinRealUnit l y).val) → (mellinFiniteUnit v y).val = m.val.det →
        (∀ l : P, l ≠ v → mellinFiniteUnit l y = 1) → ∀ z,
        (M v).D.ρ (t v (σ v i)) ((M v).H.e (projAt v m)) (V v (σ v i) z) =
          (χ (y:mellinClass ℚ)).val • V v (σ v i) ((M v).D.ρ (σ v i) ((M v).H.e (projAt v m)) z)) ∧
      (∀ v a, (∃ i k, wt k i ∧ σ v i = a) → ∃ i k, wt k i ∧ σ v i = t v a) ∧
      (∀ v a, (¬ ∃ i k, wt k i ∧ σ v i = a) → t v a = a) ∧
      (∀ k i, wt k i → ∀ v, (J v).label (σ v (tw i)) = (J v).label (t v (σ v i))) ∧
      ∀ k i, wt k i → ∀ v, ¬ (harmonicRatNorm v:ℤ) ∣ E →
        ((J v).label (σ v (tw i))).1 = ((J v).label (σ v i)).1 := by
  intro wt
  obtain ⟨Ξ,ψ,hc,hs,hΓ,hdiag,_,hdet,unram,ram,he⟩ := harmonic_rational_components hE j
  obtain ⟨f,U,hf,hl,hi,ht,tr,_⟩ := harmonic_automorphic_twist (diagonalPGL ℚ).range
    (μ₀.prod (Measure.pi ν₀)) Ξ hc hs hΓ
  obtain ⟨tw,htw,hm,_⟩ := harmonic_summand_involution μ₀ ν₀ ξ S Q B Ξ hs f hf hl U hi ht tr
  have transfer (k i) := harmonic_weight_transfer μ₀ ν₀ (Q i) (Q (tw i)) k Ξ hs U
    (fun z => (hm i z).mpr) tr
  have act (v) (m : InvertibleAt v) (z) :
      R₀ (harmonicInsert v m) (U z) = ψ v m.val.det • U (R₀ (harmonicInsert v m) z) := by
    rw [← hdet]; exact tr _ _
  have chooseAt (v) (a : (M v).D.Ω) :
      ∃ (b : (M v).D.Ω) (V : (M v).D.X a ≃ₗᵢ[ℂ] (M v).D.X b),
        ((∃ i k, wt k i ∧ σ v i = a) → ∃ i k, wt k i ∧ σ v i = b) ∧
        ((¬ ∃ i k, wt k i ∧ σ v i = a) → b = a) ∧
        ((∃ i k, wt k i ∧ σ v i = a) → ∀ m z,
          (M v).D.ρ b ((M v).H.e (projAt v m)) (V z) =
            ψ v m.val.det • V ((M v).D.ρ a ((M v).H.e (projAt v m)) z)) := by
    by_cases h : ∃ i k, wt k i ∧ σ v i = a
    · obtain ⟨i,k,hk,rfl⟩ := h
      have hk' := transfer k i hk
      obtain ⟨V,hV⟩ := harmonic_action_project v (M v) (J v) μ₀ ν₀ _ Q B i (tw i)
        _ _ (irr v i k hk) (irr v _ k hk') (slices v i k hk) (slices v _ k hk')
        U (fun z => (hm i z).mpr) (fun m => ψ v m.val.det)
        (fun m => by change ψ v m.val.det ^ 2 = 1; rw [← hdet]; exact hs _) (act v)
      exact ⟨_,V,fun _ => ⟨tw i,k,hk',rfl⟩,fun e => (e ⟨i,k,hk,rfl⟩).elim,fun _ => hV⟩
    exact ⟨a,LinearIsometryEquiv.refl ℂ _,fun e => e,fun _ => rfl,fun e => (h e).elim⟩
  choose t V occurs inactive hV using chooseAt
  have loc (v i k) (hk : wt k i) := hV v (σ v i) ⟨i,k,hk,rfl⟩
  refine ⟨tw,f,U,ψ,t,V,htw,hi,hm,ht,fun y => (hl _).trans (hdiag y),
    fun k i => ⟨transfer k i,fun hk => by simpa only [htw i] using transfer k (tw i) hk⟩,
    unram,ram,act,loc,?_,occurs,inactive,?_,?_⟩
  · intro v i k hk m y hy hv ho z
    rw [← he v y hy ho,hv]
    exact loc v i k hk m z
  · intro k i hk v
    apply harmonic_label_detect v (M v) (J v)
    intro r s
    have hh := harmonic_twist_profile v (M v) (J v) μ₀ ν₀ _ Q B i (tw i)
      _ _ (ψ v) U (hm i) (act v) (slices v i k hk) (slices v _ k (transfer k i hk))
    exact (hh r s).symm.trans (harmonic_local_twist_witness v (M v) (J v) _ _
      (ψ v) (V v (σ v i)) (loc v i k hk) r s)
  intro k i hk v hd
  have hh := harmonic_twist_profile v (M v) (J v) μ₀ ν₀ _ Q B i (tw i)
    _ _ (ψ v) U (hm i) (act v) (slices v i k hk) (slices v _ k (transfer k i hk))
  rw [unram v hd] at hh
  obtain ⟨h₁,h₂,_⟩ := harmonic_rat_unram v (harmonic_rat_unit E hE v hd).unit
  exact (harmonic_unramified_profile v (M v) (J v) _ _ _ h₁ h₂ hh).1


/-- On the exact arithmetic support, the packet comparison requires
local models and their untwisted slices. The twist map is an output.
The analytic hypotheses concern only the summands that occur. -/
theorem harmonic_rational_index_action {ι : Type} (Q : ι → Submodule ℂ H₀)
    (ξ : Measure A) (S : Set A)
    (B : HarmonicSpectrum R₀ (harmonicCuspSpace μ₀ ν₀ ξ S) Q)
    {τ₀ : ∀ v : P, fieldAt v → ℂ} {d₀ : P → ℕ}
    (M : ∀ v, TracePlace v (τ₀ v) (d₀ v)) (J : ∀ v, MixedFamily v (M v))
    (σ : ∀ v, ι → (M v).D.Ω)
    (slices : ∀ v i k, harmonicWeight μ₀ ν₀ (Q i) k →
      harmonicHasSlice v (M v) μ₀ ν₀ (Q i) (σ v i))
    (irr : ∀ v i k, harmonicWeight μ₀ ν₀ (Q i) k → harmonicHilbertIrred (M v).D (σ v i))
    (hc : ∀ v, BallConductor (F:=ℚ) v (τ₀ v) (d₀ v))
    (N : ℕ) (hN : Squarefree N) (k : ℕ → InfinitePlace ℚ → ℕ) (s : ℕ → Finset ι)
    (base : ∀ m i, i ∈ s m ↔ harmonicWeight μ₀ ν₀ (Q i) (k m) ∧ ∀ v,
      ((J v).label (σ v i)).1 = N.factorization (harmonicRatNorm v)) :
    let adm := fun m i => harmonicWeight μ₀ ν₀ (Q i) (k m)
    let l := fun v => N.factorization (harmonicRatNorm v)
    let labels := fun v i => (J v).label (σ v i)
    ∃ (tw : ι → ι) (t : ∀ v, (M v).D.Ω → (M v).D.Ω),
      Function.Involutive tw ∧
      (∀ m i, adm m i ↔ adm m (tw i)) ∧
      (∀ m i, adm m i → ∀ v, labels v (tw i) = (J v).label (t v (σ v i))) ∧
      (∀ v i m, adm m i → ∃ V : (M v).D.X (σ v i) ≃ₗᵢ[ℂ] (M v).D.X (t v (σ v i)),
        ∀ (b : InvertibleAt v) (y : Aˣ),
          (∀ u, 0 < (mellinRealUnit u y).val) → (mellinFiniteUnit v y).val = b.val.det →
          (∀ u : P, u ≠ v → mellinFiniteUnit u y = 1) → ∀ z,
          (M v).D.ρ (t v (σ v i)) ((M v).H.e (projAt v b)) (V z) =
            (χ (y:mellinClass ℚ)).val • V ((M v).D.ρ (σ v i) ((M v).H.e (projAt v b)) z)) ∧
      ∀ (a b c e : ι → P → ℂ) (Y Z : ι → ℂ → ℂ),
        (∀ i m, adm m i →
          Differentiable ℂ (Y i) ∧ harmonicFullRay (a i) (b i) (Y i) ∧
          ∀ v, harmonicNewRoots v (M v) (J v) (t v (σ v i)) (a i v) (b i v)) →
        (∀ i m, adm m i →
          Differentiable ℂ (Z i) ∧ harmonicFullRay (c i) (e i) (Z i) ∧
          ∀ v, harmonicNewRoots v (M v) (J v) (σ v i) (c i v) (e i v)) →
        (∀ m i, adm m i → Y i = Z (tw i)) ∧
        ∀ η ε d, ∃ r o, harmonicIndexedPacket (harmonicRatSupport N E) l η ε d adm labels
          (fun v i => (J v).label (t v (σ v i))) Y Z tw s r o := by
  intro adm l labels
  obtain ⟨tw,_,U,ψ,t,V,htw,_,hm,_,_,hw,_,_,act,loc,inter,_,_,hl,away⟩ :=
    harmonic_rational_action hE j μ₀ ν₀ Q ξ S B M J σ slices irr
  have weight (m i) : adm m i ↔ adm m (tw i) := hw (k m) i
  have lab (m i) (h : adm m i) := hl (k m) i h
  refine ⟨tw,t,htw,weight,lab,fun v i m h => ⟨V v (σ v i),inter v i (k m) h⟩,?_⟩
  intro a b c e Y Z hy hz
  have val (m i) (h : adm m i) : Y i = Z (tw i) := by
    have h' := (weight m i).mp h
    obtain ⟨dy,ry,fy⟩ := hy i m h
    obtain ⟨dz,rz,fz⟩ := hz (tw i) m h'
    have cmp (v) := harmonic_twist_new_roots v (M v) (J v) μ₀ ν₀ (hc v) _ Q B i (tw i)
      _ _ _ (slices v i (k m) h) (slices v _ (k m) h') (ψ v) U (hm i) (act v)
      (V v (σ v i)) (loc v i (k m) h) (fy v) (fz v)
    exact harmonic_full_ray_match (fun v => (cmp v).2.1) (fun v => (cmp v).2.2.1) dy ry dz rz
  refine ⟨val,fun η ε d => harmonic_index_sets _ l η ε d adm labels _ Y Z tw s
    (harmonic_rat_outside N E hN hE) base htw weight lab ?_ val⟩
  exact fun m i h v hv => away (k m) i h v (harmonic_rat_away N E hN hE v hv)

end Rational
end QuadraticTwists.Hilbert.Hecke
