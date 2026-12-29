import HilbertHarmonicSphericalInsertion

/-! §24, lines 5495–5503. Pre-level tensor density in the closed
sum used for the raw packet. Unit-fixed orthogonal complements are
obstructed slices. Together with the packet reference tensors they
suffice, even without compatible joint spherical embeddings. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset ContinuousLinearMap
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right
  trace_product_haar
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

theorem harmonic_fixed_complement {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (M : Submodule ℂ X) (R : X ≃ₗᵢ[ℂ] X) (fix : ∀ x ∈ M, R x = x) :
    ∃ S : Mᗮ ≃ₗᵢ[ℂ] Mᗮ, ∀ x, (S x).val = R x.val := by
  have h (T : X ≃ₗᵢ[ℂ] X) (ht : ∀ x ∈ M, T x = x) (y : Mᗮ) : T y.val ∈ Mᗮ := by
    intro x hx
    rw [← ht x hx,T.inner_map_map]
    exact y.property x hx
  have hs (x) (hx : x ∈ M) : R.symm x = x := R.symm_apply_eq.mpr (fix x hx).symm
  let S : Mᗮ ≃ₗᵢ[ℂ] Mᗮ :=
    { toFun := fun x => ⟨_,h R fix x⟩
      invFun := fun x => ⟨_,h R.symm hs x⟩
      left_inv := fun x => Subtype.ext (R.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (R.apply_symm_apply x.val)
      map_add' := fun x y => Subtype.ext (map_add R x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul R c x.val)
      norm_map' := fun x => R.norm_map x.val }
  exact ⟨S,fun _ => rfl⟩

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
  (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "U" => traceRight (finitePGLHaar F) ν
variable {ι : Type} {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {r : Places S K → ℕ} {x : ι → Places S K → ℝ}
    (n : InfinitePlace F → ℕ)
variable (P : PacketModel E τ L component l r x ν n (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))
    (A : TraceLevels E τ L component l)
    (he : P.ρ = traceRight (finitePGLHaar F) ν) (bad : ∀ j ∈ E, j.maximalIdeal.asIdeal ∈ S)


theorem harmonic_obstruction_unit (z : H)
    (orth : ∀ y ∈ harmonicObstructed A ν, ⟪z,y⟫_ℂ = 0)
    (j : FinitePlace F) (hj : j ∉ E) : z ∈ harmonicUnitSpace j ν := by
  let M := harmonicUnitSpace j ν
  let G := ↥(A.wwLevel.coordLevel j)
  let R := fun k : G => U (ttFiniteInsert j k.val,1)
  have eq : (A.wwLevel.coordLevel j : Set _) = unitAt j := by
    rw [WWLevelData.coordLevel,dif_neg hj]
  have fix (k : G) (x : H) (hx : x ∈ M) : R k x = x :=
    hx _ (eq ▸ (show k.val ∈ (A.wwLevel.coordLevel j : Set _) from k.property))
  choose S hS using fun k => harmonic_fixed_complement M (R k) (fix k)
  letI : CompleteSpace M := (harmonic_unit_closed j ν).completeSpace_coe
  change z ∈ M
  rw [← M.orthogonal_orthogonal,Submodule.mem_orthogonal']
  intro y hy
  apply orth
  refine ⟨j,Mᗮ,inferInstance,inferInstance,inferInstance,S,(Mᗮ).subtypeL,hS,?_,⟨y,hy⟩,rfl⟩
  intro x hx
  have hm : x.val ∈ M := by
    intro k hk
    rw [← eq] at hk
    exact (hS ⟨k,hk⟩ x).symm.trans (congrArg Subtype.val (hx _))
  exact Subtype.ext ((inner_self_eq_zero (𝕜:=ℂ)).mp (x.property _ hm))

theorem harmonic_obstruction_infty (a : InfinitePlace F → RealPGL) (y : H)
    (hy : y ∈ harmonicObstructed A ν) : U (1,a) y ∈ harmonicObstructed A ν := by
  obtain ⟨j,X,ng,ip,cp,R,T,act,none,x,rfl⟩ := hy
  let B := (U (1,a)).toContinuousLinearEquiv.toContinuousLinearMap.comp T
  refine ⟨j,X,ng,ip,cp,R,B,?_,none,x,rfl⟩
  intro k z
  change U (1,a) (T (R k z)) = U _ (U (1,a) (T z))
  rw [act,← traceRight_mul,← traceRight_mul]
  rw [show ((1,a) : TraceGroup F) * (ttFiniteInsert j k.val,1) = (ttFiniteInsert j k.val,1) * (1,a) from
    Prod.ext ((one_mul _).trans (mul_one _).symm) ((mul_one _).trans (one_mul _).symm)]

theorem harmonic_packet_free_span (i : l) (u : BadVectors E τ L component i.val) :
    P.vector i u ∈ Submodule.span ℂ (harmonicFreeTensors P A) := by
  by_cases h : ∃ j, u j = 0
  · obtain ⟨j,hj⟩ := h
    have hz : P.vector i u = 0 := (pairMultilinear _ (P.vector_pair i)).map_coord_zero j hj
    rw [hz]
    exact Submodule.zero_mem _
  have hn (j) : ‖u j‖ ≠ 0 := norm_ne_zero_iff.mpr fun e => h ⟨j,e⟩
  let c := fun j => (‖u j‖ : ℂ)
  let v := fun j => (c j)⁻¹ • u j
  have nv (j) : ‖v j‖ = 1 := by
    simp only [v,c,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (hn j)]
  have pair : ⟪P.vector i v,P.vector i v⟫_ℂ = 1 := by
    simp [P.vector_pair,inner_self_eq_norm_sq_to_K,nv]
  have hv : P.vector i v ∈ harmonicFreeTensors P A := by
    refine ⟨∅,disjoint_empty_right E,fun _ => ℂ,fun _ => inferInstance,fun _ => inferInstance,
      fun _ => inferInstance,fun _ _ => LinearIsometryEquiv.refl ℂ ℂ,fun _ => P.vector i v,
      fun _ => 0,?_,?_,?_,⟨i,v,rfl⟩,fun _ => 0,rfl⟩
    · intro _ _
      simp [pair]
    · intro _ j
      exact (not_mem_empty j.val j.property).elim
    intro j
    exact (not_mem_empty j.val j.property).elim
  have e : P.vector i u = (∏ j, c j) • P.vector i v := by
    have eq : u = fun j => c j • v j := funext fun j =>
      (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (hn j)) (u j)).symm
    exact (congrArg (P.vector i) eq).trans ((pairMultilinear _ (P.vector_pair i)).map_smul_univ c v)
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hv)

/-- The residual of a vector in an eigenspace is still in that
eigenspace when the generators are eigenvectors or have all their
forward and inverse translates among the generators. -/
theorem harmonic_residual_eigen {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (s : Set X) (R : X ≃ₗᵢ[ℂ] X) (c : ℂ) (hc : c ≠ 0)
    (stable : ∀ y ∈ s, R y = c • y ∨ (R y ∈ s ∧ ∃ t ∈ s, R t = y))
    (x p : X) (hx : R x = c • x) (hp : p ∈ (Submodule.span ℂ s).topologicalClosure)
    (orth : ∀ y ∈ (Submodule.span ℂ s).topologicalClosure, ⟪x-p,y⟫_ℂ = 0) :
    R (x-p) = c • (x-p) := by
  let M := (Submodule.span ℂ s).topologicalClosure
  have mem (y) (hy : y ∈ s) : y ∈ M :=
    (Submodule.span ℂ s).le_topologicalClosure (Submodule.subset_span hy)
  have inv : M ≤ M.comap R.toLinearEquiv.toLinearMap := by
    apply Submodule.topologicalClosure_minimal _ _ ((Submodule.isClosed_topologicalClosure _).preimage R.continuous)
    apply Submodule.span_le.mpr
    intro y hy
    change R y ∈ M
    rcases stable y hy with h|h
    · rw [h]
      exact M.smul_mem _ (mem y hy)
    exact mem _ h.1
  have ker : M ≤ LinearMap.ker (innerSL ℂ (R (x-p))).toLinearMap := by
    apply Submodule.topologicalClosure_minimal _ _ (isClosed_ker (innerSL ℂ _))
    apply Submodule.span_le.mpr
    intro y hy
    change ⟪R (x-p),y⟫_ℂ = 0
    rcases stable y hy with e|⟨_,t,ht,rfl⟩
    · have h := R.inner_map_map (x-p) y
      rw [e,inner_smul_right,orth y (mem y hy)] at h
      exact (mul_eq_zero.mp h).resolve_left hc
    rw [R.inner_map_map,orth _ (mem _ ht)]
  have d : R (x-p) - c • (x-p) ∈ M := by
    rw [map_sub,hx,smul_sub,sub_sub_sub_cancel_left]
    exact M.sub_mem (M.smul_mem c hp) (inv hp)
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  rw [inner_sub_left,show ⟪R (x-p),_⟫_ℂ = 0 from ker d,inner_smul_left,orth _ d,mul_zero,sub_zero]

def harmonicReferenceSet : Set H :=
  {y | ∃ i : l, ∃ u, y = P.vector i u} ∪ harmonicObstructed A ν

include he in
theorem harmonic_reference_residual (model : ∀ j, harmonicDiskModel (ν j) (n j))
    (a p : H) (ha : harmonicRotation ν n a)
    (hp : p ∈ (Submodule.span ℂ (harmonicReferenceSet ν n P A)).topologicalClosure)
    (orth : ∀ y ∈ (Submodule.span ℂ (harmonicReferenceSet ν n P A)).topologicalClosure,
      ⟪a-p,y⟫_ℂ = 0) : harmonicRotation ν n (a-p) := by
  intro j θ
  refine harmonic_residual_eigen _ _ _ (pow_ne_zero _ (Complex.exp_ne_zero _)) ?_
    a p (ha j θ) hp orth
  rintro y (⟨i,u,rfl⟩|hy)
  · left
    have s (k) := harmonic_disk_from_coeff ν n _ k (model k)
      (harmonic_packet_arch_coeff ν n P he i u k)
    have h := harmonic_disk_translate ν n _ s 1 j θ
    rw [show ((1 : FinitePGL F),(1 : InfinitePlace F → RealPGL)) = (1 : TraceGroup F) from rfl,
      traceRight_one] at h
    exact h
  right
  let b := (harmonicArch j (realClass (klRotation θ))).2
  refine ⟨Or.inr (harmonic_obstruction_infty ν A b _ hy),U (1,b⁻¹) y,
    Or.inr (harmonic_obstruction_infty ν A b⁻¹ _ hy),?_⟩
  change U (1,b) (U (1,b⁻¹) y) = y
  rw [← traceRight_mul,show ((1,b) : TraceGroup F) * (1,b⁻¹) = 1 from
    Prod.ext (one_mul _) (mul_inv_cancel _),traceRight_one]

include he bad in
theorem harmonic_reference_orbit (Q₁ : Submodule ℂ H)
    (hq : IsClosed (Q₁ : Set H)) (iq : ∀ g, ∀ y ∈ Q₁, U g y ∈ Q₁)
    (irr : ∀ B : Submodule ℂ H, B ≤ Q₁ → B ≠ ⊥ → IsClosed (B : Set H) →
      (∀ g, ∀ y ∈ B, U g y ∈ B) → B = Q₁)
    (hit : ∀ j ∉ E, harmonicMixedOccurrence j ν Q₁)
    (k : l) (u : BadVectors E τ L component k.val) (hv : P.vector k u ∈ Q₁)
    (z : H) (orth : ∀ y ∈ harmonicReferenceSet ν n P A, ⟪z,y⟫_ℂ = 0) :
    ∀ g : FinitePGL F, ⟪z,U (g,1) (P.vector k u)⟫_ℂ = 0 := by
  refine harmonic_mixed_orbit ν Q₁ hq iq irr E hit (P.vector k u) z hv ?_
    (harmonic_obstruction_unit ν A z (fun y hy => orth y (Or.inr hy))) ?_
  · intro j hj a ha
    have h : ttFiniteInsert j a ∈ finiteCylinder E := by
      intro m _
      by_cases e : m = j
      · subst m
        rwa [tt_finsert_same]
      rw [tt_finsert_other _ _ e]
      exact (integralPGL _).one_mem
    rw [harmonic_packet_cylinder ν n P he bad k u _ h]
    congr 1
    funext b
    have ne : b.val ≠ j := fun e => hj (e ▸ b.property)
    simp only [tt_finsert_other _ _ ne,map_one,packetBad_one]
  intro g hg
  rw [harmonic_packet_cylinder ν n P he bad k u g hg]
  exact orth _ (Or.inl ⟨k,_,rfl⟩)

include he bad in
theorem harmonic_raw_tensor_density {I : Type} (W : Submodule ℂ H) (Q : I → Submodule ℂ H)
    (hq : ∀ i, IsClosed (Q i : Set H)) (iq : ∀ i g, ∀ y ∈ Q i, U g y ∈ Q i)
    (irr : ∀ i (B : Submodule ℂ H), B ≤ Q i → B ≠ ⊥ → IsClosed (B : Set H) →
      (∀ g, ∀ y ∈ B, U g y ∈ B) → B = Q i)
    (hw : W ≤ (⨆ i, Q i).topologicalClosure)
    (rotW : ∀ z ∈ W, harmonicRotation ν n z)
    (model : ∀ j, harmonicDiskModel (ν j) (n j))
    (cases : ∀ i, ((∃ k : l, ∃ u, P.vector k u ∈ Q i ∧ P.vector k u ≠ 0) ∧
      (∀ j ∉ E, harmonicMixedOccurrence j ν (Q i))) ∨
      (∃ y ∈ Q i, y ≠ 0 ∧ harmonicExcludedCoefficient ν A y)) :
    W ≤ (Submodule.span ℂ (harmonicFreeTensors P A ∪ harmonicObstructed A ν)).topologicalClosure ∧
    ((∀ i u, P.fixedVector A i u ∈ W) →
      KLFixed ν W (wwLevelIdeal E A.R) = P.fixedSpan A) := by
  let s := harmonicReferenceSet ν n P A
  let M := (Submodule.span ℂ s).topologicalClosure
  letI : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have le : W ≤ M := by
    intro a ha
    let p := M.orthogonalProjection a
    let z := a - p.val
    have orth : ∀ y ∈ M, ⟪z,y⟫_ℂ = 0 := fun y hy =>
      Submodule.orthogonalProjection_inner_eq_zero a y hy
    have gen : ∀ y ∈ s, ⟪z,y⟫_ℂ = 0 := fun y hy =>
      orth y ((Submodule.span ℂ s).le_topologicalClosure (Submodule.subset_span hy))
    have hr : harmonicRotation ν n z :=
      harmonic_reference_residual ν n P A he model a p.val (rotW a ha) p.property orth
    have ker : W ≤ LinearMap.ker (innerSL ℂ z).toLinearMap := by
      refine hw.trans (Submodule.topologicalClosure_minimal _ (iSup_le ?_) (isClosed_ker (innerSL ℂ z)))
      intro i
      suffices orbit : ∃ y ∈ Q i, y ≠ 0 ∧ ∀ g, ⟪z,U g y⟫_ℂ = 0 by
        obtain ⟨y,hy,ne,all⟩ := orbit
        rw [← harmonic_cyclic (finitePGLHaar F) ν (Q i) (hq i) (iq i) (irr i) y hy ne]
        apply Submodule.topologicalClosure_minimal _ _ (isClosed_ker (innerSL ℂ z))
        apply Submodule.span_le.mpr
        rintro _ ⟨g,rfl⟩
        exact all g
      rcases cases i with ⟨⟨k,u,hy,ne⟩,hit⟩|⟨y,hy,ne,exc⟩
      · have slice (j) := harmonic_disk_from_coeff ν n _ j (model j)
          (harmonic_packet_arch_coeff ν n P he k u j)
        exact ⟨_,hy,ne,harmonic_disk_orbit ν n _ slice z hr
          (harmonic_reference_orbit ν n P A he bad (Q i) (hq i) (iq i) (irr i) hit k u hy z gen)⟩
      refine ⟨y,hy,ne,?_⟩
      rintro ⟨g,b⟩
      have h := harmonic_obstructed_orbit ν A y (harmonic_excluded_from_coeff ν A y exc) g
      have hg := harmonic_obstruction_infty ν A b _ h
      rw [← traceRight_mul,show ((1,b) : TraceGroup F) * (g,1) = (g,b) from
        Prod.ext (one_mul _) (mul_one _)] at hg
      exact gen _ (Or.inr hg)
    have zero : z = 0 := by
      apply (inner_self_eq_zero (𝕜:=ℂ)).mp
      change ⟪z,a-p.val⟫_ℂ = 0
      rw [inner_sub_right,show ⟪z,a⟫_ℂ = 0 from ker ha,orth p.val p.property,sub_zero]
    exact (show a = p.val from sub_eq_zero.mp zero).symm ▸ p.property
  have total : W ≤ (Submodule.span ℂ
      (harmonicFreeTensors P A ∪ harmonicObstructed A ν)).topologicalClosure := by
    refine le.trans (Submodule.topologicalClosure_mono ?_)
    apply Submodule.span_le.mpr
    rintro y (⟨k,u,rfl⟩|hy)
    · exact Submodule.span_mono Set.subset_union_left (harmonic_packet_free_span ν n P A k u)
    exact Submodule.subset_span (Or.inr hy)
  exact ⟨total,fun low => (P.full_fixed_span A he bad low
    (harmonic_fixed_exhaustion P A he bad low total)).symm⟩

end QuadraticTwists.Hilbert.Hecke
