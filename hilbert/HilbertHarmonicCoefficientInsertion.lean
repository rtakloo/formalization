import HilbertHarmonicTensorDensity

/-! §24, v1 lines 5495–5503. Construct the real and excluded-place
insertions used in tensor density from scalar matrix coefficients.
The closed span of the paired orbits is the graph of a partial
isometry. Extension by zero avoids any cyclicity assumption. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace
set_option maxHeartbeats 1500000

section Graph
variable {X Y G : Type} [Group G] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

omit [CompleteSpace X] [CompleteSpace Y] in
theorem harmonic_graph_norm (s : Set (X × Y))
    (h : ∀ p ∈ s, ∀ q ∈ s, ⟪p.1,q.1⟫_ℂ = ⟪p.2,q.2⟫_ℂ)
    (p : X × Y) (hp : p ∈ (Submodule.span ℂ s).topologicalClosure) :
    ‖p.1‖ = ‖p.2‖ := by
  have pair (a) (ha : a ∈ Submodule.span ℂ s) :
      ∀ b ∈ Submodule.span ℂ s, ⟪a.1,b.1⟫_ℂ = ⟪a.2,b.2⟫_ℂ := by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      intro b hb
      induction hb using Submodule.span_induction with
      | mem b hb => exact h a ha b hb
      | zero => simp
      | add b c _ _ ih ik => simp only [Prod.fst_add,Prod.snd_add,inner_add_right,ih,ik]
      | smul r b _ ih => simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_right,ih]
    | zero => simp
    | add a b _ _ ih ik =>
      intro c hc
      simp only [Prod.fst_add,Prod.snd_add,inner_add_left,ih c hc,ik c hc]
    | smul r a _ ih =>
      intro c hc
      simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_left,ih c hc]
  have le : (Submodule.span ℂ s : Set (X × Y)) ⊆ {a | ‖a.1‖ = ‖a.2‖} := by
    intro a ha
    change ‖a.1‖ = ‖a.2‖
    rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),norm_eq_sqrt_re_inner (𝕜:=ℂ) a.2,pair a ha a ha]
  exact closure_minimal le (isClosed_eq continuous_fst.norm continuous_snd.norm) hp

theorem harmonic_graph_intertwiner (R : G → X ≃ₗᵢ[ℂ] X) (S : G → Y ≃ₗᵢ[ℂ] Y)
    (rep : ∀ g h x, R (g*h) x = R g (R h x))
    (act : ∀ g h y, S (g*h) y = S g (S h y))
    (u : X) (v : Y) (coeff : ∀ g, ⟪u,R g u⟫_ℂ = ⟪v,S g v⟫_ℂ) :
    ∃ T : X →L[ℂ] Y, T u = v ∧ ∀ g x, T (R g x) = S g (T x) := by
  have ro (x : X) : R 1 x = x := (R 1).injective (by rw [← rep,one_mul])
  have so (x : Y) : S 1 x = x := (S 1).injective (by rw [← act,one_mul])
  let s : Set (X × Y) := Set.range fun g => (R g u,S g v)
  let Z := (Submodule.span ℂ s).topologicalClosure
  have pair : ∀ p ∈ s, ∀ q ∈ s, ⟪p.1,q.1⟫_ℂ = ⟪p.2,q.2⟫_ℂ := by
    rintro _ ⟨g,rfl⟩ _ ⟨h,rfl⟩
    change ⟪R g u,R h u⟫_ℂ = ⟪S g v,S h v⟫_ℂ
    rw [← (R g⁻¹).inner_map_map,← (S g⁻¹).inner_map_map,← rep,← rep,← act,← act,
      inv_mul_cancel,ro,so,coeff]
  have stable (g : G) (x : X) (y : Y) (h : (x,y) ∈ Z) : (R g x,S g y) ∈ Z := by
    let B := (R g).toContinuousLinearEquiv.toContinuousLinearMap.prodMap
      (S g).toContinuousLinearEquiv.toContinuousLinearMap
    have le : Z ≤ Z.comap B.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        ((Submodule.isClosed_topologicalClosure _).preimage B.continuous)
      rintro _ ⟨a,rfl⟩
      change (R g (R a u),S g (S a v)) ∈ Z
      rw [← rep,← act]
      exact (Submodule.span ℂ s).le_topologicalClosure (Submodule.subset_span ⟨g*a,rfl⟩)
    exact le h
  letI : CompleteSpace Z := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let f : Z →ₗᵢ[ℂ] X :=
    { toLinearMap := (LinearMap.fst ℂ X Y).comp Z.subtype
      norm_map' := fun z => by
        change ‖z.val.1‖ = max ‖z.val.1‖ ‖z.val.2‖
        rw [harmonic_graph_norm s pair _ z.property,max_self] }
  let M := LinearMap.range f.toLinearMap
  letI : CompleteSpace M := f.isometry.isClosedEmbedding.isClosed_range.completeSpace_coe
  let L := f.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp M.orthogonalProjection
  let T := (ContinuousLinearMap.snd ℂ X Y).comp (Z.subtypeL.comp L)
  have fst (x : X) : (L x).val.1 = (M.orthogonalProjection x).val :=
    congrArg Subtype.val (f.equivRange.apply_symm_apply (M.orthogonalProjection x))
  have graph (x : X) : ((M.orthogonalProjection x).val,T x) ∈ Z := by
    rw [← fst]
    exact (L x).property
  have unique (x : X) (y : Y) (h : (x,y) ∈ Z) : T x = y := by
    have hx : x ∈ M := ⟨⟨(x,y),h⟩,rfl⟩
    have a := graph x
    rw [Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero (u:=x) hx (by simp)] at a
    have e : (⟨_,a⟩ : Z) = ⟨_,h⟩ := f.injective rfl
    exact congrArg (fun z : Z => z.val.2) e
  refine ⟨T,unique u v ?_,?_⟩
  · exact (Submodule.span ℂ s).le_topologicalClosure (Submodule.subset_span ⟨1,by simp [ro,so]⟩)
  intro g x
  have inv (a : G) (w : X) (hw : w ∈ M) : R a w ∈ M := by
    obtain ⟨z,rfl⟩ := hw
    exact ⟨⟨_,stable a _ _ z.property⟩,rfl⟩
  have eq : (M.orthogonalProjection (R g x)).val = R g (M.orthogonalProjection x) := by
    apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
      (inv g _ (M.orthogonalProjection x).property)
    intro w hw
    rw [← map_sub,← (R g⁻¹).inner_map_map,← rep,inv_mul_cancel,ro]
    exact Submodule.orthogonalProjection_inner_eq_zero x _ (inv g⁻¹ _ hw)
  have a := graph (R g x)
  rw [eq] at a
  have b := stable g _ _ (graph x)
  have e : (⟨_,a⟩ : Z) = ⟨_,b⟩ := f.injective rfl
  exact congrArg (fun z : Z => z.val.2) e

end Graph
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right
  trace_product_haar
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
    (n : InfinitePlace F → ℕ)
local notation "m" => finitePGLHaar F
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "U" => traceRight (finitePGLHaar F) ν

/-- A common disk model can be used even if its underlying Hilbert
space differs from that of the packet. -/
def harmonicDiskModel (μ : Measure RealPGL) (k : ℕ) : Prop :=
  ∃ (D : RealVector μ k) (B : HilbertBasis (Bool × ℕ) ℂ D.X),
    ∀ b r θ, ttDiskOrbit D.ρ (B (b,r)) θ = Complex.exp (θ*ttDiskRate k b r) • B (b,r)

def harmonicArchCoefficient (v : H) (j : InfinitePlace F) : Prop :=
  ∃ D : RealVector (ν j) (n j), ∀ g : RealPGL,
    ⟪v,U (harmonicArch j g) v⟫_ℂ = (‖v‖:ℂ)^2 * lowestCoeff D.ρ D.v g

theorem harmonic_disk_from_coeff (v : H) (j : InfinitePlace F)
    (model : harmonicDiskModel (ν j) (n j)) (coeff : harmonicArchCoefficient ν n v j) :
    harmonicDiskSlice ν n v j := by
  obtain ⟨D,B,hB⟩ := model
  obtain ⟨A,hA⟩ := coeff
  have eq (g) : lowestCoeff D.ρ D.v g = lowestCoeff A.ρ A.v g := by
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective g
    change lowestCoeff D.ρ D.v (realClass a) = lowestCoeff A.ρ A.v (realClass a)
    rcases lt_or_gt_of_ne (real_det_ne a) with hn|hp
    · rw [D.data.neg a hn,A.data.neg a hn]
    rw [D.data.pos a hp,A.data.pos a hp]
  obtain ⟨T,h,inter⟩ := harmonic_graph_intertwiner D.ρ (fun g => U (harmonicArch j g))
    D.data.rep (by intro g a y; dsimp only; rw [map_mul,traceRight_mul])
    ((‖v‖:ℂ) • D.v) v (by
      intro g
      rw [hA,← eq,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
      unfold lowestCoeff
      ring)
  refine ⟨D.X,D.grp,D.ip,D.cp,D.ρ,D.v,B,(‖v‖:ℂ) • T,D.data,hB,?_,?_⟩
  · rw [map_smul] at h
    exact h
  intro g x
  change (‖v‖:ℂ) • T (D.ρ g x) = U _ ((‖v‖:ℂ) • T x)
  rw [inter,map_smul]

variable {ι : Type} {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {r : Places S K → ℕ} {x : ι → Places S K → ℝ}
variable (P : PacketModel E τ L component l r x ν n (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))
    (A : TraceLevels E τ L component l)

theorem harmonic_packet_arch_coeff (he : P.ρ = U) (i : l)
    (u : BadVectors E τ L component i.val) (j : InfinitePlace F) :
    harmonicArchCoefficient ν n (P.vector i u) j := by
  have one (k) : lowestCoeff (P.arch i k).ρ (P.arch i k).v 1 = 1 := by
    unfold lowestCoeff
    rw [(P.arch i k).one_action,inner_self_eq_norm_sq_to_K,(P.arch i k).data.unit]
    simp
  have norm : P.finiteCoeff i u u 1 = (‖P.vector i u‖:ℂ)^2 := by
    have h := P.diagonal i u u (1,1) (finiteCylinder _).one_mem
    change ⟪P.vector i u,P.ρ 1 (P.vector i u)⟫_ℂ =
      P.finiteCoeff i u u 1 * P.realCoeff i 1 at h
    rw [he,traceRight_one,inner_self_eq_norm_sq_to_K] at h
    simpa [PacketModel.realCoeff,one] using h.symm
  refine ⟨P.arch i j,fun g => ?_⟩
  rw [← he,P.diagonal i u u _ (finiteCylinder _).one_mem]
  change P.finiteCoeff i u u 1 * P.realCoeff i (Pi.mulSingle j g) = _
  rw [norm,PacketModel.realCoeff,Finset.prod_eq_single j]
  · rw [Pi.mulSingle_eq_same]
  · intro k _ h
    rw [Pi.mulSingle_eq_of_ne h,one]
  simp

/-- A local scalar coefficient suffices even for a rejected summand
where the packet supplies no global tensor map. -/
def harmonicExcludedCoefficient (v : H) : Prop :=
  ∃ (w : FinitePlace F) (X : Type) (_ : NormedAddCommGroup X)
    (_ : InnerProductSpace ℂ X) (_ : CompleteSpace X)
    (R : LocalPGL (fieldAt w) → X ≃ₗᵢ[ℂ] X) (x : X),
    (∀ g h y, R (g*h) y = R g (R h y)) ∧
    (∀ y, (∀ g : LocalPGL (fieldAt w), g ∈ A.wwLevel.coordLevel w → R g y = y) → y = 0) ∧
    ∀ g, ⟪x,R g x⟫_ℂ = ⟪v,U (ttFiniteInsert w g,1) v⟫_ℂ

theorem harmonic_excluded_from_coeff (v : H) (h : harmonicExcludedCoefficient ν A v) :
    harmonicObstructionBlock ν A v := by
  obtain ⟨w,X,ng,ip,cp,R,x,rep,none,coeff⟩ := h
  let J := fun g : LocalPGL (fieldAt w) => ((ttFiniteInsert w g,1) : TraceGroup F)
  have mul (g h) : J (g*h) = J g * J h := by
    refine Prod.ext (Subtype.ext (funext fun a => ?_)) (one_mul _).symm
    change ttFiniteInsert w (g*h) a = ttFiniteInsert w g a * ttFiniteInsert w h a
    by_cases e : a = w
    · subst a
      simp only [tt_finsert_same]
    simp only [tt_finsert_other _ _ e,one_mul]
  obtain ⟨T,e,act⟩ := harmonic_graph_intertwiner R (fun g => U (J g)) rep
    (by intro g a z; dsimp only; rw [mul,traceRight_mul]) x v coeff
  exact ⟨w,X,ng,ip,cp,R,T,act,none,x,e⟩

/-- Only the excluded branch requires a real coefficient comparison.
A single disk model at each place works for the entire spectrum. -/
theorem harmonic_coefficient_density (he : P.ρ = U)
    (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    {I : Type} (C W : Submodule ℂ H)
    (hc : IsClosed (C : Set H)) (hw : W ≤ C) (rotW : ∀ z ∈ W, harmonicRotation ν n z)
    (Q : I → Submodule ℂ H) (D : HarmonicSpectrum U C Q)
    (v : I → H) (hv : ∀ i, v i ∈ Q i) (hn : ∀ i, v i ≠ 0)
    (model : ∀ j, harmonicDiskModel (ν j) (n j))
    (cases : ∀ i, harmonicSphericalBlocks ν n P A (v i) ∨
      ((∀ j, harmonicArchCoefficient ν n (v i) j) ∧ harmonicExcludedCoefficient ν A (v i)))
    (low : ∀ i u, P.fixedVector A i u ∈ W) :
    W ≤ (Submodule.span ℂ
      (harmonicFreeTensors P A ∪ harmonicObstructed A ν)).topologicalClosure ∧
    KLFixed ν W (wwLevelIdeal E A.R) = P.fixedSpan A := by
  refine harmonic_tensor_density ν n P A he bad C W hc hw rotW Q D v hv hn ?_ ?_ low
  · intro i j
    apply harmonic_disk_from_coeff ν n _ j (model j)
    rcases cases i with ⟨⟨k,u,e⟩,_⟩|⟨h,_⟩
    · rw [e]
      exact harmonic_packet_arch_coeff ν n P he k u j
    exact h j
  intro i
  exact (cases i).imp_right fun h => harmonic_excluded_from_coeff ν A _ h.2

end QuadraticTwists.Hilbert.Hecke
