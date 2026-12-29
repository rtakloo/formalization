import HilbertHarmonicCapRealization
import Mathlib.Analysis.InnerProductSpace.Projection

/-! §24, v1 lines 5487–5519. Exhaustion of the full finite level.
A fixed vector tests a tensor one factor at a time by a fixed Riesz
vector. Use the packet action at the exceptional places. Away from
them the spherical line suffices. A summand with even one obstructed
place contributes nothing. No test multiplier is used. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical InnerProductSpace
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem harmonic_slice_zero {X G : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] (z : H) (T : X →L[ℂ] H)
    (R : G → X ≃ₗᵢ[ℂ] X)
    (stable : ∀ g x, ⟪z,T (R g x)⟫_ℂ = ⟪z,T x⟫_ℂ)
    (kill : ∀ x, (∀ g, R g x = x) → ⟪z,T x⟫_ℂ = 0) (x : X) :
    ⟪z,T x⟫_ℂ = 0 := by
  let y := (InnerProductSpace.toDual ℂ X).symm ((innerSL ℂ z).comp T)
  have hy (v : X) : ⟪y,v⟫_ℂ = ⟪z,T v⟫_ℂ := InnerProductSpace.toDual_symm_apply
  have fixy (g : G) : R g y = y := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜:=ℂ)).mp
    obtain ⟨v,hv⟩ := (R g).surjective (R g y - y)
    rw [inner_sub_left,← hv,(R g).inner_map_map,hy,hy,stable,sub_self]
  have hz := (inner_self_eq_zero (𝕜:=ℂ)).mp ((hy y).trans (kill y fixy))
  rw [← hy,hz,inner_zero_left]

variable {J : Type} [Fintype J] [DecidableEq J] {X : J → Type} [∀ j, NormedAddCommGroup (X j)]
    [∀ j, InnerProductSpace ℂ (X j)]
    (T : (∀ j, X j) → H) (pair : ∀ a b, ⟪T a,T b⟫_ℂ = ∏ j, ⟪a j,b j⟫_ℂ)

include pair in
theorem harmonic_slice_continuous (u : ∀ j, X j) (j : J) :
    ∃ B : X j →L[ℂ] H, ∀ x, B x = T (Function.update u j x) := by
  let B := (pairMultilinear T pair).toLinearMap u j
  let c := ∏ k ∈ univ.erase j, ⟪u k,u k⟫_ℂ
  have bd (x : X j) : ‖B x‖ ≤ Real.sqrt ‖c‖ * ‖x‖ := by
    have h : ⟪B x,B x⟫_ℂ = c * ⟪x,x⟫_ℂ := by
      change ⟪T (Function.update u j x),T (Function.update u j x)⟫_ℂ = _
      rw [paired_update T pair,Function.update_self]
      refine congrArg (· * ⟪x,x⟫_ℂ) (prod_congr rfl ?_)
      intro k hk
      rw [Function.update_of_ne (mem_erase.mp hk).1]
    have e := congrArg norm h
    simp only [inner_self_eq_norm_sq_to_K,norm_mul,norm_pow,RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)] at e
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,Real.sq_sqrt (norm_nonneg _)]
    exact le_of_eq e
  exact ⟨B.mkContinuous _ bd,fun _ => rfl⟩

include pair in
theorem harmonic_tensor_zero [∀ j, CompleteSpace (X j)]
    (z : H) {G : J → Type} (R : ∀ j, G j → X j ≃ₗᵢ[ℂ] X j)
    (stable : ∀ u j g x, ⟪z,T (Function.update u j (R j g x))⟫_ℂ =
      ⟪z,T (Function.update u j x)⟫_ℂ)
    (kill : ∀ u, (∀ j g, R j g (u j) = u j) → ⟪z,T u⟫_ℂ = 0)
    (u : ∀ j, X j) : ⟪z,T u⟫_ℂ = 0 := by
  suffices h : ∀ s : Finset J, ∀ v : ∀ j, X j,
      (∀ j ∉ s, ∀ g, R j g (v j) = v j) → ⟪z,T v⟫_ℂ = 0 from
    h univ u (fun j hj => (hj (mem_univ _)).elim)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun v hv => kill v (fun j => hv j (not_mem_empty _))
  | @insert j s _ ih =>
    intro v hv
    obtain ⟨B,hB⟩ := harmonic_slice_continuous T pair v j
    have hh : ⟪z,B (v j)⟫_ℂ = 0 := by
      apply harmonic_slice_zero z B (R j)
      · intro g x
        rw [hB,hB,stable]
      intro x hx
      rw [hB]
      apply ih
      intro k hk g
      by_cases e : k = j
      · subst k
        rw [Function.update_self,hx]
      rw [Function.update_of_ne e,hv k (by simp [e,hk])]
    rwa [hB,Function.update_eq_self] at hh
end

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right

variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {r : Places S K → ℕ} {x : ι → Places S K → ℝ}
    {ν : InfinitePlace F → Measure RealPGL} [∀ j, (ν j).IsHaarMeasure]
    {n : InfinitePlace F → ℕ}
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "U" => traceRight (finitePGLHaar F) ν
variable (P : PacketModel E τ L component l r x ν n (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))
    (A : TraceLevels E τ L component l)
    (he : P.ρ = traceRight (finitePGLHaar F) ν) (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    {W : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν))}
local notation "V" => KLFixed ν W (wwLevelIdeal E A.R)

theorem harmonic_fixed_insert {z : H} (hz : z ∈ V)
    (w : FinitePlace F) (g : LocalPGL (fieldAt w)) (hg : g ∈ A.wwLevel.coordLevel w)
    (y : H) : ⟪z,U (ttFiniteInsert w g,1) y⟫_ℂ = ⟪z,y⟫_ℂ := by
  have hm : ttFiniteInsert w g ∈ A.wwLevel.finiteLevel := by
    intro j
    by_cases e : j = w
    · subst j
      rwa [tt_finsert_same]
    rw [tt_finsert_other _ _ e]
    exact (A.wwLevel.coordLevel j).one_mem
  have eq := (U (ttFiniteInsert w g,1)).inner_map_map z y
  have hfix := ((A.wwLevel.kl_fixed_mem (W:=W) z).mp hz).2 _ hm
  rw [hfix] at eq
  exact eq

include he bad in
theorem harmonic_packet_annihilator {z : H} (hz : z ∈ V)
    (orth : ∀ y : H, y ∈ P.fixedSpan A → ⟪z,y⟫_ℂ = 0)
    (i : l) (u : BadVectors E τ L component i.val) : ⟪z,P.vector i u⟫_ℂ = 0 := by
  let G := fun w : E => ↥((A.family w).levels (A.R w))
  let R := fun (w : E) (g : G w) =>
    (L w.val w.property).D.ρ (component w.val w.property i.val) g.val
  let D := fun (w : E) (g : G w) =>
    ({ (R w g).toLinearEquiv with norm_map' := (L w.val w.property).D.norm (component w.val w.property i.val) g.val } :
      (L w.val w.property).D.X (component w.val w.property i.val) ≃ₗᵢ[ℂ]
      (L w.val w.property).D.X (component w.val w.property i.val))
  refine harmonic_tensor_zero (P.vector i) (P.vector_pair i) z D ?_ ?_ u
  · intro v w g b
    let e := originalEquiv w.val (L w.val w.property)
    let t := e.symm g.val
    have et : originalEquiv w.val (L w.val w.property) t = g.val := e.apply_symm_apply _
    have ht : t ∈ A.wwLevel.coordLevel w.val := by
      rw [WWLevelData.coordLevel,dif_pos w.property]
      change originalEquiv w.val (L w.val w.property) t ∈ (A.family w).levels (A.R w)
      rw [et]
      exact g.property
    have h := harmonic_fixed_insert A hz w.val t ht (P.vector i (Function.update v w b))
    rw [harmonic_packet_insert P he bad,et] at h
    exact h
  intro v hv
  exact orth _ (Submodule.subset_span ⟨i,fun w => ⟨v w,fun g hg => hv w ⟨g,hg⟩⟩,rfl⟩)


/-- A pure tensor in an included summand, with finitely many freely
varying spherical factors. The reference section is identified with a
packet tensor on arbitrary exceptional vectors, before imposing level.
For totality, normalized nonzero exceptional vectors suffice. -/
def harmonicFreeTensors : Set H :=
  {t | ∃ (J : Finset (FinitePlace F)) (_ : Disjoint E J)
    (X : J → Type) (_ : ∀ j, NormedAddCommGroup (X j))
    (_ : ∀ j, InnerProductSpace ℂ (X j)) (_ : ∀ j, CompleteSpace (X j))
    (R : ∀ j : J, ↥(A.wwLevel.coordLevel j.val) → X j ≃ₗᵢ[ℂ] X j)
    (T : (∀ j, X j) → H) (v : ∀ j, X j),
    (∀ u b, ⟪T u,T b⟫_ℂ = ∏ j, ⟪u j,b j⟫_ℂ) ∧
    (∀ u j g b, T (Function.update u j (R j g b)) =
      U (ttFiniteInsert j.val g.val,1) (T (Function.update u j b))) ∧
    (∀ j b, (∀ g, R j g b = b) → ∃ c : ℂ, b = c • v j) ∧
    (∃ i : l, ∃ u, T v = P.vector i u) ∧ t ∈ Set.range T}

/-- In a rejected summand a single local obstruction suffices. All
the other tensor factors may be held arbitrarily fixed. -/
def harmonicObstructed (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure] :
    Set (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)) :=
  {t | ∃ (w : FinitePlace F) (X : Type) (_ : NormedAddCommGroup X)
    (_ : InnerProductSpace ℂ X) (_ : CompleteSpace X)
    (R : ↥(A.wwLevel.coordLevel w) → X ≃ₗᵢ[ℂ] X)
    (T : X →L[ℂ] Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)),
    (∀ g x, T (R g x) = traceRight (finitePGLHaar F) ν (ttFiniteInsert w g.val,1) (T x)) ∧
    (∀ x, (∀ g, R g x = x) → x = 0) ∧ t ∈ Set.range T}

include he bad in
theorem harmonic_tensor_annihilator {z : H} (hz : z ∈ V)
    (orth : ∀ y : H, y ∈ P.fixedSpan A → ⟪z,y⟫_ℂ = 0) :
    ∀ y ∈ harmonicFreeTensors P A ∪ harmonicObstructed A ν, ⟪z,y⟫_ℂ = 0 := by
  rintro y (h|h)
  · obtain ⟨J,_,X,ng,ip,cp,R,T,v,pair,act,line,⟨i,u,hv⟩,b,rfl⟩ := h
    refine harmonic_tensor_zero T pair z R ?_ ?_ b
    · intro a j g x
      rw [act,harmonic_fixed_insert A hz _ _ g.property]
    intro a ha
    choose c hc using fun j => line j (a j) (ha j)
    have eq : T a = (∏ j, c j) • T v := by
      rw [show a = fun j => c j • v j from funext hc]
      exact (pairMultilinear T pair).map_smul_univ c v
    rw [eq,hv,inner_smul_right,harmonic_packet_annihilator P A he bad hz orth,mul_zero]
  obtain ⟨w,X,ng,ip,cp,R,T,act,none,b,rfl⟩ := h
  refine harmonic_slice_zero z T R ?_ ?_ b
  · intro g x
    rw [act,harmonic_fixed_insert A hz _ _ g.property]
  intro a ha
  rw [none a ha,map_zero,inner_zero_right]

include he bad in
theorem harmonic_fixed_exhaustion
    (low : ∀ i u, P.fixedVector A i u ∈ W)
    (total : W ≤ (Submodule.span ℂ
      (harmonicFreeTensors P A ∪ harmonicObstructed A ν)).topologicalClosure) :
    V ≤ P.fixedSpan A := by
  let M := P.fixedSpan A
  have sub : M ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,u,rfl⟩
    exact P.vector_mem_level A he bad low i u
  letI : FiniteDimensional ℂ M := harmonic_fixed_finite P A
  intro x hx
  let p := M.orthogonalProjection x
  let z := x - p.val
  have hz : z ∈ V := (V).sub_mem hx (sub p.property)
  have orth : ∀ y ∈ M, ⟪z,y⟫_ℂ = 0 := fun y hy =>
    Submodule.orthogonalProjection_inner_eq_zero x y hy
  have hker : W ≤ LinearMap.ker (innerSL ℂ z).toLinearMap := by
    refine total.trans (Submodule.topologicalClosure_minimal _ ?_ (ContinuousLinearMap.isClosed_ker (innerSL ℂ z)))
    apply Submodule.span_le.mpr
    exact fun y hy => harmonic_tensor_annihilator P A he bad hz orth y hy
  have eq : x = p.val := sub_eq_zero.mp ((inner_self_eq_zero (𝕜:=ℂ)).mp
    (show ⟪z,z⟫_ℂ = 0 from hker hz.1))
  exact eq.symm ▸ p.property

end QuadraticTwists.Hilbert.Hecke
