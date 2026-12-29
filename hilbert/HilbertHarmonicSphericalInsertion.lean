import HilbertTTMixedTail

/-! §24, lines 5495–5503. Exhaustion with separate local occurrences.
Compress a single translate between spherical vectors using the
adjoints of total slices. Iterate over the nonintegral coordinates
without requiring joint spherical tensor maps or common local lifts. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset ContinuousLinearMap
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right
  trace_product_haar
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {ψ : fieldAt w → ℂ} {d : ℕ} (N : TracePlace w ψ d) (D : MixedFamily w N)
    (σ : N.D.Ω)
local notation "V" => invariantSpace N.D (D.family.levels 0) σ

theorem harmonic_spherical_scalar (g : N.D.G) :
    ∃ c : ℂ, ∀ x ∈ V, ∀ y ∈ V, ⟪x,N.D.ρ σ g y⟫_ℂ = c * ⟪x,y⟫_ℂ := by
  letI := D.family.finite 0 σ
  by_cases h : ∃ a ∈ V, a ≠ 0
  · obtain ⟨a,ha,hn⟩ := h
    have pos : 0 < Module.finrank ℂ (V) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨a,ha⟩,fun e => hn (congrArg Subtype.val e)⟩
    have dim : Module.finrank ℂ (V) = 1-(D.label σ).1 := D.family.dim 0 σ
    have lin (x) (hx : x ∈ V) : ∃ b : ℂ, b • a = x := by
      obtain ⟨b,hb⟩ := exists_smul_eq_of_finrank_eq_one (show Module.finrank ℂ (V) = 1 by omega)
        (show (⟨a,ha⟩ : V) ≠ 0 from fun e => hn (congrArg Subtype.val e)) (⟨x,hx⟩ : V)
      exact ⟨b,congrArg Subtype.val hb⟩
    refine ⟨⟪a,N.D.ρ σ g a⟫_ℂ / ⟪a,a⟫_ℂ,fun x hx y hy => ?_⟩
    obtain ⟨b,rfl⟩ := lin _ hx
    obtain ⟨e,rfl⟩ := lin _ hy
    rw [map_smul,inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right]
    have ne : ⟪a,a⟫_ℂ ≠ 0 := mt inner_self_eq_zero.mp hn
    field_simp
    ring
  refine ⟨0,fun x hx y _ => ?_⟩
  have e : x = 0 := Classical.byContradiction fun ne => h ⟨x,hx,ne⟩
  simp [e]

variable [Countable F] [IsTotallyReal F]
variable (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "U" => traceRight (finitePGLHaar F) ν
local notation "J" => (fun g => ((ttFiniteInsert w g,1) : TraceGroup F))

def harmonicUnitSpace : Submodule ℂ H where
  carrier := {z | ∀ k ∈ unitAt w, U (J k) z = z}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv k hk
    rw [map_add,hu k hk,hv k hk]
  smul_mem' := by
    intro a u hu k hk
    rw [map_smul,hu k hk]

theorem harmonic_unit_closed : IsClosed (harmonicUnitSpace w ν : Set H) := by
  change IsClosed {z : H | ∀ k ∈ unitAt w, U (J k) z = z}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_eq (U (J k)).continuous continuous_id

local notation "M" => harmonicUnitSpace w ν

include D in
theorem harmonic_mixed_project (Q : Submodule ℂ H)
    (B : Set (N.D.X σ →L[ℂ] H))
    (act : ∀ b ∈ B, ∀ m z, b (N.D.ρ σ (N.H.e (projAt w m)) z) = U (harmonicInsert w m) (b z))
    (tot : Q ≤ (Submodule.span ℂ {v | ∃ b ∈ B, ∃ x, b x = v}).topologicalClosure)
    (y : H) (hy : y ∈ Q) (fy : y ∈ M) (z : H) (fz : z ∈ M) (orth : ⟪z,y⟫_ℂ = 0)
    (g : LocalPGL (fieldAt w)) (hg : U (J g) y ∈ Q) :
    ⟪z,U (J g) y⟫_ℂ = 0 := by
  obtain ⟨m,rfl⟩ := pglAt_surj w g
  obtain ⟨c,hc⟩ := harmonic_spherical_scalar w N D σ (N.H.e (projAt w m))
  let t := U (J (pglAtHomeo w (projAt w m))) y - c • y
  letI : CompleteSpace M := (harmonic_unit_closed w ν).completeSpace_coe
  let p := (M).orthogonalProjection t
  have self (v : H) (hv : v ∈ M) : ⟪v,t⟫_ℂ = ⟪v,p.val⟫_ℂ := by
    have h : ⟪v,t - p.val⟫_ℂ = 0 := inner_eq_zero_symm.mp
      (Submodule.orthogonalProjection_inner_eq_zero t v hv)
    rwa [inner_sub_right,sub_eq_zero] at h
  have ker : Q ≤ LinearMap.ker (innerSL ℂ p.val).toLinearMap := by
    refine tot.trans (Submodule.topologicalClosure_minimal _ ?_ (isClosed_ker (innerSL ℂ p.val)))
    apply Submodule.span_le.mpr
    rintro _ ⟨b,hb,x,rfl⟩
    have fixed (a : H) (ha : a ∈ M) : adjoint b a ∈ V := by
      intro k hk
      obtain ⟨r,hr,rfl⟩ := (D.family.member 0 k).mp hk
      have h : pglAtHomeo w (projAt w r) ∈ unitAt w := by
        rw [← level_zero_unit,Set.mem_preimage,Homeomorph.symm_apply_apply]
        exact ⟨r,hr,rfl⟩
      exact (tt_mixed_adjoint w N ν σ b (act b hb) (projAt w r) a).symm.trans
        (congrArg (adjoint b) (ha _ h))
    have bp : b (adjoint b p.val) ∈ M := by
      intro k hk
      obtain ⟨r,rfl⟩ := pglAt_surj w k
      rw [← level_zero_unit,Set.mem_preimage,Homeomorph.symm_apply_apply] at hk
      obtain ⟨s,hs,he⟩ := hk
      have h := fixed _ p.property _ ((D.family.member 0 _).mpr
        ⟨s,hs,congrArg N.H.e he⟩)
      exact (act b hb r _).symm.trans (congrArg b h)
    have zero : adjoint b p.val = 0 := by
      apply (inner_self_eq_zero (𝕜:=ℂ)).mp
      rw [adjoint_inner_right,← self _ bp]
      unfold t
      rw [inner_sub_right,inner_smul_right,← adjoint_inner_right b _ y,← adjoint_inner_right b,
        tt_mixed_adjoint w N ν σ b (act b hb) (projAt w m) y,hc _ (fixed _ p.property) _ (fixed _ fy),sub_self]
    change ⟪p.val,b x⟫_ℂ = 0
    rw [← adjoint_inner_left,zero,inner_zero_left]
  have he : p.val = 0 := (inner_self_eq_zero (𝕜:=ℂ)).mp
    ((self _ p.property).symm.trans (ker (Q.sub_mem hg (Q.smul_mem c hy))))
  have h := self z fz
  unfold t at h
  rw [inner_sub_right,inner_smul_right,orth,mul_zero,sub_zero,he,inner_zero_right] at h
  exact h

/-- The one-place occurrence of F647. Its witness may depend on
the place, independently of the packet reference vector. -/
def harmonicMixedOccurrence (Q : Submodule ℂ H) : Prop :=
  ∃ (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
      (_ : MixedFamily w L) (s : L.D.Ω) (b : L.D.X s →L[ℂ] H),
    (∀ m z, b (L.D.ρ s (L.H.e (projAt w m)) z) = U (harmonicInsert w m) (b z)) ∧
      ∃ u, b u ∈ Q ∧ b u ≠ 0

set_option maxHeartbeats 580000

omit [Countable F] [IsTotallyReal F] in
theorem harmonic_cylinder_induction (E : Finset (FinitePlace F)) (T : FinitePGL F → Prop)
    (orth : ∀ g ∈ finiteCylinder E, T g)
    (step : ∀ j ∉ E, ∀ (g : FinitePGL F), g j = 1 → T g →
      ∀ x, T (ttFiniteInsert j x * g)) : ∀ g, T g := by
  suffices h : ∀ s : Finset (FinitePlace F), Disjoint E s →
      ∀ g ∈ finiteCylinder (E ∪ s), T g by
    intro g
    let t := Filter.eventually_cofinite.mp g.property
    apply h (t.toFinset \ E) (disjoint_left.mpr fun _ he hx => (mem_sdiff.mp hx).2 he)
    intro j hj
    by_contra hn
    exact hj (mem_union_right _ (mem_sdiff.mpr
      ⟨t.mem_toFinset.mpr hn,fun e => hj (mem_union_left _ e)⟩))
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [union_empty]
    exact orth
  | @insert j s _ ih =>
    intro hd g hg
    have hj : j ∉ E := fun h => disjoint_left.mp hd h (mem_insert_self _ _)
    let a := (ttFiniteInsert j (g j))⁻¹ * g
    have aj : a j = 1 := by
      change (ttFiniteInsert j (g j) j)⁻¹ * g j = 1
      rw [tt_finsert_same,inv_mul_cancel]
    have ha : a ∈ finiteCylinder (E ∪ s) := by
      intro k hk
      by_cases e : k = j
      · subst k
        rw [aj]
        exact (integralPGL _).one_mem
      change (ttFiniteInsert j (g j) k)⁻¹ * g k ∈ _
      rw [tt_finsert_other _ _ e,inv_one,one_mul]
      apply hg
      intro hh
      rcases mem_union.mp hh with hh|hh
      · exact hk (mem_union_left _ hh)
      exact hk (mem_union_right _ ((mem_insert.mp hh).resolve_left e))
    have h := ih (Disjoint.mono_right (subset_insert _ _) hd) a ha
    have eq : ttFiniteInsert j (g j) * a = g := mul_inv_cancel_left _ _
    exact eq ▸ step j hj a aj h (g j)

set_option maxHeartbeats 480000 in
theorem harmonic_mixed_orbit (Q₁ : Submodule ℂ H)
    (hq : IsClosed (Q₁ : Set H)) (iq : ∀ g, ∀ y ∈ Q₁, U g y ∈ Q₁)
    (irr : ∀ B : Submodule ℂ H, B ≤ Q₁ → B ≠ ⊥ → IsClosed (B : Set H) →
      (∀ g, ∀ y ∈ B, U g y ∈ B) → B = Q₁)
    (E : Finset (FinitePlace F)) (hit : ∀ j ∉ E, harmonicMixedOccurrence j ν Q₁)
    (v z : H) (hv : v ∈ Q₁) (fv : ∀ j ∉ E, v ∈ harmonicUnitSpace j ν)
    (fz : ∀ j ∉ E, z ∈ harmonicUnitSpace j ν)
    (orth : ∀ g ∈ finiteCylinder E, ⟪z,U (g,1) v⟫_ℂ = 0) :
    ∀ g : FinitePGL F, ⟪z,U (g,1) v⟫_ℂ = 0 := by
  refine harmonic_cylinder_induction E (fun g => ⟪z,U (g,1) v⟫_ℂ = 0) orth ?_
  intro j hj a aj h g
  have fix : U (a,1) v ∈ harmonicUnitSpace j ν := by
    intro k hk
    rw [← traceRight_mul,← harmonic_finite_commute a _ aj,traceRight_mul,fv j hj _ hk]
  obtain ⟨L,T,x,b,hb,u,hu,hn⟩ := hit j hj
  obtain ⟨B,hB,ht⟩ := harmonic_slice_total j (finitePGLHaar F) ν L x b hb
    Q₁ hq iq irr u hu hn
  have eq : (ttFiniteInsert j g,1) * (a,1) = (ttFiniteInsert j g * a, (1 : InfinitePlace F → RealPGL)) :=
    Prod.ext rfl (one_mul _)
  have h' := harmonic_mixed_project j L T x ν Q₁ B hB ht (U (a,1) v) (iq (a,1) v hv) fix
    z (fz j hj) h g (iq (ttFiniteInsert j g,1) _ (iq (a,1) v hv))
  change ⟪z,U (ttFiniteInsert j g,1) (U (a,1) v)⟫_ℂ = 0 at h'
  rw [← traceRight_mul,eq] at h'
  exact h'


variable {ι : Type} {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {r : Places S K → ℕ} {x : ι → Places S K → ℝ}
    (n : InfinitePlace F → ℕ)
variable (P : PacketModel E τ L component l r x ν n (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))
    (A : TraceLevels E τ L component l)
    (he : P.ρ = traceRight (finitePGLHaar F) ν) (bad : ∀ j ∈ E, j.maximalIdeal.asIdeal ∈ S)

include he bad in
theorem harmonic_packet_cylinder (i : l) (u : BadVectors E τ L component i.val)
    (g : FinitePGL F) (hg : g ∈ finiteCylinder E) :
    U (g,1) (P.vector i u) =
    P.vector i (fun j => (L j.val j.property).D.ρ (component j.val j.property i.val)
      (originalEquiv j.val (L j.val j.property) (g j.val)) (u j)) := by
  have h : g ∈ finiteCylinder (packetPlaces E S K) :=
    fun j hj => hg j (fun e => hj (mem_union_left _ e))
  rw [← he,P.vector_action _ _ (g,1) h,PacketModel.vector]
  congr 1
  · funext j
    apply (P.good i j).fixed
    exact hg _ fun hh => disjoint_left.mp (good_disjoint E bad K) hh (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
  funext j
  exact (P.arch i j).one_action

set_option maxHeartbeats 480000 in
include he bad in
theorem harmonic_retained_orbit {W : Submodule ℂ H} (Q₁ : Submodule ℂ H)
    (hq : IsClosed (Q₁ : Set H)) (iq : ∀ g, ∀ y ∈ Q₁, U g y ∈ Q₁)
    (irr : ∀ B : Submodule ℂ H, B ≤ Q₁ → B ≠ ⊥ → IsClosed (B : Set H) →
      (∀ g, ∀ y ∈ B, U g y ∈ B) → B = Q₁)
    (hit : ∀ j ∉ E, harmonicMixedOccurrence j ν Q₁)
    (k : l) (u : BadVectors E τ L component k.val) (hv : P.vector k u ∈ Q₁)
    (z : H) (hz : z ∈ KLFixed ν W (wwLevelIdeal E A.R))
    (orth : ∀ y ∈ P.fixedSpan A, ⟪z,y⟫_ℂ = 0) :
    ∀ g : FinitePGL F, ⟪z,U (g,1) (P.vector k u)⟫_ℂ = 0 := by
  refine harmonic_mixed_orbit ν Q₁ hq iq irr E hit (P.vector k u) z hv ?_ ?_ ?_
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
  · intro j hj a ha
    apply ((A.wwLevel.kl_fixed_mem (W:=W) z).mp hz).2
    intro m
    by_cases e : m = j
    · subst m
      rwa [tt_finsert_same,WWLevelData.coordLevel,dif_neg hj]
    rw [tt_finsert_other _ _ e]
    exact (A.wwLevel.coordLevel m).one_mem
  intro g hg
  rw [harmonic_packet_cylinder ν n P he bad k u g hg]
  exact harmonic_packet_annihilator P A he bad hz orth k _

/- Retained summands require only one occurrence at each place
outside E. No comparison between the witnesses at distinct places
is needed, even for arbitrarily large nonintegral supports. -/
include he bad in
theorem harmonic_occurrence_exhaustion {I : Type} (C W : Submodule ℂ H) (Q : I → Submodule ℂ H) (hc : IsClosed (C : Set H)) (hw : W ≤ C)
    (rotW : ∀ z ∈ W, harmonicRotation ν n z)
    (spec : HarmonicSpectrum U C Q)
    (v : I → H) (hv : ∀ i, v i ∈ Q i) (hn : ∀ i, v i ≠ 0)
    (model : ∀ j, harmonicDiskModel (ν j) (n j))
    (cases : ∀ i, ((∃ k : l, ∃ u, v i = P.vector k u) ∧
      (∀ j ∉ E, harmonicMixedOccurrence j ν (Q i))) ∨
      ((∀ j, harmonicArchCoefficient ν n (v i) j) ∧ harmonicExcludedCoefficient ν A (v i)))
    (low : ∀ i u, P.fixedVector A i u ∈ W) :
    KLFixed ν W (wwLevelIdeal E A.R) = P.fixedSpan A := by
  have slice (i : I) (j) : harmonicDiskSlice ν n (v i) j := by
    apply harmonic_disk_from_coeff ν n _ j (model j)
    rcases cases i with ⟨⟨k,u,e⟩,_⟩|⟨h,_⟩
    · rw [e]
      exact harmonic_packet_arch_coeff ν n P he k u j
    exact h j
  have total := harmonic_finite_orbit_total ν n C W hc hw rotW Q spec v hv hn slice
  let M₀ := P.fixedSpan A
  let W₀ := KLFixed ν W (wwLevelIdeal E A.R)
  have sub : M₀ ≤ W₀ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,u,rfl⟩
    exact P.vector_mem_level A he bad low i u
  refine le_antisymm ?_ sub
  letI : FiniteDimensional ℂ M₀ := harmonic_fixed_finite P A
  intro a ha
  let p := M₀.orthogonalProjection a
  let z := a - p.val
  have hz : z ∈ W₀ := W₀.sub_mem ha (sub p.property)
  have orth : ∀ y ∈ M₀, ⟪z,y⟫_ℂ = 0 := fun y hy =>
    Submodule.orthogonalProjection_inner_eq_zero a y hy
  have ker : W ≤ LinearMap.ker (innerSL ℂ z).toLinearMap := by
    refine total.trans (Submodule.topologicalClosure_minimal _ ?_ (isClosed_ker (innerSL ℂ z)))
    apply Submodule.span_le.mpr
    rintro _ ⟨i,g,rfl⟩
    change ⟪z,U (g,1) (v i)⟫_ℂ = 0
    rcases cases i with ⟨⟨k,u,e⟩,hit⟩|⟨_,h⟩
    · rw [e]
      exact harmonic_retained_orbit ν n P A he bad (Q i) (spec.closed i) (spec.inv i) (spec.irr i) hit k u (e ▸ hv i) z hz orth g
    exact harmonic_tensor_annihilator P A he bad hz orth _
      (Or.inr (harmonic_obstructed_orbit ν A _ (harmonic_excluded_from_coeff ν A _ h) g))
  have eq : a = p.val := sub_eq_zero.mp ((inner_self_eq_zero (𝕜:=ℂ)).mp
    (show ⟪z,z⟫_ℂ = 0 from ker hz.1))
  exact eq.symm ▸ p.property

end QuadraticTwists.Hilbert.Hecke
