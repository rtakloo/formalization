import HilbertHarmonicArchCusp

/-! §24, lines 5516–5517. Use only finite dimensionality at the given
level. Orthogonal projection preserves all three conditions on its
vectors. Split the generated invariant space by induction on the
dimension of its intersection with the level. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Module
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar adelicMeas adelicBorel fieldMeas addA
  axisAction axisConst axisMeas axisInv finitePGLHaar_isHaar
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
variable (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "m" => finitePGLHaar F
local notation "Ω" => traceVolume (finitePGLHaar F) ν
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "R" => traceRight (finitePGLHaar F) ν
local notation "D" => Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν))

def harmonicReducing (Y : D) : Prop :=
  IsClosed (Y : Set H) ∧ ∀ g, ∀ v ∈ Y, R g v ∈ Y

theorem harmonic_reducing_orth {Y : D} (hy : harmonicReducing ν Y) :
    harmonicReducing ν Yᗮ := by
  refine ⟨Y.isClosed_orthogonal,?_⟩
  intro g v hv w hw
  have e : R g (R g⁻¹ w) = w := by rw [← traceRight_mul,mul_inv_cancel,traceRight_one]
  rw [← e,(R g).inner_map_map]
  exact hv _ (hy.2 _ _ hw)

theorem harmonic_reducing_hull (B : D) :
    ∃ W : D, harmonicReducing ν W ∧ B ≤ W ∧ ∀ Y, harmonicReducing ν Y → B ≤ Y → W ≤ Y := by
  let I := {Y : D // harmonicReducing ν Y ∧ B ≤ Y}
  let W := ⨅ Y : I, Y.val
  refine ⟨W,⟨?_,?_⟩,le_iInf (fun Y => Y.property.2),
    fun Y hr h => iInf_le (fun T : I => T.val) ⟨Y,hr,h⟩⟩
  · have e : (W : Set H) = ⋂ Y : I, (Y.val : Set H) := by
      ext
      simp [W]
    rw [e]
    exact isClosed_iInter fun Y => Y.property.1.1
  intro g v hv
  exact (Submodule.mem_iInf _).mpr fun Y => Y.property.1.2 _ _ ((Submodule.mem_iInf _).mp hv Y)

variable (n : InfinitePlace F → ℕ) (N : Ideal (𝓞 F))
local notation "V" => KLFixed ν (harmonicArchSpace ν n) N

theorem harmonic_level_projection {Y : D} (hy : harmonicReducing ν Y) (v : H) (hv : v ∈ V) :
    ∃ w ∈ Y, w ∈ V ∧ v - w ∈ Yᗮ := by
  letI : CompleteSpace Y := hy.1.completeSpace_coe
  let p := Y.subtypeL.comp Y.orthogonalProjection
  have comm (g) (x : H) : p (R g x) = R g (p x) := by
    refine Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
      (hy.2 g _ (Y.orthogonalProjection x).property) ?_
    intro y h
    have e : R g (R g⁻¹ y) = y := by rw [← traceRight_mul,mul_inv_cancel,traceRight_one]
    rw [← map_sub,← e,(R g).inner_map_map]
    exact Submodule.orthogonalProjection_inner_eq_zero x _ (hy.2 g⁻¹ y h)
  refine ⟨p v,(Y.orthogonalProjection v).property,⟨?_,?_⟩,
    Y.sub_orthogonalProjection_mem_orthogonal v⟩
  · intro j
    constructor
    · intro θ
      rw [← comm,(hv.1 j).1 θ,map_smul]
    let ρ := fun g : RealPGL => R (1,Pi.mulSingle j g)
    have he : harmonicHolOrbit (n j) ρ (p v) = p ∘ harmonicHolOrbit (n j) ρ v := by
      funext s
      simp only [harmonicHolOrbit,Function.comp_apply,ρ,map_smul,comm]
    change DifferentiableOn ℂ (harmonicHolOrbit (n j) ρ (p v)) harmonicUpper
    rw [he]
    exact p.differentiable.comp_differentiableOn (hv.1 j).2
  intro u hu
  rw [← comm,hv.2 u hu]

/-- The summands lie in the specified ambient reducing space U.
Thus later levels may be split in the complement of earlier summands. -/
theorem harmonic_level_split [FiniteDimensional ℂ (V)] (U : D) (hu : harmonicReducing ν U) :
    ∃ T : Finset D,
      (∀ Q ∈ T, Q ≤ U ∧ harmonicReducing ν Q ∧
        (∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q) ∧
        ∃ z ∈ Q, z ≠ 0 ∧ z ∈ V) ∧
      (∀ P ∈ T, ∀ Q ∈ T, P ≠ Q → Q ≤ Pᗮ) ∧
      (V) ⊓ U ≤ ⨆ Q ∈ T, (V) ⊓ Q := by
  generalize hd : finrank ℂ ↥((V) ⊓ U) = d
  induction d using Nat.strong_induction_on generalizing U with
  | h d ih =>
    by_cases hz : (V) ⊓ U = ⊥
    · exact ⟨∅,by simp,by simp,by rw [hz]; exact bot_le⟩
    obtain ⟨W,hw,hb,hmin⟩ := harmonic_reducing_hull ν ((V) ⊓ U)
    have hwu := hmin U hu inf_le_right
    by_cases irr : ∀ Y, Y ≤ W → Y ≠ ⊥ → harmonicReducing ν Y → Y = W
    · obtain ⟨z,hz',hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
      refine ⟨{W},?_,by simp,?_⟩
      · intro Q hQ
        obtain rfl := Finset.mem_singleton.mp hQ
        exact ⟨hwu,hw,irr,z,hb hz',hne,hz'.1⟩
      simpa only [Finset.mem_singleton,iSup_iSup_eq_left] using
        (show (V) ⊓ U ≤ (V) ⊓ W from le_inf inf_le_left hb)
    push_neg at irr
    obtain ⟨Y,hyw,yne,hy,neq⟩ := irr
    let Z := W ⊓ Yᗮ
    have ho := harmonic_reducing_orth ν hy
    have hZ : harmonicReducing ν Z :=
      ⟨hw.1.inter ho.1,fun g z h => ⟨hw.2 g _ h.1,ho.2 g _ h.2⟩⟩
    have smaller (P : D) (hP : harmonicReducing ν P) (lt : P < W) :
        finrank ℂ ↥((V) ⊓ P) < d := by
      rw [← hd]
      apply Submodule.finrank_lt_finrank_of_lt
      refine lt_of_le_of_ne (inf_le_inf_left _ (lt.le.trans hwu)) ?_
      intro he
      exact not_le_of_gt lt (hmin P hP (he.ge.trans inf_le_right))
    have hlt : Z < W := by
      refine ⟨inf_le_left,fun he => yne ?_⟩
      exact le_bot_iff.mp ((le_inf le_rfl (hyw.trans (he.trans inf_le_right))).trans
        Y.inf_orthogonal_eq_bot.le)
    obtain ⟨A,ha,pa,ca⟩ := ih _ (smaller Y hy (lt_of_le_of_ne hyw neq)) Y hy rfl
    obtain ⟨B,hb',pb,cb⟩ := ih _ (smaller Z hZ hlt) Z hZ rfl
    refine ⟨A ∪ B,?_,?_,?_⟩
    · intro Q h
      rcases Finset.mem_union.mp h with h|h
      · exact ⟨(ha Q h).1.trans (hyw.trans hwu),(ha Q h).2⟩
      exact ⟨(hb' Q h).1.trans (hlt.le.trans hwu),(hb' Q h).2⟩
    · intro P hP Q hQ hn
      rcases Finset.mem_union.mp hP with a|b <;> rcases Finset.mem_union.mp hQ with c|e
      · exact pa P a Q c hn
      · exact (hb' Q e).1.trans (inf_le_right.trans (Submodule.orthogonal_le (ha P a).1))
      · intro x hx y hy'
        exact (Submodule.mem_orthogonal' _ _).mp ((hb' P b).1 hy').2 x ((ha Q c).1 hx)
      exact pb P b Q e hn
    intro v hv
    obtain ⟨w,hwy,hwv,he⟩ := harmonic_level_projection ν n N hy v hv.1
    have h1 : w ∈ ⨆ Q ∈ A ∪ B, (V) ⊓ Q := by
      apply (le_trans ca (iSup₂_le fun Q h => le_iSup₂_of_le Q
        (Finset.mem_union_left B h) le_rfl))
      exact ⟨hwv,hwy⟩
    have h2 : v - w ∈ ⨆ Q ∈ A ∪ B, (V) ⊓ Q := by
      apply (le_trans cb (iSup₂_le fun Q h => le_iSup₂_of_le Q
        (Finset.mem_union_right A h) le_rfl))
      exact ⟨(V).sub_mem hv.1 hwv,W.sub_mem (hb hv) (hyw hwy),he⟩
    simpa only [sub_add_cancel] using Submodule.add_mem _ h2 h1

theorem harmonic_level_summands [FiniteDimensional ℂ (V)] (hn : N ≠ 0)
    (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    {S : Set (AdeleRing (𝓞 F) F)} (hs : IsAddFundamentalDomain F S ξ)
    (vol : (ξ.restrict S).real Set.univ = 1)
    (j : InfinitePlace F) (hj : 1 < n j+1) :
    ∃ T : Finset D,
      (∀ Q ∈ T, harmonicReducing ν Q ∧
        (∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q) ∧
        ∃ z ∈ Q, z ≠ 0 ∧ z ∈ V ∧ z ∈ continuousClasses (Ω) ∧
          ∀ᵐ g ∂(m).prod (Measure.pi ν), ttConstantTerm ξ (⇑z) S g = 0) ∧
      (∀ P ∈ T, ∀ Q ∈ T, P ≠ Q → Q ≤ Pᗮ) ∧
      (V) = (⨆ Q ∈ T, (V) ⊓ Q) ∧ (V) ≤ ⨆ Q ∈ T, Q := by
  obtain ⟨T,ht,ho,hv⟩ := harmonic_level_split ν n N ⊤ ⟨isClosed_univ,fun _ _ _ => trivial⟩
  rw [inf_top_eq] at hv
  refine ⟨T,?_,ho,le_antisymm hv (iSup₂_le fun _ _ => inf_le_left),
    hv.trans (iSup₂_le fun Q h => le_iSup₂_of_le Q h inf_le_right)⟩
  intro Q h
  obtain ⟨_,hc,hi,z,hz,hne,hv⟩ := ht Q h
  have hC := harmonic_smooth_cusp ξ hs vol ν n j hj (harmonic_level_incl ν n N hn hv)
  exact ⟨hc,hi,z,hz,hne,hv,harmonic_level_reps ν n N hn ⟨z,hv⟩,
    tt_cusp_closed_ae ξ hs vol m ν z hC⟩

end QuadraticTwists.Hilbert.Hecke
