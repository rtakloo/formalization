import HilbertHarmonicLevelEigen
import HilbertHarmonicObstructionDensity

/-! §24, lines 5495–5503. A summand missing the requested level lies
in the closed span of the obstructions. Use all coordinates of the
level, including the exceptional places, before testing the eigenvalues
on the spherical part. -/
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
open Filter Topology
attribute [local instance] localMeas localBorel localProper hHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
local notation "N" => wwLevelIdeal E A.R
local notation "J" => FinitePlace F
local notation "T" => Submodule.topologicalClosure (Submodule.span ℂ (harmonicObstructed A ν))

theorem harmonic_coordinate_fixed (z : H)
    (orth : ∀ y ∈ harmonicObstructed A ν, ⟪z,y⟫_ℂ = 0)
    (j : J) (k : LocalPGL (fieldAt j)) (hk : k ∈ A.wwLevel.coordLevel j) :
    U (ttFiniteInsert j k,1) z = z := by
  let B := ↥(A.wwLevel.coordLevel j)
  let R := fun a : B => U (ttFiniteInsert j a.val,1)
  let M : Submodule ℂ H := ⨅ a : B, LinearMap.ker ((R a).toLinearEquiv.toLinearMap - LinearMap.id)
  have mem (x : H) : x ∈ M ↔ ∀ a, R a x = x := by
    simp [M,Submodule.mem_iInf,sub_eq_zero]
  choose S' hS using fun a : B => harmonic_fixed_complement M (R a)
    (fun x hx => (mem x).mp hx a)
  suffices z ∈ M from (mem z).mp this ⟨k,hk⟩
  have closed : IsClosed (M : Set H) := by
    rw [show (M : Set H) = ⋂ a : B, {x | R a x = x} by
      ext x; simp only [Set.mem_iInter,Set.mem_setOf_eq]; exact mem x]
    exact isClosed_iInter fun a => isClosed_eq (R a).continuous continuous_id
  letI : CompleteSpace M := closed.completeSpace_coe
  rw [← M.orthogonal_orthogonal,Submodule.mem_orthogonal']
  intro y hy
  apply orth
  refine ⟨j,Mᗮ,inferInstance,inferInstance,inferInstance,S',(Mᗮ).subtypeL,hS,?_,⟨y,hy⟩,rfl⟩
  intro x hx
  have hm : x.val ∈ M := (mem x.val).mpr fun a =>
    (hS a x).symm.trans (congrArg Subtype.val (hx a))
  exact Subtype.ext ((inner_self_eq_zero (𝕜:=ℂ)).mp (x.property _ hm))

/-- Finite products of the individual coordinate groups suffice even for
a vector which need not be smooth. Use compactness of the whole level. -/
theorem harmonic_obstruction_fixed (z : H)
    (orth : ∀ y ∈ harmonicObstructed A ν, ⟪z,y⟫_ℂ = 0)
    (g : FinitePGL F) (hg : g ∈ KLLevelSet N) : U (g,1) z = z := by
  have h : g ∈ A.wwLevel.finiteLevel := (A.wwLevel.finiteLevel_iff g).mpr hg
  let B := (A.wwLevel.finiteLevel : Set (FinitePGL F)) ∩ {b | U (b,1) z = z}
  have cl : IsCompact B := A.wwLevel.finiteLevel_compact.inter_right
    (isClosed_eq ((traceRight_continuous (finitePGLHaar F) ν z).comp
      (continuous_id.prodMk continuous_const)) continuous_const)
  let e : FinitePGL F → ∀ j : J, LocalPGL (fieldAt j) := fun b j => b j
  have ce : Continuous e := continuous_pi fun j => restricted_eval unitAt j
  have mem (s : Finset J) : finiteTruncate s g ∈ B := by
    constructor
    · intro j
      by_cases a : j ∈ s
      · rw [truncate_inside _ _ _ a]; exact h j
      rw [truncate_outside _ _ _ a]; exact (A.wwLevel.coordLevel j).one_mem
    change U (finiteTruncate s g,1) z = z
    induction s using Finset.induction_on with
    | empty =>
      have e₀ : finiteTruncate ∅ g = 1 := Subtype.ext (funext fun j =>
        truncate_outside _ _ _ (by simp))
      rw [e₀]
      exact traceRight_one _ _ _
    | @insert j s hj ih =>
      have e₀ : finiteTruncate (insert j s) g = ttFiniteInsert j (g j) * finiteTruncate s g := by
        apply Subtype.ext
        funext b
        change finiteTruncate _ g b = ttFiniteInsert j (g j) b * finiteTruncate s g b
        by_cases hb : b = j
        · subst b
          rw [truncate_inside _ _ _ (mem_insert_self _ _),tt_finsert_same,truncate_outside _ _ _ hj,mul_one]
        rw [tt_finsert_other _ _ hb,one_mul]
        by_cases hh : b ∈ s
        · rw [truncate_inside _ _ _ (mem_insert_of_mem hh),truncate_inside _ _ _ hh]
        rw [truncate_outside _ _ _ (by simp [hb,hh]),truncate_outside _ _ _ hh]
      rw [e₀,show ((ttFiniteInsert j (g j) * finiteTruncate s g,1) : TraceGroup F) =
        (ttFiniteInsert j (g j),1) * (finiteTruncate s g,1) from Prod.ext rfl (one_mul _).symm,
        traceRight_mul,ih,harmonic_coordinate_fixed ν A z orth j _ (h j)]
  have ht : Tendsto (fun s : Finset J => e (finiteTruncate s g)) atTop (𝓝 (e g)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({j} : Finset J)] with s hs
    exact (truncate_inside s g j (hs (mem_singleton_self _))).symm
  obtain ⟨b,hb,he⟩ := (cl.image ce).isClosed.mem_of_tendsto ht
    (Eventually.of_forall fun s => ⟨_,mem s,rfl⟩)
  have eq : b = g := Subtype.ext he
  exact eq ▸ hb.2


/-- Orthogonality to all obstructions forces a joint level vector.
The projection of such a vector onto a reducing summand is still
fixed by the full level, even at the places in E. -/
theorem harmonic_level_obstructed (Q : Submodule ℂ H) (hq : harmonicReducing ν Q)
    (none : ¬ ∃ y ∈ KLFixed ν Q N, y ≠ 0) : Q ≤ T := by
  letI : CompleteSpace (T) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  letI : CompleteSpace Q := hq.1.completeSpace_coe
  intro y hy
  rw [← (T).orthogonal_orthogonal]
  intro z hz
  have fix := harmonic_obstruction_fixed ν A z (fun x hx => inner_eq_zero_symm.mp
    (hz x ((Submodule.span ℂ _).le_topologicalClosure (Submodule.subset_span hx))))
  let p := Q.orthogonalProjection z
  have mem : p.val ∈ KLFixed ν Q N := by
    refine ⟨p.property,?_⟩
    intro g hg
    have e : U (g,1) p.val = (Q.orthogonalProjection (U (g,1) z)).val := by
      symm
      refine Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero (hq.2 _ _ p.property) ?_
      intro t ht
      have he : U (g,1) (U ((g,1) : TraceGroup F)⁻¹ t) = t := by
        rw [← traceRight_mul,mul_inv_cancel,traceRight_one]
      rw [← map_sub,← he,(U (g,1)).inner_map_map]
      exact Submodule.orthogonalProjection_inner_eq_zero z _ (hq.2 _ _ ht)
    rw [e,fix g hg]
  have zero : p.val = 0 := Classical.byContradiction fun h => none ⟨_,mem,h⟩
  have e : ⟪z-p.val,y⟫_ℂ = 0 := Submodule.orthogonalProjection_inner_eq_zero z y hy
  rwa [zero,sub_zero] at e

theorem harmonic_level_no_unit (Q : Submodule ℂ H) (hq : harmonicReducing ν Q)
    (w : J) (hw : w ∉ E)
    (none : ¬ ∃ y ∈ Q, y ≠ 0 ∧ y ∈ harmonicUnitSpace w ν) : Q ≤ T := by
  apply harmonic_level_obstructed ν A Q hq
  rintro ⟨y,hy,ne⟩
  apply none
  refine ⟨y,hy.1,ne,?_⟩
  intro k hk
  apply hy.2
  intro j
  by_cases h : j = w
  · subst j
    rwa [tt_finsert_same,wwLevelIdeal_exponent,dif_neg hw,kOneImage_zero]
  rw [tt_finsert_other _ _ h]
  exact harmonic_kl_one N j


/-- Either the summand is already in the closed obstruction space, or
it meets the full target level. In the latter case each exterior prime
admits a degree-one eigenvector in the original auxiliary level. -/
theorem harmonic_level_dichotomy (Q : Submodule ℂ H) (hq : harmonicReducing ν Q)
    (irr : ∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q)
    (B : Ideal (𝓞 F)) [FiniteDimensional ℂ (KLFixed ν (harmonicArchSpace ν n) B)]
    (v : H) (hv : v ∈ KLFixed ν (harmonicArchSpace ν n) B) (hvq : v ∈ Q) (hne : v ≠ 0) :
    Q ≤ T ∨ ((∃ y ∈ KLFixed ν Q N, y ≠ 0) ∧
    ∀ w ∉ E, ∃ (c : ℂ) (z : H), z ∈ KLFixed ν (harmonicArchSpace ν n) B ∧
      z ∈ Q ∧ z ∈ harmonicUnitSpace w ν ∧ z ≠ 0 ∧
      (∫ y in sphericalSet w 1, U (ttFiniteInsert w (pglAtHomeo w y),1) z ∂sphericalHaar w) = c • z ∧
      ∀ (L' : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
        (D : MixedFamily w L') (σ : L'.D.Ω), (D.label σ).1 = 0 →
        c = (((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)+1)*(D.x σ:ℂ) →
        harmonicMixedOccurrence w ν Q) := by
  by_cases target : ∃ y ∈ KLFixed ν Q N, y ≠ 0
  · refine Or.inr ⟨target,?_⟩
    obtain ⟨y,hy,ny⟩ := target
    intro w hw
    have fix : y ∈ harmonicUnitSpace w ν := by
      intro k hk
      apply hy.2
      intro j
      by_cases h : j = w
      · subst j
        rwa [tt_finsert_same,wwLevelIdeal_exponent,dif_neg hw,kOneImage_zero]
      rw [tt_finsert_other _ _ h]
      exact harmonic_kl_one N j
    obtain ⟨c,⟨z,hz,hqz,fz,nz,ev⟩,hit⟩ :=
      harmonic_level_occurrence w ν n B Q hq irr v hv hvq hne (Or.inr ⟨y,hy.1,ny,fix⟩)
    exact ⟨c,z,hz,hqz,fz,nz,ev,fun L' D σ hs e => (hit L' D σ hs e).1⟩
  exact Or.inl (harmonic_level_obstructed ν A Q hq target)


include he bad in
/-- Pre-level density with no excluded coefficient hypotheses. Identify
a packet vector and match the spherical parameter only on summands with
a nonzero fixed vector for the actual product level. The auxiliary
level and its holomorphic vector may vary with the summand. -/
theorem harmonic_level_density {I : Type} (W : Submodule ℂ H) (Q : I → Submodule ℂ H)
    (hq : ∀ i, harmonicReducing ν (Q i))
    (irr : ∀ i Y, Y ≤ Q i → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q i)
    (hw : W ≤ (⨆ i, Q i).topologicalClosure)
    (rotW : ∀ z ∈ W, harmonicRotation ν n z)
    (model : ∀ j, harmonicDiskModel (ν j) (n j))
    (aux : ∀ i, ∃ B : Ideal (𝓞 F),
      FiniteDimensional ℂ (KLFixed ν (harmonicArchSpace ν n) B) ∧
      ∃ v ∈ KLFixed ν (harmonicArchSpace ν n) B, v ∈ Q i ∧ v ≠ 0)
    (retained : ∀ i, (∃ y ∈ KLFixed ν (Q i) N, y ≠ 0) →
      (∃ k : l, ∃ u, P.vector k u ∈ Q i ∧ P.vector k u ≠ 0) ∧
      ∀ w ∉ E, ∀ (c : ℂ) (z : H), z ∈ Q i → z ∈ harmonicUnitSpace w ν → z ≠ 0 →
        (∫ y in sphericalSet w 1, U (ttFiniteInsert w (pglAtHomeo w y),1) z ∂sphericalHaar w) = c • z →
        ∃ (L' : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
          (D : MixedFamily w L') (σ : L'.D.Ω), (D.label σ).1 = 0 ∧
          c = (((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)+1)*(D.x σ:ℂ)) :
    W ≤ (Submodule.span ℂ (harmonicFreeTensors P A ∪ harmonicObstructed A ν)).topologicalClosure ∧
    ((∀ i u, P.fixedVector A i u ∈ W) →
      KLFixed ν W N = P.fixedSpan A) := by
  let s := harmonicReferenceSet ν n P A
  let M := (Submodule.span ℂ s).topologicalClosure
  letI : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have obs : T ≤ M := Submodule.topologicalClosure_mono (Submodule.span_mono Set.subset_union_right)
  have detect (z : H) (hr : harmonicRotation ν n z)
      (orth : ∀ y ∈ M, ⟪z,y⟫_ℂ = 0) (i : I) :
      Q i ≤ LinearMap.ker (innerSL ℂ z).toLinearMap := by
    obtain ⟨B,fd,v,hv,hvq,nv⟩ := aux i
    letI : FiniteDimensional ℂ (KLFixed ν (harmonicArchSpace ν n) B) := fd
    rcases harmonic_level_dichotomy ν n A (Q i) (hq i) (irr i) B v hv hvq nv with
      excluded | ⟨target,ev⟩
    · exact fun y hy => orth y (obs (excluded hy))
    obtain ⟨⟨k,u,hy,ne⟩,matchc⟩ := retained i target
    have hit (w : J) (hw' : w ∉ E) : harmonicMixedOccurrence w ν (Q i) := by
      obtain ⟨c,t,_,ht,ft,nt,et,occ⟩ := ev w hw'
      obtain ⟨L',D,σ,hs,eq⟩ := matchc w hw' c t ht ft nt et
      exact occ L' D σ hs eq
    have irreducible (Y) (le : Y ≤ Q i) (hne : Y ≠ ⊥) (hc : IsClosed (Y : Set H))
        (inv : ∀ g, ∀ a ∈ Y, U g a ∈ Y) : Y = Q i := irr i Y le hne ⟨hc,inv⟩
    have slice (j) := harmonic_disk_from_coeff ν n _ j (model j)
      (harmonic_packet_arch_coeff ν n P he k u j)
    have gen (y) (h : y ∈ s) := orth y
      ((Submodule.span ℂ s).le_topologicalClosure (Submodule.subset_span h))
    have fin := harmonic_reference_orbit ν n P A he bad (Q i) (hq i).1 (hq i).2
      irreducible hit k u hy z gen
    rw [← harmonic_cyclic (finitePGLHaar F) ν (Q i) (hq i).1 (hq i).2 irreducible _ hy ne]
    apply Submodule.topologicalClosure_minimal _ _ (isClosed_ker (innerSL ℂ z))
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact harmonic_disk_orbit ν n _ slice z hr fin g
  have le : W ≤ M := by
    intro a ha
    let p := M.orthogonalProjection a
    have orth : ∀ y ∈ M, ⟪a-p.val,y⟫_ℂ = 0 := fun y hy =>
      Submodule.orthogonalProjection_inner_eq_zero a y hy
    have hr := harmonic_reference_residual ν n P A he model a p.val (rotW a ha) p.property orth
    have ker : W ≤ LinearMap.ker (innerSL ℂ (a-p.val)).toLinearMap :=
      hw.trans (Submodule.topologicalClosure_minimal _ (iSup_le (detect _ hr orth))
        (isClosed_ker (innerSL ℂ _)))
    have eq : a = p.val := by
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜:=ℂ)).mp
      rw [inner_sub_right,show ⟪a-p.val,a⟫_ℂ = 0 from ker ha,orth _ p.property,sub_zero]
    exact eq.symm ▸ p.property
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
