import HilbertHarmonicCapRealization

/-! §28, lines 6687–6694. Compare two different realizations of the
same summand at two test levels. Each exceptional projection can be
applied inside a finite span of tensors. No choice of phases is needed
to fix the squared Fourier coefficient before varying the test. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] trace_product_haar trace_product_right

section
variable {J H : Type} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {X : J → Type} [∀ j, NormedAddCommGroup (X j)] [∀ j, InnerProductSpace ℂ (X j)]
    (v : (∀ j, X j) → H)
    (pair : ∀ u t, ⟪v u,v t⟫_ℂ = ∏ j, ⟪u j,t j⟫_ℂ)

include pair in
theorem harmonic_tensor_norm (u : ∀ j, X j) : ‖v u‖ = ∏ j, ‖u j‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),pair]
  simp only [inner_self_eq_norm_sq_to_K]
  change Real.sqrt ((∏ j, ((‖u j‖ : ℝ):ℂ)^2).re) = _
  rw [Finset.prod_pow,← Complex.ofReal_prod,← Complex.ofReal_pow,Complex.ofReal_re]
  exact Real.sqrt_sq (Finset.prod_nonneg fun j _ => norm_nonneg (u j))

include pair in
theorem harmonic_tensor_slice [DecidableEq J] (u : ∀ j, X j) (w : J) :
    ∃ T : X w →L[ℂ] H, (∀ z, T z = v (Function.update u w z)) ∧
      (∀ z, ‖T z‖ = (∏ j ∈ Finset.univ.erase w, ‖u j‖) * ‖z‖) ∧
      (∀ z : X w, ‖z‖ = 1 → ‖T‖ = ∏ j ∈ Finset.univ.erase w, ‖u j‖) := by
  let R := (pairMultilinear v pair).toLinearMap u w
  have b (z : X w) : ‖R z‖ = (∏ j ∈ Finset.univ.erase w, ‖u j‖) * ‖z‖ := by
    change ‖v (Function.update u w z)‖ = _
    rw [harmonic_tensor_norm v pair,← Finset.prod_erase_mul _ _ (Finset.mem_univ w),
      Function.update_self]
    exact (congrArg (· * ‖z‖) (Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]))
  let T := R.mkContinuous _ (fun z => (b z).le)
  refine ⟨T,fun _ => rfl,b,?_⟩
  intro z hz
  apply le_antisymm (T.opNorm_le_bound (Finset.prod_nonneg fun j _ => norm_nonneg (u j))
    (fun a => (b a).le))
  have h := T.le_opNorm z
  rw [show ‖T z‖ = _ from b z,hz,mul_one,mul_one] at h
  exact h
end

section
variable {J H : Type} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : J → TestDual) (σ : ∀ j, (D j).Ω) (h : ∀ j, ∀ x, (D j).X x)
    (B : ∀ j, SpectralTest (D j) (h j))
    (R : ∀ j, (D j).G → H →ₗ[ℂ] H)
local notation "e" => (fun j => h j (σ j))
local notation "op" => (fun (w : J) (y : H) => fun g => SpectralTest.f (B w) g • R w g y)

theorem harmonic_tensor_project (v : ((∀ j, (D j).X (σ j))) → H)
    (pair : ∀ u t, ⟪v u,v t⟫_ℂ = ∏ j, ⟪u j,t j⟫_ℂ)
    (act : ∀ w g u z, R w g (v (Function.update u w z)) =
      v (Function.update u w ((D w).ρ (σ w) g z))) (w : J) (u : (∀ j, (D j).X (σ j))) :
    Integrable (op w (v u)) (D w).μ ∧
    (∫ g, op w (v u) g ∂(D w).μ) =
      ((B w).A (σ w):ℂ) • (⟪e w,u w⟫_ℂ • v (Function.update u w (e w))) := by
  obtain ⟨T,ht,_,_⟩ := harmonic_tensor_slice v pair u w
  let f := fun g => (B w).f g • (D w).ρ (σ w) g (u w)
  have hi : Integrable f (D w).μ := smooth_integrable _ (B w).smooth _ _
  have eq : op w (v u) = fun g => T (f g) := by
    funext g
    dsimp only [f]
    rw [map_smul,ht,← act,Function.update_eq_self]
  rw [eq]
  refine ⟨T.integrable_comp hi,?_⟩
  rw [T.integral_comp_comm hi]
  unfold f
  rw [(B w).action,map_smul,map_smul,ht]

theorem harmonic_tensor_line (v q : ((∀ j, (D j).X (σ j))) → H)
    (pair : ∀ u t, ⟪v u,v t⟫_ℂ = ∏ j, ⟪u j,t j⟫_ℂ)
    (pair' : ∀ u t, ⟪q u,q t⟫_ℂ = ∏ j, ⟪u j,t j⟫_ℂ)
    (act : ∀ w g u z, R w g (v (Function.update u w z)) =
      v (Function.update u w ((D w).ρ (σ w) g z)))
    (act' : ∀ w g u z, R w g (q (Function.update u w z)) =
      q (Function.update u w ((D w).ρ (σ w) g z)))
    (unit : ∀ w, ‖e w‖ = 1) (nz : ∀ w, (B w).A (σ w) ≠ 0)
    (mem : q e ∈ Submodule.span ℂ (Set.range v)) :
    q e ∈ Submodule.span ℂ {v e} := by
  let S := fun t : Finset J => Submodule.span ℂ {y | ∃ u : (∀ j, (D j).X (σ j)), (∀ w ∈ t, u w = e w) ∧ v u = y}
  have step (t : Finset J) : q e ∈ S t := by
    induction t using Finset.induction_on with
    | empty =>
      exact (Submodule.span_mono (fun _ ⟨u,hu⟩ => ⟨u,by simp,hu⟩) :
        Submodule.span ℂ (Set.range v) ≤ S ∅) mem
    | @insert w t _ ih =>
      have push (y : H) (hy : y ∈ S t) : Integrable (op w y) (D w).μ ∧
          (∫ g, op w y g ∂(D w).μ) ∈ S (insert w t) := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨u,hu,rfl⟩
          obtain ⟨hi,eq⟩ := harmonic_tensor_project D σ h B R v pair act w u
          refine ⟨hi,eq.symm ▸ ?_⟩
          apply Submodule.smul_mem
          apply Submodule.smul_mem
          refine Submodule.subset_span ⟨_,?_,rfl⟩
          intro j hj
          by_cases h' : j = w
          · subst j; rw [Function.update_self]
          rw [Function.update_of_ne h',hu j ((Finset.mem_insert.mp hj).resolve_left h')]
        · simp
        · intro x y _ _ hx hy
          have eq : op w (x+y) = fun g => op w x g + op w y g := by
            funext g; simp [smul_add]
          rw [eq,integral_add hx.1 hy.1]
          exact ⟨hx.1.add hy.1,Submodule.add_mem _ hx.2 hy.2⟩
        intro a z _ hz
        have eq : op w (a • z) = fun g => a • op w z g := by
          funext g; simp [smul_comm a]
        rw [eq,integral_smul]
        exact ⟨hz.1.smul a,Submodule.smul_mem _ _ hz.2⟩
      have hy := (push _ ih).2
      rw [(harmonic_tensor_project D σ h B R q pair' act' w e).2,
        Function.update_eq_self,inner_self_eq_norm_sq_to_K,unit,RCLike.ofReal_one,
        one_pow,one_smul] at hy
      exact (Submodule.smul_mem_iff _ (Complex.ofReal_ne_zero.mpr (nz w))).mp hy
  refine (Submodule.span_mono ?_ : S Finset.univ ≤ Submodule.span ℂ {v e}) (step _)
  rintro _ ⟨u,hu,rfl⟩
  exact Set.mem_singleton_iff.mpr (congrArg v (funext fun w => hu w (Finset.mem_univ w)))
end


section
variable {F ι H : Type} [Field F] [NumberField F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {r : Places S K → ℕ} {x : ι → Places S K → ℝ}
    {ν : InfinitePlace F → Measure RealPGL} {n : InfinitePlace F → ℕ}
    (P : PacketModel E τ L component l r x ν n H)
    (A : TraceLevels E τ L component l)

theorem harmonic_common_component (i : l) (y : H) (mem : y ∈ P.fixedSpan A)
    (sep : ∀ j : l, i ≠ j → ∀ u, ⟪y,P.fixedVector A j u⟫_ℂ = 0) :
    y ∈ Submodule.span ℂ (Set.range (P.vector i)) := by
  let U := Submodule.span ℂ (Set.range (P.vector i))
  have aux (a : H) (ha : a ∈ P.fixedSpan A) : ∃ z ∈ U, ⟪y,a-z⟫_ℂ = 0 ∧
      ∀ b ∈ U, ⟪b,a-z⟫_ℂ = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨j,u,rfl⟩
      by_cases h : i = j
      · subst j
        exact ⟨P.fixedVector A i u,Submodule.subset_span ⟨_,rfl⟩,by simp⟩
      refine ⟨0,U.zero_mem,by rw [sub_zero,sep j h],?_⟩
      rw [sub_zero]
      intro b hb
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨v,rfl⟩
        exact P.vector_orth i j h _ _
      · simp
      · intro _ _ _ _ h₁ h₂; rw [inner_add_left,h₁,h₂,add_zero]
      intro _ _ _ h₁; rw [inner_smul_left,h₁,mul_zero]
    · exact ⟨0,U.zero_mem,by simp⟩
    · rintro _ _ _ _ ⟨a,ha,ea,oa⟩ ⟨b,hb,eb,ob⟩
      refine ⟨a+b,U.add_mem ha hb,?_,?_⟩
      · rw [add_sub_add_comm,inner_add_right,ea,eb,add_zero]
      intro z hz; rw [add_sub_add_comm,inner_add_right,oa z hz,ob z hz,add_zero]
    rintro c _ _ ⟨a,ha,ea,oa⟩
    refine ⟨c • a,U.smul_mem c ha,?_,?_⟩
    · rw [← smul_sub,inner_smul_right,ea,mul_zero]
    intro z hz; rw [← smul_sub,inner_smul_right,oa z hz,mul_zero]
  obtain ⟨z,hz,eq,orth⟩ := aux y mem
  have he : y = z := sub_eq_zero.mp ((inner_self_eq_zero (𝕜:=ℂ)).mp (by
    rw [inner_sub_left,eq,orth z hz,sub_zero]))
  exact he.symm ▸ hz
end

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
  mixedPlaneAction fieldMeas addA axisAction axisConst axisMeas axisInv hHaar projMeas projBorel
open Oscillation
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    {E : Finset (FinitePlace F)}
    {L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l p : Finset ι}
    {S : Set (Ideal (𝓞 F))} {K : ℝ} {r : Places S K → ℕ} {x : ι → Places S K → ℝ}
    {ν : InfinitePlace F → Measure RealPGL} [∀ j, (ν j).IsHaarMeasure]
    {n : InfinitePlace F → ℕ}
    (P : PacketModel E mixedTraceChar L component l r x ν n (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))
    (A : TraceLevels E mixedTraceChar L component l)
    (he : P.ρ = traceRight (finitePGLHaar F) ν)
    (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    {W : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν))}
    (low : ∀ i u, P.fixedVector A i u ∈ W)
    (exhaust : KLFixed ν W (wwLevelIdeal E A.R) ≤ P.fixedSpan A)
    (B : ∀ w hw, SpectralTest (L w hw).D (L w hw).h)
    (Q : PacketModel E mixedTraceChar (fun w hw => { L w hw with B := B w hw }) component p r x ν n
      (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))
    (C : TraceLevels E mixedTraceChar (fun w hw => { L w hw with B := B w hw }) component p)
    (hq : Q.ρ = traceRight (finitePGLHaar F) ν)
    (low' : ∀ i u, Q.fixedVector C i u ∈ W)
local notation "H₀" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)

include exhaust in
theorem harmonic_shell_cross_level (i : ι) (hi : i ∈ l) (hi' : i ∈ p) :
    (Q.shellIn C hq bad low' i).val ∈ P.fixedSpan A := by
  apply exhaust
  apply (A.wwLevel.kl_fixed_mem _).mpr
  constructor
  · exact (C.wwLevel.kl_fixed_mem _).mp (Q.shellIn C hq bad low' i).property |>.1
  intro g hg
  have hc : g ∈ finiteCylinder (packetPlaces E S K) :=
    fun w hw => A.integral_away hg w (fun h => hw (Finset.mem_union_left _ h))
  rw [Q.shellIn_val C hq bad low' i hi',← hq,Q.vector_action _ _ (g,1) hc,PacketModel.vector]
  congr 1
  · funext w
    exact A.shell_mem i hi w _ (A.integral_at hg w)
  · funext j
    apply (Q.good ⟨i,hi'⟩ j).fixed
    exact A.integral_away hg _ fun h =>
      Finset.disjoint_left.mp (good_disjoint E bad K) h (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  funext j
  exact (Q.arch ⟨i,hi'⟩ j).one_action

/- Orthogonality to the other reference summands is the only
multiplicity condition. It does not compare the embeddings inside
the chosen summand. The new test alone has to be active. -/
include exhaust in
theorem harmonic_common_line (i : ι) (hi : i ∈ l) (hi' : i ∈ p)
    (sep : ∀ j : l, j.val ≠ i → ∀ u, ⟪(Q.shellIn C hq bad low' i).val,P.fixedVector A j u⟫_ℂ = 0)
    (active : (∏ w ∈ E, if hw : w ∈ E then (B w hw).A (component w hw i) else 1) ≠ 0) :
    (Q.shellIn C hq bad low' i).val ∈ Submodule.span ℂ {(P.shellIn A he bad low i).val} := by
  have mem := harmonic_shell_cross_level P A bad exhaust B Q C hq low' i hi hi'
  have hy := harmonic_common_component P A ⟨i,hi⟩ _ mem
    (fun j hj => sep j (fun e => hj (Subtype.ext e.symm)))
  rw [Q.shellIn_val C hq bad low' i hi'] at hy ⊢
  rw [P.shellIn_val A he bad low i hi]
  let D := fun w : E => (L w.val w.property).D
  let σ := fun w : E => component w.val w.property i
  let R : ∀ w : E, (D w).G → H₀ →ₗ[ℂ] H₀ := fun w g =>
    (traceRight (finitePGLHaar F) ν (ttFiniteInsert w.val
      ((originalEquiv w.val (L w.val w.property)).symm g),1)).toLinearEquiv.toLinearMap
  refine harmonic_tensor_line D σ (fun w => (L w.val w.property).h)
    (fun w => B w.val w.property) R (P.vector ⟨i,hi⟩) (Q.vector ⟨i,hi'⟩)
    (P.vector_pair ⟨i,hi⟩) (Q.vector_pair ⟨i,hi'⟩) ?_ ?_
    (fun w => (L w.val w.property).H.unit _) ?_ hy
  · intro w g u z
    obtain ⟨g,rfl⟩ := (originalEquiv w.val (L w.val w.property)).surjective g
    unfold R
    rw [(originalEquiv w.val (L w.val w.property)).symm_apply_apply]
    exact harmonic_packet_insert P he bad ⟨i,hi⟩ w u z g
  · intro w g u z
    obtain ⟨g,rfl⟩ := (originalEquiv w.val (L w.val w.property)).surjective g
    unfold R
    rw [(originalEquiv w.val (L w.val w.property)).symm_apply_apply]
    exact harmonic_packet_insert Q hq bad ⟨i,hi'⟩ w u z g
  intro w hz
  apply active
  exact Finset.prod_eq_zero w.property (by rw [dif_pos w.property]; exact hz)


/- A base coefficient fixed using one realization, with no requirement
that its multiplier be nonzero, works at every active test. -/
include exhaust in
theorem harmonic_common_match (ξ : Measure (AdeleRing (𝓞 F) F)) (s : Set (AdeleRing (𝓞 F) F))
    (reps : ContinuousReps (KLFixed ν W (wwLevelIdeal E A.R)))
    (i : ι) (hi : i ∈ l) (hi' : i ∈ p)
    (sep : ∀ j : l, j.val ≠ i → ∀ u, ⟪(Q.shellIn C hq bad low' i).val,P.fixedVector A j u⟫_ℂ = 0)
    (active : (∏ w ∈ E, if hw : w ∈ E then (B w hw).A (component w hw i) else 1) ≠ 0) :
    let a := ttLineCoefficient E L ξ s (fun z => evaluation _ reps z (P.shellIn A he bad low i))
    ∃ (Y : Submodule ℂ H₀) (ry : ContinuousReps Y) (y : Y),
      ‖y.val‖ = 1 ∧ (Q.shellIn C hq bad low' i).val ∈ Submodule.span ℂ {y.val} ∧
      ‖a‖^2 = ‖ttLineCoefficient E L ξ s (fun z => evaluation Y ry z y)‖^2 := by
  refine ⟨_,reps,P.shellIn A he bad low i,?_,
    harmonic_common_line P A he bad low exhaust B Q C hq low' i hi hi' sep active,rfl⟩
  rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),packetShell_unit P A he bad low i hi,
    RCLike.one_re,Real.sqrt_one]


/- Fix the scalar on one occurrence, even when the reference multiplier
vanishes. The other occurrences need not use the same level, packet,
or continuous representatives. -/
include exhaust in
set_option maxHeartbeats 350000 in
theorem harmonic_reference_coefficient (ξ : Measure (AdeleRing (𝓞 F) F))
    (s : Set (AdeleRing (𝓞 F) F)) (reps : ContinuousReps (KLFixed ν W (wwLevelIdeal E A.R)))
    (block : ι → Submodule ℂ H₀)
    (sep : ∀ i j, j ≠ i → ∀ y ∈ block i, ∀ z ∈ block j, ⟪y,z⟫_ℂ = 0)
    (first : ∀ j u, P.fixedVector A j u ∈ block j.val)
    (i : ι) (hi : i ∈ l) :
    let a := ttLineCoefficient E L ξ s (fun z => evaluation _ reps z (P.shellIn A he bad low i))
    (∀ j u, Q.fixedVector C j u ∈ block j.val) →
    i ∈ p →
    (∏ w ∈ E, if hw : w ∈ E then (B w hw).A (component w hw i) else 1) ≠ 0 →
    ∀ rep : ContinuousReps (KLFixed ν W (wwLevelIdeal E C.R)),
      ‖a‖^2 = ‖ttLineCoefficient E L ξ s
        (fun z => evaluation (KLFixed ν W (wwLevelIdeal E C.R)) rep z (Q.shellIn C hq bad low' i))‖^2 := by
  intro a second hi' nz rep
  have mem : (Q.shellIn C hq bad low' i).val ∈ block i := by
    rw [Q.shellIn_val C hq bad low' i hi']
    exact second ⟨i,hi'⟩ (fun w => ⟨_,C.shell_mem i hi' w⟩)
  obtain ⟨Y,ry,y,hy,line,base⟩ := harmonic_common_match P A he bad low exhaust B Q C hq low'
    ξ s reps i hi hi' (fun j hj u => sep i j.val hj _ mem _ (first j u)) nz
  have unit : ‖(Q.shellIn C hq bad low' i).val‖ = 1 := by
    rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),packetShell_unit Q C hq bad low' i hi',
      RCLike.one_re,Real.sqrt_one]
  exact base.trans (harmonic_cap_match E L ν ξ s ry rep y (Q.shellIn C hq bad low' i)
    hy unit line)

end QuadraticTwists.Hilbert.Hecke

