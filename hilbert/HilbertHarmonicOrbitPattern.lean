import HilbertHarmonicAdmissiblePattern

/-! §30, lines 7036–7039. Construct the tensor from the original
orbit and its matrix coefficient, extending one variable at a time. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Finset Topology
open scoped Classical InnerProductSpace ComplexConjugate
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 250000

/-- Realize decomposable vectors from a product Gram kernel on cyclic
families. Testing against all compatible pairs removes any ambiguity
orthogonal to the original orbit. -/
theorem harmonic_orbit_kernel {ι : Type} [Fintype ι] {G X : ι → Type}
    [∀ i, Nonempty (G i)] [∀ i, NormedAddCommGroup (X i)]
    [∀ i, InnerProductSpace ℂ (X i)]
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (p : ∀ i, G i → X i) (t : (∀ i, G i) → Y)
    (cyc : ∀ i, (Submodule.span ℂ (Set.range (p i))).topologicalClosure = ⊤)
    (gram : ∀ g h, ⟪t g,t h⟫_ℂ = ∏ i, ⟪p i (g i),p i (h i)⟫_ℂ) :
    ∃ B : MultilinearMap ℂ X Y, (∀ g, B (fun i => p i (g i)) = t g) ∧
      (∀ x y, ⟪B x,B y⟫_ℂ = ∏ i, ⟪x i,y i⟫_ℂ) ∧ (∀ x, ‖B x‖ = ∏ i, ‖x i‖) ∧
      ∀ x v, (∀ g, ⟪t g,v⟫_ℂ = ∏ i, ⟪p i (g i),x i⟫_ℂ) → ‖v‖ = ‖B x‖ → B x = v := by
  let P := fun g : (∀ i, G i) => fun i => p i (g i)
  let K := fun x : (∀ i, X i) => (MultilinearMap.mkPiAlgebra ℂ ι ℂ).compLinearMap
    (fun i => (innerSL ℂ (x i)).toLinearMap)
  let test := fun (x : ∀ i, X i) (v : Y) => ∀ g, ⟪t g,v⟫_ℂ = K (P g) x
  let good := fun (x : ∀ i, X i) (v : Y) =>
    ∀ z w, test z w → ⟪w,v⟫_ℂ = K z x
  have orbitTest (g) : test (P g) (t g) := fun h => gram h g
  have init (g) : good (P g) (t g) := by
    intro z w hw
    rw [← inner_conj_symm,hw g]
    change conj (∏ i, ⟪P g i,z i⟫_ℂ) = ∏ i, ⟪z i,P g i⟫_ℂ
    rw [map_prod]
    simp only [inner_conj_symm]
  have tested {x v} (h : good x v) : test x v := fun g => h _ _ (orbitTest g)
  have norm {x v} (h : good x v) : ‖v‖ = ∏ i, ‖x i‖ := by
    have e : ⟪v,v⟫_ℂ = ∏ i, ⟪x i,x i⟫_ℂ := h _ _ (tested h)
    have h' := congrArg norm e
    simp only [inner_self_eq_norm_sq_to_K,norm_prod,norm_pow,RCLike.norm_ofReal,
      Real.norm_eq_abs,abs_norm] at h'
    apply (sq_eq_sq₀ (norm_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _)).mp
    rw [← Finset.prod_pow]
    exact h'
  have unique {x v w} (h : good x v) (k : good x w) : v = w := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜:=ℂ)).mp
    rw [inner_sub_left,inner_sub_right,inner_sub_right,h _ _ (tested h),k _ _ (tested h),
      h _ _ (tested k),k _ _ (tested k),sub_self]
  have add {x : ∀ i, X i} {i : ι} {a b : X i} {v w}
      (h : good (Function.update x i a) v) (k : good (Function.update x i b) w) :
      good (Function.update x i (a+b)) (v+w) := by
    intro z u hu
    rw [inner_add_right,h z u hu,k z u hu,MultilinearMap.map_update_add]
  have smul {x : ∀ i, X i} {i : ι} {a : X i} {v} (c : ℂ)
      (h : good (Function.update x i a) v) :
      good (Function.update x i (c • a)) (c • v) := by
    intro z u hu
    rw [inner_smul_right,h z u hu,MultilinearMap.map_update_smul,smul_eq_mul]
  have extend (x : ∀ i, X i) (i : ι)
      (h : ∀ g, ∃ v, good (Function.update x i (p i g)) v) (a : X i) :
      ∃ v, good (Function.update x i a) v := by
    let S : Submodule ℂ (X i) := {
      carrier := {b | ∃ v, good (Function.update x i b) v}
      zero_mem' := ⟨0,fun z _ _ => by rw [inner_zero_right,MultilinearMap.map_update_zero]⟩
      add_mem' := by
        rintro a b ⟨v,hv⟩ ⟨w,hw⟩
        exact ⟨_,add hv hw⟩
      smul_mem' := by
        rintro c b ⟨v,hv⟩
        exact ⟨_,smul c hv⟩ }
    have cl : IsClosed (S : Set (X i)) := by
      apply isSeqClosed_iff_isClosed.mp
      intro b y hb lim
      change ∀ n, ∃ v, good (Function.update x i (b n)) v at hb
      choose v hv using hb
      let C := ∏ j ∈ univ.erase i, ‖x j‖
      have distEq (n m) : dist (v n) (v m) = dist (b n) (b m) * C := by
        have diff := add (hv n) (smul (-1) (hv m))
        simp only [neg_one_smul,← sub_eq_add_neg] at diff
        rw [dist_eq_norm,dist_eq_norm,norm diff,← mul_prod_erase _ _ (mem_univ i),Function.update_self]
        congr 1
        exact prod_congr rfl (fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])
      have c : CauchySeq v := by
        obtain ⟨r,hr,bound,rt⟩ := cauchySeq_iff_le_tendsto_0.mp lim.cauchySeq
        have pos : 0 ≤ C := prod_nonneg fun _ _ => norm_nonneg _
        refine cauchySeq_iff_le_tendsto_0.mpr ⟨fun n => r n*C,fun n => mul_nonneg (hr n) pos,
          fun n m k hn hm => (distEq n m).le.trans (mul_le_mul_of_nonneg_right
            (bound n m k hn hm) pos),?_⟩
        simpa using rt.mul_const C
      obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete c
      refine ⟨w,?_⟩
      intro z u hu
      have ct : Continuous (fun r : X i => K z (Function.update x i r)) := by
        change Continuous (fun r : X i => ∏ j, ⟪z j,Function.update x i r j⟫_ℂ)
        apply continuous_finset_prod
        intro j _
        by_cases e : j = i
        · subst j; simp only [Function.update_self]; fun_prop
        simp only [Function.update_of_ne e]
        exact continuous_const
      exact tendsto_nhds_unique (((innerSL ℂ u).continuous.tendsto w |>.comp hw).congr'
        (Eventually.of_forall fun n => hv n z u hu)) ((ct.tendsto y).comp lim)
    have inc : Submodule.span ℂ (Set.range (p i)) ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g,rfl⟩
      exact h g
    have hi := Submodule.topologicalClosure_minimal _ inc cl
    rw [cyc] at hi
    exact hi (show a ∈ (⊤ : Submodule ℂ (X i)) from Submodule.mem_top)
  have all (x : ∀ i, X i) : ∃ v, good x v := by
    let y := fun (s : Finset ι) (g : ∀ i, G i) => fun i => if i ∈ s then x i else p i (g i)
    suffices h : ∀ s g, ∃ v, good (y s g) v by
      simpa [y] using h univ (fun i => Classical.arbitrary (G i))
    intro s
    induction s using Finset.induction_on with
    | empty => intro g; simpa [y,P] using (show ∃ v, good (P g) v from ⟨_,init g⟩)
    | @insert i s hi ih =>
      intro g
      have e : y (insert i s) g = Function.update (y s g) i (x i) := by
        funext j
        by_cases h : j = i
        · subst j; simp [y]
        simp [y,h]
      rw [e]
      apply extend
      intro a
      have eq : Function.update (y s g) i (p i a) = y s (Function.update g i a) := by
        funext j
        by_cases h : j = i
        · subst j; simp [y,hi]
        simp [y,h]
      rw [eq]
      exact ih _
  choose f hf using all
  let B : MultilinearMap ℂ X Y := {
    toFun := f
    map_update_add' := by
      intro d x i a b
      have : d = Classical.typeDecidableEq ι := Subsingleton.elim _ _
      subst d
      exact unique (hf _) (add (hf _) (hf _))
    map_update_smul' := by
      intro d x i c b
      have : d = Classical.typeDecidableEq ι := Subsingleton.elim _ _
      subst d
      exact unique (hf _) (smul c (hf _)) }
  refine ⟨B,fun g => unique (hf _) (init g),fun x y => hf y _ _ (tested (hf x)),
    fun x => norm (hf x),?_⟩
  intro x v hv en
  have e : ⟪v,B x⟫_ℂ = ⟪B x,B x⟫_ℂ := (hf x x v hv).trans (hf x _ _ (tested (hf x))).symm
  have e' : ⟪B x,v⟫_ℂ = ⟪B x,B x⟫_ℂ := by
    rw [← inner_conj_symm,e,inner_conj_symm]
  have e'' : ⟪v,v⟫_ℂ = ⟪B x,B x⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K,en,inner_self_eq_norm_sq_to_K]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,e,e',e'',sub_self]

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace ℚ
variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)
local notation "R" => traceRight (finitePGLHaar ℚ) ν
variable (Nlev : ℕ) (D : ℤ) (hN : Squarefree Nlev) (hD : rationalFundamental D)
local notation "S" => patternPrimes Nlev D
local notation "B₀" => D.natAbs.primeFactors
local notation "W" => harmonicRatPlace

variable (η : ℕ → ℤˣ)

local notation "E" => harmonicRatSupport Nlev D
variable (M : ∀ v : P, TracePlace v (mixedTraceChar v)
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (J : ∀ v, MixedFamily v (M v)) (σ₀ : ∀ v, (M v).D.Ω)
local notation "u₁" => (fun v : E => harmonicAxisNew M J σ₀ v)


theorem harmonic_orbit_tensor
    (ir : ∀ i : E, harmonicHilbertIrred (M i).D (σ₀ i))
    (v : H)
    (coeff : ∀ a ∈ finiteCylinder E, ⟪v,R (a,1) v⟫_ℂ =
      ∏ i : E, ⟪u₁ i,(M i).D.ρ (σ₀ i) (originalEquiv i.val (M i) (a i.val)) (u₁ i)⟫_ℂ) :
    ∃ B : MultilinearMap ℂ (fun i : E => (M i).D.X (σ₀ i)) H,
      (∀ y ∈ omittedUnits E, R (y,1) v = v) ∧ B u₁ = v ∧ (∀ x, ‖B x‖ = ∏ i, ‖x i‖) ∧
      ∀ (w : E) (m : InvertibleAt w.val) x, R (harmonicInsert w.val m) (B x) =
        B (Function.update x w ((M w).D.ρ (σ₀ w) ((M w).H.e (projAt w.val m)) (x w))) := by
  let p := fun (i : E) (g : LocalPGL (fieldAt i.val)) =>
    (M i).D.ρ (σ₀ i) (originalEquiv i.val (M i) g) (u₁ i)
  let F := fun a : FinitePGL ℚ => fun i : E => p i (a i.val)
  have cyc (i : E) : (Submodule.span ℂ (Set.range (p i))).topologicalClosure = ⊤ := by
    have eq : Set.range (p i) = Set.range (fun g => (M i).D.ρ (σ₀ i) g (u₁ i)) := by
      ext z
      constructor
      · rintro ⟨g,rfl⟩; exact ⟨_,rfl⟩
      rintro ⟨g,rfl⟩
      obtain ⟨h,rfl⟩ := (originalEquiv i.val (M i)).surjective g
      exact ⟨h,rfl⟩
    rw [eq]
    exact harmonic_local_cyclic _ _ (ir i) _ (harmonic_axis_new_nonzero M J σ₀ i)
  have gram (a b : FinitePGL ℚ) (ha : a ∈ finiteCylinder E) (hb : b ∈ finiteCylinder E) :
      ⟪R (a,1) v,R (b,1) v⟫_ℂ = ∏ i, ⟪F a i,F b i⟫_ℂ := by
    have e := (R (a,1)).inner_map_map v (R (a⁻¹*b,1) v)
    rw [← traceRight_mul,Prod.mk_mul_mk,mul_inv_cancel_left,one_mul,coeff _
      ((finiteCylinder E).mul_mem ((finiteCylinder E).inv_mem ha) hb)] at e
    refine e.trans (prod_congr rfl ?_)
    intro i _
    let d := originalEquiv i.val (M i)
    let T := (M i).D.ρ (σ₀ i)
    have h := (LinearMap.norm_map_iff_inner_map_map (𝕜:=ℂ) (T (d (a i.val)))).mp
      ((M i).D.norm _ _) (u₁ i) (T (d ((a i.val)⁻¹*b i.val)) (u₁ i))
    unfold T at h
    rw [← (M i).D.rep,← map_mul,mul_inv_cancel_left] at h
    exact h.symm
  choose lift mem proj using finiteProjection_lift E
  let t := fun g => R (lift g,1) v
  have ef (g) (i : E) : F (lift g) i = p i (g i) := congrArg (p i) (congrFun (proj g) i)
  obtain ⟨B,orbit,inner,norm,uniq⟩ := harmonic_orbit_kernel p t cyc (by
    intro g h
    simpa only [ef] using gram _ _ (mem g) (mem h))
  have all (a) (ha : a ∈ finiteCylinder E) : B (F a) = R (a,1) v := by
    apply uniq
    · intro g
      simpa only [ef] using gram _ _ (mem g) ha
    have h := (gram _ _ ha ha).trans (inner (F a) (F a)).symm
    have hh := congrArg (fun c : ℂ => ‖c‖) h
    simp only [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,Real.norm_eq_abs,abs_norm] at hh
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh
  refine ⟨B,?_,?_,norm,?_⟩
  · intro y hy
    have e : F y = F 1 := by
      funext i
      exact congrArg (p i) (congrFun (show finiteProjection E y = 1 from hy.2) i)
    rw [← all y hy.1,e,all 1 (finiteCylinder E).one_mem]
    exact traceRight_one _ _ v
  · have h : F 1 = u₁ := by
      funext i
      change (M i).D.ρ (σ₀ i) (originalEquiv i.val (M i) 1) (u₁ i) = _
      rw [map_one]
      apply ((M i).D.ρ (σ₀ i) 1).injective
      rw [← (M i).D.rep,one_mul]
    rw [← h,all 1 (finiteCylinder E).one_mem]
    exact traceRight_one _ _ v
  intro w m x
  let b := (harmonicInsert w.val m).1
  have hb : b ∈ finiteCylinder E := by
    intro j hj
    rw [show b j = 1 from harmonic_insert_other _ _ _ (fun eq => hj (eq.symm ▸ w.property))]
    exact (integralPGL (fieldAt j)).one_mem
  symm
  apply uniq
  · intro g
    let a := lift g
    have ha : b⁻¹*a ∈ finiteCylinder E :=
      (finiteCylinder E).mul_mem ((finiteCylinder E).inv_mem hb) (mem g)
    have e := (R (b,1)).inner_map_map (B (F (b⁻¹*a))) (B x)
    rw [inner,all _ ha,← traceRight_mul,Prod.mk_mul_mk,mul_inv_cancel_left,one_mul] at e
    refine e.trans (prod_congr rfl ?_)
    intro i _
    by_cases hi : i = w
    · subst i
      rw [Function.update_self,← ef g w]
      let d := originalEquiv w.val (M w)
      have h := (LinearMap.norm_map_iff_inner_map_map (𝕜:=ℂ)
        ((M w).D.ρ (σ₀ w) (d (b w.val)))).mp ((M w).D.norm _ _)
        (F (b⁻¹*a) w) (x w)
      change ⟪(M w).D.ρ (σ₀ w) (d (b w.val))
        ((M w).D.ρ (σ₀ w) (d ((b w.val)⁻¹*a w.val)) (u₁ w)),_⟫_ℂ = _ at h
      rw [← (M w).D.rep,← map_mul,mul_inv_cancel_left,
        show d (b w.val) = _ from harmonic_insert_here w.val (M w) m] at h
      exact h.symm
    rw [Function.update_of_ne hi,← ef g i]
    change ⟪p i ((b i.val)⁻¹*a i.val),x i⟫_ℂ = _
    rw [show b i.val = 1 from harmonic_insert_other _ _ _ (fun e => hi (Subtype.ext e)),
      inv_one,one_mul]
  rw [LinearIsometryEquiv.norm_map,norm,norm]
  apply prod_congr rfl
  intro i _
  by_cases hi : i = w
  · subst i
    rw [Function.update_self,(M w).D.norm]
  rw [Function.update_of_ne hi]

include hN hD in
theorem harmonic_orbit_pattern
    (j : InfinitePlace ℚ)
    (exh : ∀ w, harmonicExhaustiveTemperedDual w (M w))
    (fell : ∀ w, harmonicFell (M w).D (σ₀ w))
    (ir : ∀ w i, harmonicHilbertIrred (M w).D i)
    (ind : ∀ w, harmonicUnitaryInductionCriterion w (M w))
    (principal : ∀ (w : P) (β : ℂˣ),
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) →
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)⁻¹ →
      ∀ Y : Submodule ℂ (LocalPGL (fieldAt w) → ℂ), Y ≠ ⊥ →
      (∀ f ∈ Y, harmonicSmoothInduced w β f) →
      (∀ g : LocalPGL (fieldAt w), ∀ f ∈ Y, (fun x => f (x*g)) ∈ Y) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ Y)
    (cond : ∀ v, ((J v).label (σ₀ v)).1 = Nlev.factorization (harmonicRatNorm v))
    (sign : ∀ p : ℕ, p.Prime → p ∣ Nlev →
      (labelSign ((J (W p)).label (σ₀ (W p))).2 : ℂ) = ((η p:ℤ):ℂ))
    (n : ℕ)
    (T : Submodule ℂ H) (red : harmonicReducing ν T)
    (irr : ∀ Y, Y ≤ T → Y ≠ ⊥ → harmonicReducing ν Y → Y = T)
    (v : H)
    (coeff : ∀ a ∈ finiteCylinder E, ⟪v,R (a,1) v⟫_ℂ =
      ∏ i : E, ⟪u₁ i,(M i).D.ρ (σ₀ i) (originalEquiv i.val (M i) (a i.val)) (u₁ i)⟫_ℂ)
    (image : v ∈ T)
    (adm : ∀ i : E, harmonicAdmissible (M i).D (σ₀ i))
    (sm : v ∈ harmonicFiniteSmooth ν (fun _ => 2*n+1))
    (l : ℕ → ℂ)
    (base : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev →
      harmonicDegreeOne (W p) ν v = ((Real.sqrt p:ℂ)*l p) • v)
    (bound : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → ¬ p ∣ D.natAbs → ‖l p‖ ≤ 2)
    (ε : ℤˣ) (he : (ε:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p))
    (neg : patternRoot ε n * (∏ p : S, η p.val) = -1) :
    ∃ z : harmonicFiniteSmooth ν (fun _ => 2*n+1), z.val = v ∧ z ≠ 0 ∧
    let a := harmonicAxisPositive (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) z))
    let term := fun (s : ℂ) (i : ℕ) =>
      (rationalKronecker D (i+1):ℂ) * (a (i+1) / a 1) / (↑((i:ℝ)+1):ℂ)^s
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, (n:ℝ)+3 < s.re →
        Summable (fun i => ‖term s i‖) ∧ HasSum (term s) (L s)) ∧
      L (n+1:ℕ) = 0 ∧
      ∀ L' : ℂ → ℂ, Differentiable ℂ L' → ∀ B : ℝ,
        (∀ x : ℝ, B < x → HasSum (term x) (L' x)) → L' = L := by
  obtain ⟨B,tail,eq,norm,act⟩ := harmonic_orbit_tensor ν Nlev D M J σ₀ (fun i => ir i _) v coeff
  subst v
  exact harmonic_admissible_pattern ν Nlev D hN hD η M J σ₀ j exh fell ir ind principal cond sign
    n T red irr B image norm adm sm tail act l base bound ε he neg

end QuadraticTwists.Hilbert.Hecke
