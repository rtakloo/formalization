import HilbertHarmonicArchSmoothing
import HilbertTTRealCover
import HilbertRealMajorant

/-! §24, lines 5416–5421. Control the quotient multiplicity of
a growing compact window at a single infinite place. Cover the
inverse by the triangular translates of WW-F543, then use right
invariance on the quotient. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Set Filter
open scoped Classical Pointwise ENNReal Topology
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

theorem harmonic_height_cover (n : ℕ) :
    ∃ T : Finset RealPGL, T.card ≤ 6*2^n ∧
      ∀ x, realHeight x ^ 2 ≤ (2:ℝ)^n → ∃ t ∈ T, t*x ∈ ttRealCore := by
  induction n with
  | zero =>
    refine ⟨∅,by simp,fun x hx => ?_⟩
    linarith [tt_real_height_sq x]
  | succ n ih =>
    obtain ⟨T,hT,cover⟩ := ih
    let M := 2^n
    have hm : 0 < M := by unfold M; positivity
    let I := Finset.Icc (-(M:ℤ)) (M:ℤ)
    let a := fun r => realClass (ttRealShear M hm r)
    let b := fun r => realClass (ttRealShear M hm r * ttRealExchange)
    refine ⟨T ∪ (I.image a ∪ I.image b),?_,?_⟩
    · have hi : I.card ≤ 3*M := by unfold I; rw [Int.card_Icc]; omega
      refine (Finset.card_union_le _ _).trans
        ((Nat.add_le_add hT ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (Finset.card_image_le.trans hi) (Finset.card_image_le.trans hi)))).trans ?_)
      unfold M
      rw [pow_succ]
      omega
    intro x hx
    by_cases h : realHeight x ^ 2 ≤ (2:ℝ)^n
    · obtain ⟨t,ht,e⟩ := cover x h
      exact ⟨t,Finset.mem_union_left _ ht,e⟩
    have hM : (M:ℝ) = 2^n := by simp [M]
    have hs := tt_real_shell_cover M hm (show x ∈ {z | (M:ℝ) ≤ realHeight z ^ 2 ∧
        realHeight z ^ 2 ≤ 2*(M:ℝ)} by
      rw [pow_succ (2:ℝ) n] at hx
      exact ⟨by linarith,by linarith⟩)
    obtain ⟨r,hr,he⟩ := mem_iUnion₂.mp hs
    rcases he with he|he
    · exact ⟨a r,Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem a hr)),he⟩
    exact ⟨b r,Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem b hr)),he⟩

theorem harmonic_right_packing {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [Countable Γ]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    {K : Set G} (hk : IsCompact K) :
    ∃ N : ℕ, ∀ (T : Finset RealPGL) (a : RealPGL → G) (S : Set G),
      (∀ x ∈ S, ∃ t ∈ T, x * (a t)⁻¹ ∈ K) →
      (μ.restrict S).map (leftProjection Γ) ≤
        ((T.card:ℝ≥0∞) * N) • leftVolume Γ μ := by
  obtain ⟨N,hN⟩ := tt_left_compact_bound Γ μ hk
  refine ⟨N,fun T a S cover => Measure.le_iff.mpr fun B hb => ?_⟩
  rw [Measure.map_apply (leftProjection_measurable Γ) hb,
    Measure.restrict_apply (leftProjection_measurable Γ hb),Measure.smul_apply,smul_eq_mul]
  let U := fun t => (fun x => x * (a t)⁻¹) ⁻¹'
    (leftProjection Γ ⁻¹' (quotientRight Γ (a t) ⁻¹' B) ∩ K)
  have sub : leftProjection Γ ⁻¹' B ∩ S ⊆ ⋃ t ∈ T, U t := by
    rintro x ⟨hx,hs⟩
    obtain ⟨t,ht,he⟩ := cover x hs
    refine mem_iUnion₂.mpr ⟨t,ht,?_,he⟩
    simpa only [mem_preimage,quotientRight_project,inv_mul_cancel_right] using hx
  apply (measure_mono sub).trans
  apply (measure_biUnion_finset_le (μ:=μ) T U).trans
  have h (t) : μ (U t) ≤ (N:ℝ≥0∞) * leftVolume Γ μ B := by
    unfold U
    rw [measure_preimage_mul_right]
    have hi := hN _ (quotientRight_measurable Γ (a t) hb)
    rwa [(quotientRight_preserving Γ μ (a t)).measure_preimage hb.nullMeasurableSet] at hi
  refine (Finset.sum_le_sum fun t (_ : t ∈ T) => h t).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable
  traceQuotientHausdorff traceQuotientOpens trace_product_haar trace_product_right

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "G" => TraceGroup F
local notation "V" => InfinitePlace F
local notation "Γ" => MonoidHom.range (diagonalPGL F)

def harmonicDilation (j : V) (u : ℝ) : G :=
  (1,Pi.mulSingle j (harmonicAffine (((u^2-1 : ℝ):ℂ) * Complex.I))⁻¹)

theorem harmonic_affine_height (u : ℝ) (hu : 1 ≤ u) :
    realHeight (harmonicAffine (((u^2-1 : ℝ):ℂ) * Complex.I)) ≤ 2*u := by
  let s := ((u^2-1 : ℝ):ℂ) * Complex.I
  have e : 1+s.im = u^2 := by simp [s,-Complex.ofReal_pow,-Complex.ofReal_sub]
  have he : 0 < 1+s.im := by rw [e]; positivity
  change realHeight (harmonicAffine s) ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [harmonicAffine,dif_pos he,tt_real_height_formula]
  change frobSq (harmonicAffineMat s) / |(harmonicAffineMat s).det| ≤ _
  rw [harmonic_affine_det,abs_of_pos he,div_le_iff₀ he]
  have er : s.re = 0 := by simp [s,-Complex.ofReal_pow,-Complex.ofReal_sub]
  simp [frobSq,harmonicAffineMat,e,er]
  nlinarith [show 1 ≤ u^4 by exact one_le_pow₀ hu]

omit [IsTotallyReal F] [Countable F] in
theorem harmonic_height_window (j : V) {K L : Set G} (hk : IsCompact K) (hl : IsCompact L) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ u : ℝ, 1 ≤ u → ∀ x ∈ K * {harmonicDilation j u} * L,
      realHeight (x.2 j)⁻¹ ^ 2 ≤ A * u^2 := by
  have hc : Continuous (fun x : G => realHeight (x.2 j)⁻¹) :=
    realHeight_cont.comp ((continuous_apply j).comp continuous_snd).inv
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨D,hD⟩ := hl.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 ((D*2*B)^2),le_max_left _ _,?_⟩
  rintro u hu _ ⟨_,⟨k,hk,d,hd,rfl⟩,l,hl,rfl⟩
  rw [mem_singleton_iff] at hd
  subst d
  simp only [Prod.snd_mul,Pi.mul_apply,mul_inv_rev,harmonicDilation,Pi.mulSingle_eq_same,inv_inv]
  have hb := (le_abs_self _).trans (hB k hk)
  have hd := (le_abs_self _).trans (hD l hl)
  have he := harmonic_affine_height u hu
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg u))
  rw [← mul_pow]
  apply pow_le_pow_left₀ (height_pos _).le
  refine (height_mul _ _).trans ?_
  rw [show D*2*B*u = D*(2*u*B) by ring]
  exact mul_le_mul hd ((height_mul _ _).trans (mul_le_mul he hb (height_pos _).le (by positivity)))
    (height_pos _).le ((height_pos _).le.trans hd)

omit [IsTotallyReal F] in
theorem harmonic_core_window (j : V) {K L : Set G} (hk : IsCompact K) (hl : IsCompact L) :
    ∃ W : Set G, IsCompact W ∧ ∀ u : ℝ, ∀ x ∈ K * {harmonicDilation j u} * L,
      ∀ t : RealPGL, t * (x.2 j)⁻¹ ∈ ttRealCore → x * ((1,Pi.mulSingle j t) : G)⁻¹ ∈ W := by
  let f := fun p : G × RealPGL => (p.1.1,Function.update p.1.2 j p.2⁻¹)
  have hc : Continuous f := by
    apply Continuous.prodMk continuous_fst.fst
    apply continuous_pi
    intro i
    by_cases h : i = j
    · subst i
      simp only [Function.update_self]
      exact continuous_snd.inv
    simp only [Function.update_of_ne h]
    exact (continuous_apply i).comp continuous_fst.snd
  refine ⟨_,((hk.mul hl).prod tt_real_core_compact).image hc,?_⟩
  rintro u _ ⟨_,⟨k,hk,d,hd,rfl⟩,l,hl,rfl⟩ t ht
  rw [mem_singleton_iff] at hd
  subst d
  refine ⟨(k*l,_),⟨mul_mem_mul hk hl,ht⟩,?_⟩
  apply Prod.ext
  · simp [f,harmonicDilation]
  funext i
  by_cases h : i = j
  · subst i
    simp [f]
  simp [f,Function.update_of_ne h,harmonicDilation,Pi.mulSingle_eq_of_ne h]

theorem harmonic_dilation_bound
    (ν : InfinitePlace F → Measure RealPGL) [∀ i, (ν i).IsHaarMeasure]
    (j : V) {K L : Set G} (hk : IsCompact K) (hl : IsCompact L) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 ≤ u →
      (((finitePGLHaar F).prod (Measure.pi ν)).restrict
        (K * {harmonicDilation j u} * L)).map (leftProjection Γ) ≤
          ENNReal.ofReal (C*u^2) • traceVolume (finitePGLHaar F) ν := by
  obtain ⟨A,hA,hx⟩ := harmonic_height_window j hk hl
  obtain ⟨W,hw,ht⟩ := harmonic_core_window j hk hl
  obtain ⟨N,hN⟩ := harmonic_right_packing Γ ((finitePGLHaar F).prod (Measure.pi ν)) hw
  refine ⟨12*A*((N:ℝ)+1),by positivity,?_⟩
  intro u hu
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near (one_le_mul_of_one_le_of_one_le hA
    (one_le_pow₀ (n:=2) hu)) (by norm_num : (1:ℝ) < 2)
  obtain ⟨T,hT,cover⟩ := harmonic_height_cover (n+1)
  apply (hN T (fun t => (1,Pi.mulSingle j t)) _ ?_).trans
  · have hcard : (T.card:ℝ) ≤ 12*A*u^2 := by
      have hh : (T.card:ℝ) ≤ 6*2^(n+1) := by exact_mod_cast hT
      rw [pow_succ] at hh
      linarith
    have he : (T.card:ℝ)*N ≤ 12*A*((N:ℝ)+1)*u^2 := by
      rw [show 12*A*((N:ℝ)+1)*u^2 = 12*A*u^2*((N:ℝ)+1) by ring]
      exact mul_le_mul hcard (by linarith) (by positivity) (by positivity)
    have hle := ENNReal.ofReal_le_ofReal he
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast] at hle
    exact Measure.le_iff.mpr fun B _ => by
      rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
      exact mul_le_mul_of_nonneg_right hle (zero_le _)
  intro x h
  obtain ⟨t,hmem,he⟩ := cover _ ((hx u hu x h).trans hn'.le)
  exact ⟨t,hmem,ht u x h t he⟩

end QuadraticTwists.Hilbert.Hecke
