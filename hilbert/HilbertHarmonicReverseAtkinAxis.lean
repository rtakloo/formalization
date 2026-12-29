import HilbertHarmonicFixedConductor
import HilbertHarmonicGoodPointwise
import HilbertHarmonicAtkinCuspImage

/-! §30, lines 7025–7034 and §22, line 5096. Identify the original
Atkin–Lehner sign on a level vector in an irreducible summand of exact
conductor. No identification with a chosen tensor is required. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5000

local notation "P" => FinitePlace ℚ
local notation "m₀" => finitePGLHaar ℚ
local notation "Forms" => ({z : ℂ // 0 < Complex.im z} → ℂ)

open ContinuousLinearMap in
/-- At conductor one the inserted Fricke element acts by the local sign on
every vector in the summand fixed by the specified level. -/
theorem harmonic_reverse_fricke
    (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
    (w : P) (p : ℕ) (hp : p.Prime) (hw : harmonicRatNorm w = p)
    (A : Ideal (𝓞 ℚ)) (lev : localExponent A w = 1)
    (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 ℚ)) w))
    (D : MixedFamily w L) (σ : L.D.Ω) (cond : (D.label σ).1 = 1)
    (T X : Submodule ℂ (Lp ℂ 2 (traceVolume m₀ ν)))
    (red : harmonicReducing ν T)
    (irr : ∀ Y, Y ≤ T → Y ≠ ⊥ → harmonicReducing ν Y → Y = T)
    (slice : harmonicHasSlice w L m₀ ν T σ)
    (v : KLFixed ν X A) (mem : v.val ∈ T) :
    traceRight m₀ ν (ttFiniteInsert w (harmonicSteinbergW w p hp),1) v.val =
      (labelSign (D.label σ).2 : ℂ) • v.val := by
  obtain ⟨a,hin,ha⟩ := slice
  have hn : a (L.h σ) ≠ 0 := by
    intro h
    have e := a.injective (h.trans (map_zero a).symm)
    have hu := L.H.unit σ
    simp [e] at hu
  obtain ⟨B,act,tot⟩ := harmonic_slice_total w m₀ ν L σ a.toContinuousLinearMap ha
    T red.1 red.2 (fun Y sub ne cl inv => irr Y sub ne ⟨cl,inv⟩) _ (hin _) hn
  -- Detect the difference, since one fixed projection of the vector can vanish.
  by_contra h
  obtain ⟨b,hb,ne⟩ := harmonic_find_slice B _ (sub_ne_zero.mpr h)
    (tot (T.sub_mem (red.2 _ _ mem) (T.smul_mem _ mem)))
  have fix : adjoint b v.val ∈ invariantSpace L.D (D.family.levels 1) σ := by
    intro k hk
    obtain ⟨r,hr,rfl⟩ := (D.family.member 1 k).mp hk
    have hu : ttFiniteInsert w (pglAtHomeo w (projAt w r)) ∈ KLLevelSet A := by
      intro j
      by_cases e : j = w
      · subst j
        rw [tt_finsert_same,lev,kOneImage_eq]
        exact ⟨r,hr,rfl⟩
      rw [tt_finsert_other _ _ e]
      exact harmonic_kl_one A j
    exact (tt_mixed_adjoint w L ν σ b (act b hb) (projAt w r) v.val).symm.trans
      (congrArg (adjoint b) (v.property.2 _ hu))
  obtain ⟨s,hs⟩ := (harmonic_new_line w L D σ 1 cond).2.2 _ fix
  have proj := tt_mixed_adjoint w L ν σ b (act b hb)
    ((pglAtHomeo w).symm (harmonicSteinbergW w p hp)) v.val
  rw [Homeomorph.apply_symm_apply] at proj
  apply ne
  rw [map_sub,map_smul,proj,sub_eq_zero]
  change L.D.ρ σ (originalEquiv w L (harmonicSteinbergW w p hp)) (adjoint b v.val) = _
  rw [← hs,map_smul,harmonic_steinberg_local_fricke w L D σ p hp hw cond]
  exact smul_comm _ _ _

/-- The rational representative differs on the left from the one-place
Fricke insertion by an element of the prescribed global level. -/
theorem harmonic_reverse_atkin_level
    (N p : ℕ) (hN : Squarefree N) (hp : p.Prime) (dv : p ∣ N)
    (A : Ideal (𝓞 ℚ))
    (lev : ∀ w : P, localExponent A w = N.factorization (harmonicRatNorm w))
    (b d : ℤ) (bez : (p:ℤ)*d-((N/p:ℕ):ℤ)*b = 1)
    (W : (LocalMat ℚ)ˣ) (mat : W.val = !![(p:ℚ),b;N,(p:ℚ)*d]) :
    let w := harmonicRatPlace p
    let u := ttFiniteInsert w (harmonicSteinbergW w p hp)
    finiteDiagonal ℚ (localClass W) * u⁻¹ ∈ KLLevelSet A := by
  intro w u j
  let g := finiteDiagonal ℚ (localClass W)
  change g j * (ttFiniteInsert w (harmonicSteinbergW w p hp) j)⁻¹ ∈
    kOneImage j (localExponent A j)
  rw [lev]
  by_cases hj : j = w
  · subst j
    have hw : harmonicRatNorm w = p := (harmonic_rat_place p hp).2
    obtain ⟨k,hk,he⟩ := harmonic_atkin_here N p hp dv b d bez W mat w hw
    change g w = _ at he
    rw [tt_finsert_same,he,mul_inv_cancel_right,hw,Nat.factorization_eq_one_of_squarefree hN hp dv]
    exact hk
  rw [tt_finsert_other _ _ hj,inv_one,mul_one]
  exact harmonic_atkin_away N p hp dv b d bez W mat j fun h =>
    hj ((harmonic_rat_inverse j).symm.trans (congrArg harmonicRatPlace h))

/-- The upper axis of an adelized level vector, up to any nonzero scale,
has the Atkin–Lehner eigenvalues of its local conductor-one labels. -/
theorem harmonic_reverse_atkin_axis
    (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
    (N n : ℕ) (hN : Squarefree N) (f : Forms)
    (A : Ideal (𝓞 ℚ))
    (lev : ∀ w : P, localExponent A w = N.factorization (harmonicRatNorm w))
    (M : ∀ w : P, TracePlace w (mixedTraceChar w)
      (localExponent (differentIdeal ℤ (𝓞 ℚ)) w))
    (J : ∀ w, MixedFamily w (M w)) (σ : ∀ w, (M w).D.Ω)
    (T : Submodule ℂ (Lp ℂ 2 (traceVolume m₀ ν)))
    (red : harmonicReducing ν T)
    (irr : ∀ Y, Y ≤ T → Y ≠ ⊥ → harmonicReducing ν Y → Y = T)
    (slice : ∀ w, harmonicHasSlice w (M w) m₀ ν T (σ w))
    (cond : ∀ w, ((J w).label (σ w)).1 = localExponent A w)
    (v : KLFixed ν (harmonicArchSpace ν (fun _ => 2*(n+1)+1)) A)
    (mem : v.val ∈ T)
    (φ : TraceQuotient ℚ → ℂ) (hc : Continuous φ)
    (ha : ⇑v.val =ᵐ[traceVolume m₀ ν] φ)
    (c : ℂ) (cn : c ≠ 0)
    (axis : ∀ z : {z : ℂ // 0 < z.im}, harmonicUpperAxis (n+1) φ z.val = c * f z) :
    harmonicAtkinSigns N n f (fun p =>
      squarefreeUnit ((J (harmonicRatPlace p)).label (σ (harmonicRatPlace p))).2) := by
  let F := fun z => harmonicUpperAxis (n+1) φ z / c
  have eq : f = fun z => F z.val := by
    funext z
    exact ((congrArg (· / c) (axis z)).trans (mul_div_cancel_left₀ _ cn)).symm
  rw [eq]
  intro p hp dv b d bez
  let w := harmonicRatPlace p
  have hw : harmonicRatNorm w = p := (harmonic_rat_place p hp).2
  have level : localExponent A w = 1 := by
    rw [lev,hw,Nat.factorization_eq_one_of_squarefree hN hp dv]
  let u := ttFiniteInsert w (harmonicSteinbergW w p hp)
  let ε : ℂ := labelSign ((J w).label (σ w)).2
  have fricke := harmonic_reverse_fricke ν w p hp hw A level (M w) (J w) (σ w)
    ((cond w).trans level) T _ red irr (slice w) v mem
  change traceRight m₀ ν (u,1) v.val = ε • v.val at fricke
  have det : (p:ℚ)*((p:ℚ)*d)-(b:ℚ)*N = p := by
    let m := N/p
    have hm : p*m = N := Nat.mul_div_cancel' dv
    have hbez : (p:ℚ)*d-(m:ℚ)*b = 1 := by exact_mod_cast bez
    rw [← hm,Nat.cast_mul]
    linear_combination (p:ℚ) * hbez
  have ne : (!![(p:ℚ),b;N,(p:ℚ)*d] : LocalMat ℚ).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    exact det.trans_ne (by exact_mod_cast hp.ne_zero)
  let W : (LocalMat ℚ)ˣ := Matrix.GeneralLinearGroup.mkOfDetNeZero _ ne
  let g := finiteDiagonal ℚ (localClass W)
  have fix : g * u⁻¹ ∈ KLLevelSet A :=
    harmonic_reverse_atkin_level N p hN hp dv A lev b d bez W rfl
  have act : traceRight m₀ ν (g,1) v.val = ε • v.val := by
    have factor : ((g,1) : TraceGroup ℚ) = (g * u⁻¹,1) * (u,1) := by
      rw [Prod.mk_mul_mk,inv_mul_cancel_right,one_mul]
    rw [factor,traceRight_mul,fricke,map_smul,v.property.2 _ fix]
  have square : ε * ε = 1 := by
    unfold ε
    cases ((J w).label (σ w)).2 <;> norm_num [labelSign]
  have inv : traceRight m₀ ν (g⁻¹,1) v.val = ε • v.val := by
    apply (traceRight m₀ ν (g,1)).injective
    rw [← traceRight_mul,Prod.mk_mul_mk,mul_inv_cancel,one_mul,
      show ((1,1) : TraceGroup ℚ) = 1 from rfl,traceRight_one,map_smul,act,smul_smul,square,one_smul]
  have eig : ∀ y, φ (quotientRight (diagonalPGL ℚ).range (g⁻¹,1) y) = ε * φ y := by
    intro y
    simpa only [Finset.sum_empty,zero_add] using
      harmonic_finite_pointwise ν v.val φ hc ha (fun _ => 1) (g⁻¹,1) ∅ ε
        (by rw [Finset.sum_empty,zero_add,inv]) y
  have arch := harmonic_arch_point ν (fun _ => 2*(n+1)+1) v.val v.property.1 φ hc ha
  have signs : (squarefreeUnit ((J w).label (σ w)).2 : ℂ) = ε := by
    unfold ε
    cases ((J w).label (σ w)).2 <;> norm_num [labelSign,squarefreeUnit]
  refine harmonic_atkin_restrict N n p dv b d F (squarefreeUnit ((J w).label (σ w)).2 : ℂ) ?_
  intro z hz j t
  have law := harmonic_rational_slash (n+1) φ arch W p b N ((p:ℚ)*d) p rfl det
    (by exact_mod_cast hp.pos) ε eig z hz
  push_cast at law
  refine ⟨law.1,law.2.1,?_⟩
  unfold F
  rw [signs,← mul_div_assoc,← mul_div_assoc]
  exact congrArg (fun x => x / c) law.2.2

end QuadraticTwists.Hilbert.Hecke
