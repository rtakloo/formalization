import HilbertHarmonicPacketPattern
import HilbertHarmonicRootProduct

/-! §30, lines 7036–7039. Compare both signs at the same packet vector. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Finset ContinuousLinearMap
open scoped Classical InnerProductSpace ComplexConjugate
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 250000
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
    (J : ∀ v, MixedFamily v (M v))
variable {ι : Type} (component : ∀ w, ι → (M w).D.Ω) {L₀ : Finset ι}
    {B : Set (Ideal (𝓞 ℚ))} {K : ℝ} {r : Places B K → ℕ} {x : ι → Places B K → ℝ}
    (a : L₀)
local notation "σ₀" => (fun w => component w a.val)
local notation "u₁" => (fun v : E => harmonicAxisNew M J σ₀ v)
local notation "u₂" => (fun i : E => (‖u₁ i‖ : ℂ)⁻¹ • u₁ i)

local notation "G" => TraceGroup ℚ
set_option quotPrecheck false
local notation "signs" => (fun p => (labelSign ((J (W p)).label (σ₀ (W p))).2 : ℂ))

include hN hD in
theorem harmonic_packet_central
    (n : ℕ)
    (Q : PacketModel E mixedTraceChar (fun w _ => M w) (fun w _ => component w)
      L₀ r x ν (fun _ => 2*n+1) H)
    (hr : Q.ρ = R) (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ B)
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
    (T : Submodule ℂ H) (red : harmonicReducing ν T)
    (irr : ∀ Y, Y ≤ T → Y ≠ ⊥ → harmonicReducing ν Y → Y = T)
    (image : Q.vector a u₂ ∈ T)
    (adm : ∀ i : E, harmonicAdmissible (M i).D (σ₀ i))
    (sm : Q.vector a u₂ ∈ harmonicArchSpace ν (fun _ => 2*n+1))
    (l : ℕ → ℂ)
    (base : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev →
      harmonicDegreeOne (W p) ν (Q.vector a u₂) = ((Real.sqrt p:ℂ)*l p) • Q.vector a u₂)
    (bound : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → ¬ p ∣ D.natAbs → ‖l p‖ ≤ 2)
    (ε : ℤˣ) (he : (ε:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p))
    : ∃ (Ξ : G →* ℂ) (U : H ≃ₗᵢ[ℂ] H) (σ : ∀ w, (M w).D.Ω)
      (V : ∀ w, (M w).D.X (σ₀ w) ≃ₗᵢ[ℂ] (M w).D.X (σ w))
      (x y : harmonicFiniteSmooth ν (fun _ => 2*n+1)),
      (∀ w (m : InvertibleAt w) v, (M w).D.ρ (σ w) ((M w).H.e (projAt w m)) (V w v) =
        Ξ (harmonicInsert w m) • V w ((M w).D.ρ (σ₀ w) ((M w).H.e (projAt w m)) v)) ∧
      (∀ g v, R g (U v) = Ξ g • U (R g v)) ∧
      (∀ b : (AdeleRing (𝓞 ℚ) ℚ)ˣ, Ξ (mellinRepresentative b) =
        (harmonicIdeleClass hD j (b : mellinClass ℚ)).val) ∧
      x.val = Q.vector a u₂ ∧ ‖x.val‖ = 1 ∧ y.val = U (Q.vector a (fun i => (V i).symm (harmonicAxisNew M J σ i))) ∧
      let a := harmonicAxisPositive (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) x))
      let b := harmonicAxisPositive (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) y))
      a 1 ≠ 0 ∧ b 1 ≠ 0 ∧
      (∀ i : ℕ, 0 < i → b i / b 1 = (rationalKronecker D i:ℂ) * (a i / a 1)) ∧
      ∀ (c d : P → ℂ), harmonicRayRoots Nlev D l signs (c ∘ W) (d ∘ W) →
      ∀ (T : Finset P) (z : P → ℂˣ), (∀ v ∉ T, ‖(z v:ℂ)‖ = 1) →
        (∀ v ∉ T, c v + d v = (z v:ℂ)+(z v:ℂ)⁻¹ ∧ c v * d v = 1) →
        (∀ v ∈ T, ‖c v‖ ≤ 1 ∧ ‖d v‖ ≤ 1) →
      ∀ L : ℂ → ℂ, Differentiable ℂ L → harmonicFullRay c d L →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        (∀ s : ℂ, (n:ℝ)+3 < s.re → HasSum
          (fun i : ℕ => (b (i+1) / b 1) / (↑((i:ℝ)+1):ℂ)^s) (F s)) ∧
        (∀ s : ℂ, F (s+((n:ℂ)+1/2)) = L s) ∧ F ((n:ℂ)+1) = L (1/2) ∧
        (patternRoot ε n * (∏ p : S, η p.val) = -1 → L (1/2) = 0) := by
  let v := Q.vector a u₂
  let k := fun _ : InfinitePlace ℚ => 2*n+1
  have normu (i : E) : ‖u₂ i‖ = 1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (harmonic_axis_new_nonzero M J σ₀ i))]
  have unit : ‖v‖ = 1 := by
    have hh : ⟪v,v⟫_ℂ = 1 := by
      rw [show v = Q.vector a u₂ from rfl,Q.vector_pair]
      exact prod_eq_one fun i _ => by rw [inner_self_eq_norm_sq_to_K,normu]; simp
    rw [inner_self_eq_norm_sq_to_K] at hh
    have h : ‖v‖^2 = (1:ℝ) := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_pow,Complex.ofReal_one] using hh
    nlinarith [norm_nonneg v]
  let A := pairMultilinear (Q.vector a) (Q.vector_pair a)
  have normA (z) : ‖A z‖ = ∏ i, ‖z i‖ := by
    have h := Q.vector_pair a z z
    simp only [inner_self_eq_norm_sq_to_K,Finset.prod_pow] at h
    have heq : ‖Q.vector a z‖^2 = (∏ i, ‖z i‖)^2 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_pow,Complex.ofReal_pow,Complex.ofReal_prod]
      exact h
    exact (sq_eq_sq₀ (norm_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _)).mp heq
  have tail (y) (hy : y ∈ omittedUnits E) (z) : R (y,1) (A z) = A z := by
    change R (y,1) (Q.vector a z) = Q.vector a z
    rw [harmonic_packet_cylinder ν k Q hr bad a z y hy.1]
    apply congrArg (Q.vector a)
    funext i
    have eq : y i.val = 1 := congrFun (show finiteProjection E y = 1 from hy.2) i
    rw [eq,map_one,packetBad_one]
  have act (w : E) (m : InvertibleAt w.val) z : R (harmonicInsert w.val m) (A z) =
      A (Function.update z w ((M w).D.ρ (σ₀ w) ((M w).H.e (projAt w.val m)) (z w))) := by
    let g := (harmonicInsert w.val m).1
    have hg : g ∈ finiteCylinder E := by
      intro j hj
      rw [show g j = 1 from harmonic_insert_other _ _ _ (fun e => hj (e.symm ▸ w.property))]
      exact (integralPGL (fieldAt j)).one_mem
    change R (g,1) (Q.vector a z) = Q.vector a _
    rw [harmonic_packet_cylinder ν k Q hr bad a z g hg]
    apply congrArg (Q.vector a)
    funext i
    by_cases h : i = w
    · subst i
      simp only [g,Function.update_self,harmonic_insert_here]
    have ne : i.val ≠ w.val := fun e => h (Subtype.ext e)
    simp only [g,Function.update_of_ne h,harmonic_insert_other _ _ _ ne,map_one,packetBad_one]
  let d := fun w : E => ((J w).label (σ₀ w)).1
  let N := wwLevelIdeal E d
  have fixed : v ∈ KLFixed ν (harmonicArchSpace ν k) N := by
    refine ⟨sm,?_⟩
    intro y hy
    have cyl : y ∈ finiteCylinder E := fun w _ => harmonic_level_unit_mem w N hy
    unfold v
    rw [harmonic_packet_cylinder ν k Q hr bad a u₂ y cyl]
    apply congrArg (Q.vector a)
    funext i
    have h := hy i.val
    rw [show N = wwLevelIdeal E d from rfl,wwLevelIdeal_exponent,dif_pos i.property,kOneImage_eq] at h
    obtain ⟨m,hm,e⟩ := h
    rw [← e,map_smul]
    have eq : originalEquiv i.val (M i) (pglAtHomeo i.val (projAt i.val m)) =
        (M i).H.e (projAt i.val m) := by
      change (M i).H.e ((pglAtHomeo i.val).symm (pglAtHomeo i.val _)) = _
      rw [Homeomorph.symm_apply_apply]
    rw [Function.comp_apply,eq]
    exact congrArg (fun z => (‖u₁ i‖ : ℂ)⁻¹ • z) (((J i).family.table (σ₀ i)).fixed m hm)
  let w : harmonicFiniteSmooth ν k := ⟨v,harmonic_level_incl ν k N (wwLevelIdeal_ne E d) fixed⟩
  let C := ∏ i : E, (‖u₁ i‖:ℂ)
  have hn : C ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (harmonic_axis_new_nonzero M J σ₀ i))
  have scale : A u₁ = C • v := by
    change A u₁ = (∏ i : E, (‖u₁ i‖:ℂ)) • A u₂
    rw [← A.map_smul_univ]
    apply congrArg A
    funext i
    exact (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr (harmonic_axis_new_nonzero M J σ₀ i))) _).symm
  have smu : A u₁ ∈ harmonicFiniteSmooth ν k := scale.symm ▸
    (harmonicFiniteSmooth ν k).smul_mem C w.property
  have baseA (p : ℕ) (pr : p.Prime) (hp : ¬ p ∣ Nlev) :
      harmonicDegreeOne (W p) ν (A u₁) = ((Real.sqrt p:ℂ)*l p) • A u₁ := by
    obtain ⟨L,hL⟩ := harmonic_degree_operator (W p) ν
    rw [scale,← hL,map_smul,hL,show v = Q.vector a u₂ from rfl,base p pr hp,smul_comm]
  obtain ⟨Ξ,U,σ,V,x₀,y,hv,hu,tor,hx,hy,ha,hb,ht,hs⟩ :=
    harmonic_actual_expansion ν Nlev D hN hD M J σ₀ j exh fell ir cond n A normA smu tail act l baseA
  have row := harmonic_actual_row ν Nlev D hN hD M J σ₀ cond n A smu tail act l baseA x₀ hx ha
  let f := fun z => harmonicAxisPositive (harmonicUpperAxis n (harmonicRealization ν k z))
  let b := f y
  obtain ⟨tw,_⟩ := harmonic_row_twist row hD (fun i => b i / b 1) ht
  have eq : x₀ = C • w := Subtype.ext (hx.trans scale)
  have coef (i : ℕ) (hi : 0 < i) : f x₀ i / f x₀ 1 = f w i / f w 1 := by
    rw [eq]
    exact harmonic_packet_rescale ν n w N fixed C hn i hi
  have hw : f w 1 ≠ 0 := by
    have e := coef 1 one_pos
    have h₀ : f x₀ 1 ≠ 0 := ha
    intro h
    rw [div_self h₀,h,div_zero] at e
    exact one_ne_zero e
  have kr (i : ℕ) (hi : 0 < i) : b i / b 1 = (rationalKronecker D i:ℂ) * (f w i / f w 1) :=
    (ht i hi).trans (congrArg _ (coef i hi))
  refine ⟨Ξ,U,σ,V,w,y,hv,hu,tor,rfl,unit,hy,hw,hb,kr,?_⟩
  intro c d roots T' z hz hg ht' L hL ray
  have bd (v : P) : ‖c v‖ ≤ 1 ∧ ‖d v‖ ≤ 1 := by
    by_cases h : v ∈ T'
    · exact ht' v h
    obtain ⟨hc,hd⟩ := harmonic_good_root_norm (hz v h) (hg v h).1 (hg v h).2
    exact ⟨hc.le,hd.le⟩
  obtain ⟨u,factors,B',ray'⟩ := harmonic_root_full_ray c d bd L ray
  have result : ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        (∀ s : ℂ, (n:ℝ)+3 < s.re → HasSum
          (fun i : ℕ => (b (i+1) / b 1) / (↑((i:ℝ)+1):ℂ)^s) (F s)) ∧
        (∀ s : ℂ, F (s+((n:ℂ)+1/2)) = L s) ∧ F ((n:ℂ)+1) = L (1/2) := by
    refine harmonic_ray_translate (harmonic_row_factors tw) n (w:=u) ?_
      (fun s h => (hs s h).1) L hL B' ray'
    refine ⟨factors.1,factors.2.1,?_⟩
    intro p hp
    obtain ⟨e,d'⟩ := harmonic_ray_rescale hD roots n p hp
    have h := factors.2.2 p hp
    dsimp only at h ⊢
    simp only [Function.comp_apply] at e d'
    rw [e,d'] at h
    exact h
  obtain ⟨F,hF,series,shift,central⟩ := result
  refine ⟨F,hF,series,shift,central,?_⟩
  intro neg
  obtain ⟨w',hw',_,G₀,_,_,zero,uniq⟩ := harmonic_packet_pattern ν Nlev D hN hD η M J component a
    n Q hr bad j exh fell ir ind principal cond sign T red irr image adm sm l base bound ε he neg
  have same : w' = w := Subtype.ext hw'
  subst w'
  have FG : F = G₀ := by
    apply uniq F hF ((n:ℝ)+3)
    intro t ht
    have h := series t (by simpa using ht)
    simp only [kr _ (Nat.succ_pos _)] at h
    exact h
  rw [← central,FG]
  simpa using zero

end QuadraticTwists.Hilbert.Hecke
