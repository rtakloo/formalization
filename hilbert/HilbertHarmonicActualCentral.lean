import HilbertHarmonicActualExpansion
import HilbertHarmonicAxisHalfPlane
import Mathlib.Data.Nat.Factorization.Induction

/-! §22, line 5097. Prime recurrences and the classical to unitary shift.
The level calculation follows harmonic_original_prime_laws in WW-F801,
retaining both local coefficients throughout. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Finset
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

def harmonicEulerRow (a e d : ℕ → ℂ) : Prop :=
  a 1 = 1 ∧ ∀ p : ℕ, p.Prime → ∀ i : ℕ, 0 < i →
    a (p*i) = e p * a i - d p * (if p ∣ i then a (i/p) else 0)

def harmonicEulerFactors (a e d : ℕ → ℂ) : Prop :=
  a 1 = 1 ∧ (∀ i j : ℕ, 0 < i → 0 < j → i.Coprime j → a (i*j) = a i * a j) ∧
  ∀ p : ℕ, p.Prime → a p = e p ∧ ∀ k : ℕ,
    a (p^(k+2)) = e p * a (p^(k+1)) - d p * a (p^k)

theorem harmonic_row_factors {a e d : ℕ → ℂ} (h : harmonicEulerRow a e d) :
    harmonicEulerFactors a e d := by
  refine ⟨h.1,?_,?_⟩
  · intro i j hi hj
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro cop
      by_cases h1 : i = 1
      · simp [h1,h.1]
      obtain ⟨p,hp,t,rfl⟩ := Nat.exists_prime_and_dvd h1
      have ht := Nat.pos_of_mul_pos_left hi
      have lt : t < p*t := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt ht
      obtain ⟨cp,ct⟩ := Nat.coprime_mul_iff_left.mp cop
      have nd := hp.coprime_iff_not_dvd.mp cp
      rw [mul_assoc,h.2 p hp _ (Nat.mul_pos ht hj),h.2 p hp t ht,ih t lt ht ct]
      by_cases hv : p ∣ t
      · have hd := Nat.div_dvd_of_dvd hv
        rw [if_pos (dvd_mul_of_dvd_left hv j),if_pos hv,Nat.mul_div_right_comm hv,
          ih _ ((Nat.div_le_self t p).trans_lt lt) (Nat.div_pos (Nat.le_of_dvd ht hv) hp.pos)
            (ct.coprime_dvd_left hd)]
        ring
      rw [if_neg hv,if_neg (fun h => (hp.dvd_mul.mp h).elim hv nd)]
      ring
  intro p hp
  constructor
  · simpa [hp.not_dvd_one,h.1] using h.2 p hp 1 one_pos
  intro k
  rw [pow_succ' p (k+1),h.2 p hp _ (pow_pos hp.pos _),if_pos (dvd_pow_self _ (by omega)),
    pow_succ' p k,Nat.mul_div_cancel_left _ hp.pos]

theorem harmonic_row_twist {a e d : ℕ → ℂ} (h : harmonicEulerRow a e d)
    {D : ℤ} (hD : rationalFundamental D) (b : ℕ → ℂ)
    (he : ∀ i : ℕ, 0 < i → b i = (rationalKronecker D i : ℂ) * a i) :
    harmonicEulerRow b (fun p => (rationalKronecker D p:ℂ) * e p)
      (fun p => (rationalKronecker D p:ℂ)^2 * d p) ∧
    ∀ p : ℕ, p.Prime → p ∣ D.natAbs → ∀ i : ℕ, 0 < i → b (p*i) = 0 := by
  obtain ⟨χ,_,_,kr,_⟩ := harmonic_primitive_kronecker hD
  have eq (i : ℕ) (hi : 0 < i) : b i = χ i * a i := by rw [kr i hi,he i hi]
  refine ⟨⟨by rw [eq 1 one_pos,h.1]; simp,?_⟩,?_⟩
  · intro p hp i hi
    dsimp only
    rw [eq _ (Nat.mul_pos hp.pos hi),Nat.cast_mul,map_mul,eq i hi,h.2 p hp i hi,← kr p hp.pos]
    by_cases hd : p ∣ i
    · have hh : χ i = χ p * χ (↑(i/p)) := by
        rw [← map_mul,← Nat.cast_mul,Nat.mul_div_cancel' hd]
      rw [if_pos hd,if_pos hd,eq _ (Nat.div_pos (Nat.le_of_dvd hi hd) hp.pos),hh]
      ring
    rw [if_neg hd,if_neg hd]
    ring
  intro p hp hd i hi
  have hz : χ p = 0 := χ.map_nonunit (fun hu => (ZMod.isUnit_prime_iff_not_dvd hp).mp hu hd)
  rw [eq _ (Nat.mul_pos hp.pos hi),Nat.cast_mul,map_mul,hz,zero_mul,zero_mul]

theorem harmonic_factors_compare {a e d : ℕ → ℂ} (h : harmonicEulerFactors a e d)
    {b : ℕ → ℂ} (δ : ℂ) (hb : harmonicEulerFactors b
      (fun p => e p / (p:ℂ)^δ) (fun p => d p / ((p:ℂ)^δ)^2)) :
    ∀ i : ℕ, 0 < i → a i = b i * (i:ℂ)^δ := by
  have mul (i j : ℕ) : ((↑(i*j:ℕ)):ℂ)^δ = (i:ℂ)^δ * (j:ℂ)^δ := by
    rw [Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
  refine Nat.recOnPrimeCoprime (P:=fun i => 0 < i → a i = b i * (i:ℂ)^δ)
    (by simp) ?_ ?_
  · intro p k hp _
    have hn : (p:ℂ)^δ ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hp.ne_zero))
    induction k using Nat.twoStepInduction with
    | zero => simp [h.1,hb.1]
    | one => rw [pow_one,(h.2.2 p hp).1,(hb.2.2 p hp).1,div_mul_cancel₀ _ hn]
    | more k ih ih' =>
      rw [(h.2.2 p hp).2,(hb.2.2 p hp).2,ih' (pow_pos hp.pos _),ih (pow_pos hp.pos _),pow_succ' p (k+1),mul,pow_succ' p k,mul]
      field_simp
      ring
  intro i j hi hj cop ih jh _
  rw [h.2.1 i j (by omega) (by omega) cop,hb.2.1 i j (by omega) (by omega) cop,
    ih (by omega),jh (by omega),mul]
  ring

theorem harmonic_factors_central {a e d : ℕ → ℂ} (h : harmonicEulerFactors a e d)
    (n : ℕ) (b : ℕ → ℂ) (hb : harmonicEulerFactors b
      (fun p => e p / (p:ℂ)^((n:ℂ)+1/2)) (fun p => d p / ((p:ℂ)^((n:ℂ)+1/2))^2))
    (F L : ℂ → ℂ) (hF : Differentiable ℂ F) (hL : Differentiable ℂ L)
    (B : ℝ)
    (classicalSeries : ∀ s : ℂ, B < s.re → HasSum
      (fun i : ℕ => a (i+1) / (↑((i:ℝ)+1):ℂ)^s) (F s))
    (unitarySeries : ∀ s : ℂ, B < s.re → HasSum
      (fun i : ℕ => b (i+1) / (↑((i:ℝ)+1):ℂ)^s) (L s)) :
    (∀ s : ℂ, F (s+((n:ℂ)+1/2)) = L s) ∧ F ((n:ℂ)+1) = L (1/2) := by
  let δ : ℂ := n+1/2
  have ht : Differentiable ℂ (fun s => F (s+δ)) := hF.comp (differentiable_id.add_const δ)
  have he (s : ℂ) : F (s+δ) = L s := by
    refine (ht.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq
      (hL.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ _)
      (mixed_real_ray_freq B ?_) (Set.mem_univ s)
    intro x hx
    have hs : B < ((x:ℂ)+δ).re := by simp [δ]; linarith [(Nat.cast_nonneg (α:=ℝ) n)]
    apply (classicalSeries _ hs).unique
    convert unitarySeries x hx using 1
    funext i
    have ne : (↑((i:ℝ)+1):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [harmonic_factors_compare h δ hb _ (Nat.succ_pos i),Complex.cpow_add _ _ ne]
    rw [show (↑(i+1:ℕ):ℂ) = (↑((i:ℝ)+1):ℂ) by simp]
    exact mul_div_mul_right _ _ (Complex.cpow_ne_zero_iff.mpr (.inl ne))
  refine ⟨he,?_⟩
  simpa only [show (1/2:ℂ)+δ = (n:ℂ)+1 by unfold δ; ring] using he (1/2)
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace ℚ
local notation "G" => TraceGroup ℚ
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))

variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)
local notation "R" => traceRight (finitePGLHaar ℚ) ν
variable (Nlev : ℕ) (D : ℤ) (hN : Squarefree Nlev) (hD : rationalFundamental D)
local notation "S" => patternPrimes Nlev D
local notation "B₀" => D.natAbs.primeFactors
local notation "W" => harmonicRatPlace

local notation "Λ" => MonoidHom.range (diagonalPGL ℚ)
local notation "E" => harmonicRatSupport Nlev D
variable (M : ∀ v : P, TracePlace v (mixedTraceChar v)
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (J : ∀ v, MixedFamily v (M v)) (σ₀ : ∀ v, (M v).D.Ω)
local notation "u₁" => (fun v : E => harmonicAxisNew M J σ₀ v)

def harmonicPrimeClassical (N n : ℕ) (l s : ℕ → ℂ) (p : ℕ) : ℂ :=
  if p ∣ N then (p:ℂ)^n * (-s p) else (p:ℂ)^n * (Real.sqrt p:ℂ) * l p

def harmonicSecondClassical (N n p : ℕ) : ℂ :=
  if p ∣ N then 0 else (p:ℂ)^(2*n+1)

set_option quotPrecheck false
local notation "signs" => (fun p => (labelSign ((J (W p)).label (σ₀ (W p))).2 : ℂ))
include hN hD in
theorem harmonic_actual_row
    (cond : ∀ v, ((J v).label (σ₀ v)).1 = Nlev.factorization (harmonicRatNorm v))
    (n : ℕ)
    (B : MultilinearMap ℂ (fun i : E => (M i).D.X (σ₀ i)) H)
    (smu : B u₁ ∈ harmonicFiniteSmooth ν (fun _ => 2*n+1))
    (tail : ∀ y ∈ omittedUnits E, ∀ x, R (y,1) (B x) = B x)
    (act : ∀ (w : E) (m : InvertibleAt w.val) x, R (harmonicInsert w.val m) (B x) =
      B (Function.update x w ((M w).D.ρ (σ₀ w) ((M w).H.e (projAt w.val m)) (x w))))
    (l : ℕ → ℂ)
    (base : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev →
      harmonicDegreeOne (W p) ν (B u₁) = ((Real.sqrt p:ℂ)*l p) • B u₁)
    (x : harmonicFiniteSmooth ν (fun _ => 2*n+1)) (hx : x.val = B u₁)
    (hnz : harmonicAxisPositive (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) x)) 1 ≠ 0) :
    let f := harmonicAxisPositive (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) x))
    harmonicEulerRow (fun i => f i / f 1) (harmonicPrimeClassical Nlev n l signs)
      (harmonicSecondClassical Nlev n) := by
  have hd : D.natAbs ≠ 0 := by
    rcases hD with h | ⟨d,rfl,_,hd⟩
    · exact h.2.ne_zero
    rw [Int.natAbs_mul]
    exact mul_ne_zero (by decide) hd.ne_zero
  let r := fun w : E => ((J w).label (σ₀ w)).1
  let A := wwLevelIdeal E r
  have lev (w : P) (hw : w ∈ E) : localExponent A w = ((J w).label (σ₀ w)).1 := by
    rw [show A = wwLevelIdeal E r from rfl,wwLevelIdeal_exponent,dif_pos hw]
  let k : InfinitePlace ℚ → ℕ := fun _ => 2*n+1
  let z : harmonicFiniteSmooth ν k := ⟨B u₁,smu⟩
  obtain ⟨Φ,hΦ,oo,aa⟩ := harmonic_lp_new_tensor ν M J σ₀ E k B smu
    (fun y hy => tail y hy _) (fun i m => act i m _)
  have eq : ⇑(harmonicRealization ν k z) = fun y => Φ y u₁ := funext fun y => (hΦ y).symm
  have fix : z.val ∈ KLFixed ν (harmonicArchSpace ν k) A := by
    apply (harmonic_realization_level ν k A z).mpr
    rw [eq]
    intro a ha y
    obtain ⟨g,rfl⟩ := leftProjection_surj Λ y
    rw [quotientRight_project]
    have cyl : a ∈ finiteCylinder E := fun w _ => harmonic_level_unit_mem w A ha
    have slot (w : P) (hw : w ∈ E) (x : G) :
        Φ (q (x*(ttFiniteInsert w (a w),1))) u₁ = (1:ℂ) * Φ (q x) u₁ := by
      have h := ha w
      rw [lev w hw,kOneImage_eq] at h
      obtain ⟨m,hm,he⟩ := h
      rw [← he,one_mul]
      let i : E := ⟨w,hw⟩
      have fix : (M i).D.ρ (σ₀ i) ((M i).H.e (projAt i.val m)) (u₁ i) = u₁ i :=
        ((J w).family.table (σ₀ w)).fixed m hm
      have fact := aa x i m
      rw [fix,Function.update_eq_self] at fact
      exact fact
    simpa only [prod_const_one,one_mul] using
      harmonic_axis_strip E (fun x => Φ (q x) u₁) (fun _ => 1) a cyl
        (fun x b hb => oo x b hb) slot g
  let u : KLFixed ν (harmonicArchSpace ν k) A := ⟨z.val,fix⟩
  have hn := wwLevelIdeal_ne E r
  have ex : x = z := Subtype.ext hx
  subst x
  let F := harmonicUpperAxis n (harmonicRealization ν k z)
  have per := harmonic_axis_period n _ A ((harmonic_realization_level ν k A z).mp fix)
  have hol := harmonic_upper_hol n _ (harmonic_realization_point ν k z)
  have zero := harmonic_strip_zero _ per (harmonic_upper_strip ν n z)
  refine ⟨div_self hnz,?_⟩
  intro p pr i hi
  have law : harmonicTranslateLaw F p (harmonicSecondClassical Nlev n p)
      (harmonicPrimeClassical Nlev n l signs p) := by
    unfold harmonicSecondClassical harmonicPrimeClassical F
    have hw := (harmonic_rat_place p pr).2
    by_cases h : p ∣ Nlev
    · have mem : W p ∈ E := mem_image.mpr ⟨p,Nat.mem_primeFactors.mpr
        ⟨pr,dvd_mul_of_dvd_left h _,mul_ne_zero hN.ne_zero hd⟩,rfl⟩
      let i : E := ⟨W p,mem⟩
      have hi : ((J i).label (σ₀ i)).1 = 1 := by
        rw [cond,hw]
        exact Nat.factorization_eq_one_of_squarefree hN pr h
      have hc : Continuous (fun y => Φ y u₁) := eq ▸ (harmonicRealization ν k z).continuous
      have rep : ⇑u.val =ᵐ[traceVolume (finitePGLHaar ℚ) ν] fun y => Φ y u₁ :=
        (harmonic_realization_ae ν k z).trans (Filter.EventuallyEq.of_eq eq)
      have hu := harmonic_steinberg_slot_U ν M J σ₀ E Φ aa n A hn u hc rep i p pr hw hi
      have ne : (Real.sqrt p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (by exact_mod_cast pr.pos)).ne'
      rw [if_pos h,if_pos h,eq]
      have t := harmonic_level_U_translate n p pr.pos (fun y => Φ y u₁)
        (-(labelSign ((J i).label (σ₀ i)).2:ℂ) / (Real.sqrt p:ℂ))
        (by intro y; rw [hu,mul_div_cancel₀ _ ne])
      rw [mul_assoc,mul_div_cancel₀ _ ne] at t
      exact t
    have away : localExponent A (W p) = 0 := by
      by_cases mem : W p ∈ E
      · rw [lev _ mem,cond,hw,Nat.factorization_eq_zero_of_not_dvd h]
      rw [show A = wwLevelIdeal E r from rfl,wwLevelIdeal_exponent,dif_neg mem]
    rw [if_neg h,if_neg h]
    exact harmonic_good_pointwise ν (W p) A n u _ (harmonicRealization ν k z).continuous
      (harmonic_realization_ae ν k z) away p pr hw (l p) (base p pr h)
  have t := harmonic_translate_equation F per hol zero p pr.pos _ _ law i hi
  dsimp only
  rw [eq_sub_of_add_eq t]
  split_ifs <;> ring
include hN hD in
theorem harmonic_actual_central
    (j : InfinitePlace ℚ)
    (exh : ∀ w, harmonicExhaustiveTemperedDual w (M w))
    (fell : ∀ w, harmonicFell (M w).D (σ₀ w))
    (ir : ∀ w i, harmonicHilbertIrred (M w).D i)
    (cond : ∀ v, ((J v).label (σ₀ v)).1 = Nlev.factorization (harmonicRatNorm v))
    (n : ℕ)
    (B : MultilinearMap ℂ (fun i : E => (M i).D.X (σ₀ i)) H)
    (norm : ∀ x, ‖B x‖ = ∏ i, ‖x i‖)
    (smu : B u₁ ∈ harmonicFiniteSmooth ν (fun _ => 2*n+1))
    (tail : ∀ y ∈ omittedUnits E, ∀ x, R (y,1) (B x) = B x)
    (act : ∀ (w : E) (m : InvertibleAt w.val) x, R (harmonicInsert w.val m) (B x) =
      B (Function.update x w ((M w).D.ρ (σ₀ w) ((M w).H.e (projAt w.val m)) (x w))))
    (l : ℕ → ℂ)
    (base : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev →
      harmonicDegreeOne (W p) ν (B u₁) = ((Real.sqrt p:ℂ)*l p) • B u₁)
    : ∃ (Ξ : G →* ℂ) (U : H ≃ₗᵢ[ℂ] H) (σ : ∀ w, (M w).D.Ω)
      (V : ∀ w, (M w).D.X (σ₀ w) ≃ₗᵢ[ℂ] (M w).D.X (σ w))
      (x y : harmonicFiniteSmooth ν (fun _ => 2*n+1)),
      (∀ w (m : InvertibleAt w) v, (M w).D.ρ (σ w) ((M w).H.e (projAt w m)) (V w v) =
        Ξ (harmonicInsert w m) • V w ((M w).D.ρ (σ₀ w) ((M w).H.e (projAt w m)) v)) ∧
      (∀ g v, R g (U v) = Ξ g • U (R g v)) ∧
      (∀ b : (AdeleRing (𝓞 ℚ) ℚ)ˣ, Ξ (mellinRepresentative b) =
        (harmonicIdeleClass hD j (b : mellinClass ℚ)).val) ∧
      x.val = B u₁ ∧ y.val = U (B (fun i => (V i).symm (harmonicAxisNew M J σ i))) ∧
      let a := harmonicAxisPositive (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) x))
      let b := harmonicAxisPositive (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) y))
      let e := harmonicPrimeClassical Nlev n l signs
      let d := harmonicSecondClassical Nlev n
      let et := fun p => (rationalKronecker D p:ℂ) * e p
      let dt := fun p => (rationalKronecker D p:ℂ)^2 * d p
      let δ := (n:ℂ)+1/2
      harmonicEulerFactors (fun i => a i / a 1) e d ∧
      harmonicEulerFactors (fun i => b i / b 1) et dt ∧
      (∀ p : ℕ, p.Prime → p ∣ D.natAbs → ∀ i : ℕ, 0 < i → b (p*i) / b 1 = 0) ∧
      ∀ (w : ℕ → ℂ), harmonicEulerFactors w
        (fun p => et p / (p:ℂ)^δ) (fun p => dt p / ((p:ℂ)^δ)^2) →
      ∀ (F L : ℂ → ℂ), Differentiable ℂ F → Differentiable ℂ L →
      ∀ C : ℝ, (∀ s : ℂ, C < s.re → HasSum
        (fun i : ℕ => (b (i+1) / b 1) / (↑((i:ℝ)+1):ℂ)^s) (F s)) →
      (∀ s : ℂ, C < s.re → HasSum (fun i : ℕ => w (i+1) / (↑((i:ℝ)+1):ℂ)^s) (L s)) →
      (∀ s : ℂ, F (s+δ) = L s) ∧ F ((n:ℂ)+1) = L (1/2) := by
  obtain ⟨Ξ,U,σ,V,x,y,hv,hu,tor,hx,hy,ha,_,ht,_⟩ :=
    harmonic_actual_expansion ν Nlev D hN hD M J σ₀ j exh fell ir cond n B norm smu tail act l base
  have row := harmonic_actual_row ν Nlev D hN hD M J σ₀ cond n B smu tail act l base x hx ha
  let b := harmonicAxisPositive (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) y))
  obtain ⟨tw,van⟩ := harmonic_row_twist row hD (fun i => b i / b 1) ht
  refine ⟨Ξ,U,σ,V,x,y,hv,hu,tor,hx,hy,harmonic_row_factors row,harmonic_row_factors tw,van,?_⟩
  exact harmonic_factors_central (harmonic_row_factors tw) n

end QuadraticTwists.Hilbert.Hecke
