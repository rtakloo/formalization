import HilbertHarmonicOriginalFourier

/-! §22, line 5097. Normalized coefficients are intrinsic to the index.
The finite packet, its cutoff and the scale can vary independently. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Finset ContinuousLinearMap
open scoped Classical InnerProductSpace ComplexConjugate
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 250000

theorem harmonic_euler_row_unique {a b e d : ℕ → ℂ}
    (ha : harmonicEulerRow a e d) (hb : harmonicEulerRow b e d) :
    ∀ m : ℕ, 0 < m → a m = b m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases h : m = 1
    · rw [h,ha.1,hb.1]
    obtain ⟨p,hp,r,rfl⟩ := Nat.exists_prime_and_dvd h
    have hr := Nat.pos_of_mul_pos_left hm
    have lt : r < p*r := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hr
    rw [ha.2 p hp r hr,hb.2 p hp r hr,ih r lt hr]
    by_cases hd : p ∣ r
    · rw [if_pos hd,if_pos hd,ih _ ((Nat.div_le_self r p).trans_lt lt)
        (Nat.div_pos (Nat.le_of_dvd hr hd) hp.pos)]
    rw [if_neg hd,if_neg hd]

theorem harmonic_normalize_row {a b e d : ℕ → ℂ} (hn : a 1 ≠ 0)
    (law : ∀ q : ℕ, q.Prime → ∀ m : ℕ, 0 < m →
      a (q*m) = e q * a m - d q * (if q ∣ m then a (m/q) else 0))
    (rescale : ∀ m : ℕ, 0 < m → b m / b 1 = a m / a 1) :
    b 1 ≠ 0 ∧ harmonicEulerRow (fun m => b m / b 1) e d := by
  have h1 : b 1 ≠ 0 := by
    intro h
    have eq := rescale 1 one_pos
    rw [h,div_zero,div_self hn] at eq
    exact zero_ne_one eq
  refine ⟨h1,div_self h1,?_⟩
  intro q hq m hm
  dsimp only
  rw [rescale _ (Nat.mul_pos hq.pos hm),rescale m hm,law q hq m hm]
  by_cases hd : q ∣ m
  · rw [if_pos hd,if_pos hd,rescale _ (Nat.div_pos (Nat.le_of_dvd hm hd) hq.pos)]
    ring
  rw [if_neg hd,if_neg hd]
  ring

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



local notation "E" => harmonicRatSupport Nlev D
variable (M : ∀ v : P, TracePlace v (mixedTraceChar v)
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (J : ∀ v, MixedFamily v (M v))
variable {ι : Type} (component : ∀ w, ι → (M w).D.Ω) 
    (i : ι) (n : ℕ)
local notation "κ" => (fun _ : InfinitePlace ℚ => 2*n+1)
local notation "V" => harmonicFiniteSmooth ν κ
local notation "σ₀" => (fun w => component w i)
local notation "u₁" => (fun v : E => harmonicAxisNew M J σ₀ v)
local notation "u₂" => (fun v : E => (‖u₁ v‖ : ℂ)⁻¹ • u₁ v)
set_option quotPrecheck false
local notation "signs" => (fun p => (labelSign ((J (W p)).label (σ₀ (W p))).2 : ℂ))
local notation "eig" => (fun p => (harmonicEigen (W p) (M (W p)) (J (W p)) (σ₀ (W p)):ℂ))
local notation "coeff" => (fun u : V => harmonicAxisPositive
  (harmonicUpperAxis n (harmonicRealization ν κ u)))

/-- The normalized coefficient law shared by every finite realization. -/
def harmonicLineLaw (z : V) : Prop :=
    coeff z 1 ≠ 0 ∧ harmonicEulerRow (fun m => coeff z m / coeff z 1)
      (harmonicPrimeClassical Nlev n eig signs) (harmonicSecondClassical Nlev n)

include hN hD in
theorem harmonic_line_row {L₀ : Finset ι} (hi : i ∈ L₀)
    {B : Set (Ideal (𝓞 ℚ))} {K : ℝ} {r : Places B K → ℕ} {x : ι → Places B K → ℝ}
    (z : V) (c : ℂ) (hc : c ≠ 0)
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
    (T : Submodule ℂ H) (red : harmonicReducing ν T)
    (irr : ∀ Y, Y ≤ T → Y ≠ ⊥ → harmonicReducing ν Y → Y = T)
    (eq : z.val = c • Q.vector ⟨i,hi⟩ u₂) (mem : z.val ∈ T)
    (adm : ∀ i : E, harmonicAdmissible (M i).D (σ₀ i))
    (model : ∀ j, harmonicDiskModel (ν j) (2*n+1))
    (slice : ∀ w, ((J w).label (σ₀ w)).1 = 0 →
      harmonicHasSlice w (M w) (finitePGLHaar ℚ) ν T (σ₀ w))
    (ε : ℤˣ) (he : (ε:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p)) :
    harmonicLineLaw ν Nlev M J component i n z := by
  let a : L₀ := ⟨i,hi⟩
  let v := Q.vector a u₂
  have image : v ∈ T := by
    have h := T.smul_mem c⁻¹ mem
    rw [eq,inv_smul_smul₀ hc] at h
    exact h
  obtain ⟨u,hu,_,hn,law⟩ := harmonic_original_fourier ν Nlev D hN hD M J component
    a n Q hr bad j exh fell ir ind principal cond T red irr image adm model slice ε he
  have sm := harmonic_packet_arch ν _ Q hr model a u₂
  let d := fun w : E => ((J w).label (σ₀ w)).1
  let N := wwLevelIdeal E d
  have fixed : v ∈ KLFixed ν (harmonicArchSpace ν κ) N := by
    refine ⟨sm,?_⟩
    intro y hy
    have cyl : y ∈ finiteCylinder E := fun w _ => harmonic_level_unit_mem w N hy
    unfold v
    rw [harmonic_packet_cylinder ν κ Q hr bad a u₂ y cyl]
    apply congrArg (Q.vector a)
    funext vv
    have h := hy vv.val
    rw [show N = wwLevelIdeal E d from rfl,wwLevelIdeal_exponent,dif_pos vv.property,kOneImage_eq] at h
    obtain ⟨m,hm,e⟩ := h
    rw [← e,map_smul]
    have eq : originalEquiv vv.val (M vv) (pglAtHomeo vv.val (projAt vv.val m)) =
        (M vv).H.e (projAt vv.val m) := by
      change (M vv).H.e ((pglAtHomeo vv.val).symm (pglAtHomeo vv.val _)) = _
      rw [Homeomorph.symm_apply_apply]
    rw [Function.comp_apply,eq]
    exact congrArg (fun z => (‖u₁ vv‖ : ℂ)⁻¹ • z) (((J vv).family.table (σ₀ vv)).fixed m hm)
  have rescale (m : ℕ) (hm : 0 < m) :
      coeff z m / coeff z 1 = coeff u m / coeff u 1 := by
    have ze : z = c • u := Subtype.ext (eq.trans (congrArg (c • ·) hu.symm))
    rw [ze]
    exact harmonic_packet_rescale ν n u N (by rw [hu]; exact fixed) c hc m hm
  exact harmonic_normalize_row (a:=coeff u) hn law rescale

theorem harmonic_line_coefficients (u v : V)
    (hu : harmonicLineLaw ν Nlev M J component i n u)
    (hv : harmonicLineLaw ν Nlev M J component i n v) :
    coeff u 1 ≠ 0 ∧ coeff v 1 ≠ 0 ∧
    ∀ m : ℕ, 0 < m → coeff u m / coeff u 1 = coeff v m / coeff v 1 := by
  obtain ⟨au,ru⟩ := hu
  obtain ⟨av,rv⟩ := hv
  exact ⟨au,av,harmonic_euler_row_unique ru rv⟩

/-- The right real ray can start at a different point for each realization. -/
def harmonicLineContinuation (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∃ u : V, harmonicLineLaw ν Nlev M J component i n u ∧
    ∃ C : ℝ, ∀ x : ℝ, C < x → HasSum (harmonicClassTerm D (coeff u) x) (F x)

theorem harmonic_line_unique {F G : ℂ → ℂ}
    (hF : harmonicLineContinuation ν Nlev D M J component i n F)
    (hG : harmonicLineContinuation ν Nlev D M J component i n G) :
    F = G := by
  obtain ⟨df,u,hu,A,fa⟩ := hF
  obtain ⟨dg,v,hv,B,gb⟩ := hG
  have same := (harmonic_line_coefficients ν Nlev M J component i n u v hu hv).2.2
  funext z
  refine (df.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq
    (dg.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ _)
    (mixed_real_ray_freq (max A B) ?_) (Set.mem_univ z)
  intro x hx
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hx
  apply (fa x ha).unique
  convert gb x hb using 1
  funext m
  unfold harmonicClassTerm
  rw [same _ (Nat.succ_pos _)]

theorem harmonic_line_event (s : ℕ → Finset ι) (F G : ℕ → ι → ℂ → ℂ)
    (hF : ∀ k, ∀ a ∈ s k, harmonicLineContinuation ν Nlev D M J component a (k+1) (F k a))
    (hG : ∀ k, ∀ a ∈ s k, harmonicLineContinuation ν Nlev D M J component a (k+1) (G k a)) :
    (∀ k, ∀ a ∈ s k, F k a = G k a) ∧
    ∀ (K h : ℕ → ℝ) (r : ℕ → Finset ι), (∀ k, r k ⊆ s k) →
      harmonicFullEvent K h r (fun k a => F k a ((k:ℂ)+2)) =
      harmonicFullEvent K h r (fun k a => G k a ((k:ℂ)+2)) := by
  have eq (k) (a) (ha : a ∈ s k) := harmonic_line_unique ν Nlev D M J component
    a (k+1) (hF k a ha) (hG k a ha)
  refine ⟨eq,?_⟩
  intro K h r sub
  funext k
  apply filter_congr
  intro a ha
  dsimp only
  rw [eq k a (sub k ha)]

end QuadraticTwists.Hilbert.Hecke
