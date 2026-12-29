import HilbertHarmonicCanonicalLine

/-! §22, lines 5090–5097. Construct the functions on the upper half-plane
directly from normalized newvectors in the finite packets. -/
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



local notation "E" => harmonicRatSupport Nlev D
variable (A : ∀ w : P, HarmonicKirillovData w)
local notation "M" => (fun w => harmonicKirillovPlace w (A w))
variable (J : ∀ w, MixedFamily w (harmonicKirillovPlace w (A w)))
variable {ι : Type} (component : ∀ w, ι → (harmonicKirillovPlace w (A w)).D.Ω)
local notation "k" => (fun n : ℕ => fun _ : InfinitePlace ℚ => 2*(n+1)+1)
local notation "u₀" => (fun (i : ι) (v : E) => harmonicAxisNew M J (fun w => component w i) v)
local notation "u₂" => (fun (i : ι) (v : E) => (‖u₀ i v‖ : ℂ)⁻¹ • u₀ i v)

variable (H₀ : ℕ → InfinitePlace ℚ → ℕ)
local notation "K" => (fun n => ∏ j, 2 * (H₀ n j : ℝ))
set_option quotPrecheck false
local notation "sat" => (fun n i (q : Places (mixedPrimeSet E) (K n)) =>
    2 * (harmonicClassAlpha (goodPlace q) (M (goodPlace q)) (J (goodPlace q))
      (component (goodPlace q) i) : ℂ).re)
local notation "B" => (fun (w : P) (_ : w ∈ E) => (M w).B)

set_option autoImplicit false
set_option maxRecDepth 4000
open Function.Periodic
local notation "U₀" => {z : ℂ // 0 < z.im}
local notation "axis" => (fun n (v : harmonicFiniteSmooth ν (k n)) =>
  harmonicUpperAxis (n+1) (harmonicRealization ν (k n) v))
local notation "cf" => (fun n (v : harmonicFiniteSmooth ν (k n)) => harmonicAxisPositive (axis n v))
local notation "eig" => (fun i p => (harmonicEigen (W p) (M (W p)) (J (W p)) (component (W p) i):ℂ))
local notation "sgn" => (fun i p => squarefreeUnit ((J (W p)).label (component (W p) i)).2)

theorem harmonic_packet_expansion (n : ℕ) (v : harmonicFiniteSmooth ν (k n))
    (N : Ideal (𝓞 ℚ)) (fixed : v.val ∈ KLFixed ν (harmonicArchSpace ν (k n)) N)
    (z : U₀) :
    HasSum (fun m : ℕ => cf n v (m+1) / cf n v 1 *
      Complex.exp (2*Real.pi*Complex.I*((m:ℂ)+1)*z.val)) (axis n v z.val / cf n v 1) := by
  let f := axis n v
  have per := harmonic_axis_period (n+1) _ N ((harmonic_realization_level ν (k n) N v).mp fixed)
  have hol := harmonic_upper_hol (n+1) _ (harmonic_realization_point ν (k n) v)
  have hz := harmonic_strip_zero _ per (harmonic_upper_strip ν (n+1) v)
  have hs := harmonic_taylor_expansion f per hol hz z.val z.property
  have h0 : harmonicTaylor f 0 = 0 := by
    simp [harmonicTaylor,f,cuspFunction_zero_of_zero_at_inf one_pos hz]
  let b := fun m : ℕ => harmonicTaylor f m * qParam 1 z.val ^ m
  have tail : HasSum (fun m : ℕ => harmonicTaylor f (m+1) * qParam 1 z.val ^ (m+1)) (f z.val) := by
    change HasSum (fun m : ℕ => b (m+1)) (f z.val)
    rw [hasSum_nat_add_iff]
    simpa only [b,sum_range_one,h0,zero_mul,add_zero] using hs
  convert tail.div_const (cf n v 1) using 1
  funext m
  rw [harmonic_taylor_positive f (Nat.succ_pos m)]
  have pow : qParam 1 z.val ^ (m+1) = Complex.exp (2*Real.pi*Complex.I*((m:ℂ)+1)*z.val) := by
    unfold qParam
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [pow]
  dsimp only [f]
  ring

theorem harmonic_packet_unique (a b : ℕ → ℂ) (f : U₀ → ℂ)
    (ha : ∀ z : U₀, HasSum (fun m : ℕ => a (m+1) *
      Complex.exp (2*Real.pi*Complex.I*((m:ℂ)+1)*z.val)) (f z))
    (hb : ∀ z : U₀, HasSum (fun m : ℕ => b (m+1) *
      Complex.exp (2*Real.pi*Complex.I*((m:ℂ)+1)*z.val)) (f z)) :
    ∀ m, 0 < m → a m = b m := by
  let d := fun m => if m = 0 then (0:ℂ) else a m - b m
  have h0 : d 0 = 0 := if_pos rfl
  have eq : d = 0 := by
    apply harmonic_translate_unique d h0
    intro z hz
    have tail : HasSum (fun m : ℕ => d (m+1) * qParam 1 z ^ (m+1)) 0 := by
      have diff := (ha ⟨z,hz⟩).sub (hb ⟨z,hz⟩)
      rw [sub_self] at diff
      convert diff using 1
      funext m
      have pow : qParam 1 z ^ (m+1) = Complex.exp (2*Real.pi*Complex.I*((m:ℂ)+1)*z) := by
        unfold qParam
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      simp only [d,Nat.succ_ne_zero,if_false,pow,sub_mul]
    let g := fun m : ℕ => d m * qParam 1 z ^ m
    change HasSum (fun m : ℕ => g (m+1)) 0 at tail
    rw [hasSum_nat_add_iff] at tail
    simpa only [g,sum_range_one,h0,zero_mul,add_zero] using tail
  intro m hm
  exact sub_eq_zero.mp (by simpa only [d,if_neg hm.ne',Pi.zero_apply] using congrFun eq m)

include hN hD in
theorem harmonic_packet_forms [DecidableEq ι]
    (wt : ∀ n j, H₀ n j = n+2)
    (T : ι → Submodule ℂ H) {C : Submodule ℂ H}
    (spec : HarmonicSpectrum R C T)
    (s : ℕ → Finset ι)
    (original : ∀ n i, i ∈ s n ↔ harmonicArchAdmission ν (T i) (H₀ n) ∧
      ∀ w, ((J w).label (component w i)).1 = Nlev.factorization (harmonicRatNorm w))
    (realize : ∀ n, harmonicFiniteRealization E ν A component H₀ J T B n)
    (j : InfinitePlace ℚ)
    (exh : ∀ w, harmonicExhaustiveTemperedDual w (M w))
    (fell : ∀ w i, harmonicFell (M w).D i)
    (ir : ∀ w i, harmonicHilbertIrred (M w).D i)
    (ind : ∀ w, harmonicUnitaryInductionCriterion w (M w))
    (principal : ∀ (w : P) (β : ℂˣ),
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) →
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)⁻¹ →
      ∀ Y : Submodule ℂ (LocalPGL (fieldAt w) → ℂ), Y ≠ ⊥ →
      (∀ f ∈ Y, harmonicSmoothInduced w β f) →
      (∀ g : LocalPGL (fieldAt w), ∀ f ∈ Y, (fun x => f (x*g)) ∈ Y) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ Y)
    (admiss : ∀ w : E, ∀ i, harmonicAdmissible (M w).D i)
    (model : ∀ n j, harmonicDiskModel (ν j) (2*H₀ n j-1))
    (slice : ∀ n i, harmonicArchAdmission ν (T i) (H₀ n) → ∀ w,
      harmonicHasSlice w (M w) (finitePGLHaar ℚ) ν (T i) (component w i))
    (ε : ℤˣ) (he : (ε:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p))
    (tw : ι → ι) (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (classes : ∀ n i, harmonicArchAdmission ν (T i) (H₀ n) → ∀ w, component w (tw i) = t w (component w i))
    (V : ∀ v i, (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X (t v i))
    (un : ∀ v (hd : ¬ (harmonicRatNorm v:ℤ) ∣ D) i m z,
      (M v).D.ρ (t v i) ((M v).H.e (projAt v m)) (V v i z) =
      harmonicRatUnram v (harmonic_rat_unit D hD v hd).unit m.val.det •
        V v i ((M v).D.ρ i ((M v).H.e (projAt v m)) z))
    (ram : ∀ p (hp : p ∈ B₀),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      ∀ i m z, (M (W p)).D.ρ (t (W p) i) ((M (W p)).H.e (projAt (W p) m)) (V (W p) i z) =
      harmonicPadicChar hD hp ((harmonic_completion (p:=p)).choose m.val.det) •
        V (W p) i ((M (W p)).D.ρ i ((M (W p)).H.e (projAt (W p) m)) z))

    (transport : ∀ n i, harmonicArchAdmission ν (T i) (H₀ n) →
      harmonicArchAdmission ν (T (tw i)) (H₀ n))
    (L : ι → ℂ → ℂ)
    (full : ∀ n i, harmonicArchAdmission ν (T i) (H₀ n) → Differentiable ℂ (L i) ∧
      ∃ c d, harmonicFullRay c d (L i) ∧
        ∀ w, harmonicNewRoots w (M w) (J w) (component w i) (c w) (d w)) :
    ∀ n, ∃ (Q : PacketModel E mixedTraceChar (fun w _ => M w) (fun w _ => component w)
          (s n) (fun _ => 0) (sat n) ν (k n) H)
        (u : ↥(s n) → harmonicFiniteSmooth ν (k n)),
      Q.ρ = R ∧ Orthonormal ℂ (fun a => (u a).val) ∧
      let form := fun (a : s n) (z : U₀) => axis n (u a) z.val / cf n (u a) 1
      let c := fun (a : s n) m => cf n (u a) m / cf n (u a) 1
      ((∀ i j : s n, (∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → eig i.val p = eig j.val p) → i = j) →
        Function.Injective form) ∧
      ∀ a : s n, (u a).val = Q.vector a (u₂ a.val) ∧ (u a).val ∈ T a.val ∧
        cf n (u a) 1 ≠ 0 ∧
        (∀ z : U₀, HasSum (fun m : ℕ => c a (m+1) *
          Complex.exp (2*Real.pi*Complex.I*((m:ℂ)+1)*z.val)) (form a z)) ∧
        harmonicEulerRow (c a) (harmonicPrimeClassical Nlev (n+1) (eig a.val)
          (fun p => (sgn a.val p:ℂ))) (harmonicSecondClassical Nlev (n+1)) ∧
        (∀ p : ℕ, p.Prime → c a p = harmonicPrimeClassical Nlev (n+1) (eig a.val)
          (fun q => (sgn a.val q:ℂ)) p) ∧
        ∀ z : ℂ, ((n+1:ℕ):ℝ)+3 < z.re → HasSum
          (fun m : ℕ => (rationalKronecker D (m+1):ℂ) * c a (m+1) /
            (↑((m:ℝ)+1):ℂ)^z) (L (tw a.val) (z - (((n+1:ℕ):ℂ)+1/2))) := by
  obtain ⟨Y,central,comp,neg,packets⟩ :=
    harmonic_varying_compared ν Nlev D hN hD A J component H₀ wt T spec s original realize j
      exh fell ir ind principal admiss model slice ε he tw t classes V un ram transport L full
  have bad (w) (hw : w ∈ E) : w.maximalIdeal.asIdeal ∈ mixedPrimeSet E := ⟨w,hw,rfl⟩
  have red (i) : harmonicReducing ν (T i) := ⟨spec.closed i,spec.inv i⟩
  have irr (i) : ∀ X, X ≤ T i → X ≠ ⊥ → harmonicReducing ν X → X = T i :=
    fun X sub ne h => spec.irr i X sub ne h.1 h.2
  have weight (n) : (fun j => 2*H₀ n j-1) = k n := by
    funext j
    change 2*H₀ n j-1 = 2*(n+1)+1
    rw [wt]
    omega
  have disk (n j) : harmonicDiskModel (ν j) (k n j) := by
    rw [← weight]
    exact model n j
  intro n
  obtain ⟨Q,u,G,hr,orth,row⟩ := packets n
  refine ⟨Q,u,hr,orth,?_⟩
  intro form c
  have expand (a : s n) (z : U₀) : HasSum (fun m : ℕ => c a (m+1) *
      Complex.exp (2*Real.pi*Complex.I*((m:ℂ)+1)*z.val)) (form a z) := by
    let d := fun w : E => ((J w).label (component w a.val)).1
    let N := wwLevelIdeal E d
    apply harmonic_packet_expansion ν n (u a) N _ z
    rw [(row a).1]
    refine ⟨harmonic_packet_arch ν _ Q hr (disk n) a (u₂ a.val),?_⟩
    intro y hy
    have cyl : y ∈ finiteCylinder E := fun w _ => harmonic_level_unit_mem w N hy
    rw [harmonic_packet_cylinder ν (k n) Q hr bad a (u₂ a.val) y cyl]
    apply congrArg (Q.vector a)
    funext vv
    have h := hy vv.val
    rw [show N = wwLevelIdeal E d from rfl,wwLevelIdeal_exponent,dif_pos vv.property,kOneImage_eq] at h
    obtain ⟨m,hm,e⟩ := h
    rw [← e,map_smul]
    have eq : originalEquiv vv.val (M vv) (pglAtHomeo vv.val (projAt vv.val m)) =
        (M vv).H.e (projAt vv.val m) := by
      exact congrArg (M vv).H.e ((pglAtHomeo vv.val).symm_apply_apply (projAt vv.val m))
    rw [Function.comp_apply,eq]
    exact congrArg (fun z => (‖u₀ a.val vv‖ : ℂ)⁻¹ • z)
      (((J vv).family.table (component vv a.val)).fixed m hm)
  have recurrence (a : s n) : harmonicEulerRow (c a)
      (harmonicPrimeClassical Nlev (n+1) (eig a.val) (fun p => (sgn a.val p:ℂ)))
      (harmonicSecondClassical Nlev (n+1)) := by
    let i := a.val
    have hi := a.property
    obtain ⟨eq,mem,_⟩ := row a
    obtain ⟨ha,hc⟩ := (original n i).mp hi
    have law := harmonic_line_row ν Nlev D hN hD M J component i (n+1) hi (u a) 1 one_ne_zero
      Q hr bad j exh (fun w => fell w _) ir ind principal hc (T i) (red i) (irr i)
      (by rw [one_smul]; exact eq) mem (fun w => admiss w _) (disk n)
      (fun w _ => slice n i ha w) ε he
    have signs : (fun p => (sgn a.val p:ℂ)) = (fun p =>
        (labelSign ((J (W p)).label (component (W p) a.val)).2:ℂ)) := by
      funext p
      dsimp only
      cases ((J (W p)).label (component (W p) a.val)).2 <;> norm_num [labelSign,squarefreeUnit]
    rw [signs]
    exact law.2
  have prime (a : s n) (p : ℕ) (hp : p.Prime) :
      c a p = harmonicPrimeClassical Nlev (n+1) (eig a.val) (fun q => (sgn a.val q:ℂ)) p := by
    simpa only [mul_one,(recurrence a).1,if_neg hp.not_dvd_one,mul_zero,sub_zero]
      using (recurrence a).2 p hp 1 one_pos
  constructor
  · intro sep a b eq
    apply sep
    intro p hp hd
    have same := harmonic_packet_unique (c a) (c b) (form b) (eq ▸ expand a) (expand b) p hp.pos
    rw [prime a p hp,prime b p hp] at same
    simp only [harmonicPrimeClassical,if_neg hd] at same
    have hp₀ : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
    have hr₀ : (Real.sqrt p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast hp.pos)).ne'
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hp₀) hr₀) same
  intro a
  obtain ⟨eq,mem,first,_,series,shift,_⟩ := row a
  refine ⟨eq,mem,first,expand a,recurrence a,prime a,?_⟩
  intro z hz
  rw [← shift,sub_add_cancel]
  exact series z hz

end QuadraticTwists.Hilbert.Hecke
