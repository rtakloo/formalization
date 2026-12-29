import HilbertTTThreeRows
import HilbertAdjointPacketSieve
import HilbertHarmonicPacketTests

/-! §29, v1 lines 6810–6834. Sieve on the common packet with a
single base conductor test. The prime supply comes from the proved
ideal count. Absorb the bounded initial range using the total mass,
so the bounds hold for every admissible weight. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real Filter Topology MeasureTheory
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "I" => Ideal (𝓞 F)
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

theorem adjoint_common_count [IsTotallyReal F] (E : Finset P) :
    ∃ J q T : ℝ, 0 < J ∧ 0 < q ∧ 2 ≤ T ∧
    (∀ Y : ℝ, 1 ≤ Y → ((awayIdeals (F:=F) ∅ Y).card:ℝ) ≤ J * Y) ∧
    ∀ K : ℝ, T ≤ K → q*K^(1/8:ℝ) ≤ (adjointSievePrimes E K).card * log K := by
  obtain ⟨hd,hu,hk,_,A,hA,count,_⟩ := ideal_class_count_normalized F
  obtain ⟨N,hp⟩ := ideal_mertens_of_count (F:=F) hk hd hu hA count
  obtain ⟨q,hq,h⟩ := adjoint_sieve_primes_of_prefix E hp
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  refine ⟨idealClassResidue F + A,q,max 2 T,by positivity,hq,le_max_left _ _,?_,
    fun K hK => hT K ((le_max_right _ _).trans hK)⟩
  intro Y hY
  have hh := (abs_le.mp (count Y hY)).2
  rw [add_mul,add_comm]
  exact sub_le_iff_le_add.mp (hh.trans (mul_le_mul_of_nonneg_left
    (rpow_le_self_of_one_le hY (sub_le_self _ hd.le)) hA))

/-- Same coefficients and same short range as the incomplete
adjoint polynomial, allowing all values of the excluded parameters. -/
theorem adjoint_common_operator (E : Finset P) (K B D J : ℝ) (hk : 1 ≤ K)
    (count : ∀ Y : ℝ, 1 ≤ Y → ((awayIdeals (F:=F) ∅ Y).card:ℝ) ≤ J * Y)
    (p Ω : Finset ι) (sub : Ω ⊆ p) (v d : ι → ℝ)
    (major : ∀ i ∈ p, (if i ∈ Ω then d i else 0) ≤ v i)
    (a : ι → P → ℂˣ) (ha : ∀ i ∈ p, ∀ w ∉ E, ‖(a i w:ℂ)‖ = 1)
    (ww : WW (mixedPrimeSet E) K B D p v (fun i => harmonicTraceCoeff E (a i))) :
    ∀ U : Finset I, U ⊆ awayIdeals (mixedPrimeSet E) (K^(1/4:ℝ)) →
    ∀ y : I → ℂ,
      ∑ i ∈ Ω, d i * ‖∑ m ∈ U, y m * wwEulerCoeff E (fun w => (a i w:ℂ)) m‖^2 ≤
      (B+D*J^2) * ∑ m ∈ U, ‖y m‖^2 := by
  intro U hU y
  have hd := ww_cost_nonnegative (adjoint_base_primes E) hk ww
  let l := fun i => harmonicTraceCoeff E (a i)
  have h := adjoint_sieve_range (adjoint_base_primes E) K B D J hk hd count p Ω sub
    v d major l ww U hU (fun i hi _ hu _ ht =>
      ww_ideal_product (l i) (harmonic_trace_index E _ (ha i hi)) (hU hu) (hU ht)) y
  refine le_trans (le_of_eq ?_) (h.trans (adjoint_sieve_uniform K B D J hk hd U y))
  refine sum_congr rfl fun i hi => ?_
  have he (m) (hm : m ∈ U) : wwEulerCoeff E (fun w => (a i w:ℂ)) m = (l i m:ℂ) := by
    unfold l harmonicTraceCoeff
    rw [adjoint_packet_coeff E (fun q => 2*(a i (goodPlace q):ℂ).re)
      (a i) (ha i (sub hi)) (fun _ => rfl) (hU hm),Complex.ofReal_re]
  rw [sum_congr rfl (fun m hm => congrArg (y m * ·) (he m hm))]

/-- Extend prime amplification below the threshold for the Mertens
interval using the sieve at the unit ideal. -/
theorem adjoint_common_individual (E : Finset P) (K C q T : ℝ)
    (hk : 2 ≤ K) (hc : 0 ≤ C) (hq : 0 < q)
    (primes : ∀ X : ℝ, T ≤ X → q*X^(1/8:ℝ) ≤ (adjointSievePrimes E X).card * log X)
    (Ω : Finset ι) (d : ι → ℝ) (hd : ∀ i ∈ Ω, 0 ≤ d i)
    (a : ι → P → ℂˣ) (ha : ∀ i ∈ Ω, ∀ w ∉ E, ‖(a i w:ℂ)‖ = 1)
    (sieve : ∀ U : Finset I, U ⊆ awayIdeals (mixedPrimeSet E) (K^(1/4:ℝ)) →
      ∀ y : I → ℂ, ∑ i ∈ Ω, d i * ‖∑ m ∈ U, y m * wwEulerCoeff E (fun w => (a i w:ℂ)) m‖^2 ≤
        C * ∑ m ∈ U, ‖y m‖^2) :
    let D := max (4*C/(3*q)) (C*T^(1/8:ℝ)/log 2)
    (∑ i ∈ Ω, d i ≤ C) ∧ ∀ i ∈ Ω, d i ≤ D*log K / K^(1/8:ℝ) := by
  intro D
  have hK := one_lt_two.trans_le hk
  have h0 := zero_lt_one.trans hK
  have h1 := log_pos hK
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have mass := adjoint_sieve_mass E K C hK.le Ω d a sieve
  refine ⟨mass,?_⟩
  intro i hi
  by_cases h : T ≤ K
  · refine (adjoint_sieve_amplify E K C q hK hq Ω d hd a ha (adjointSievePrimes E K)
      (fun p u => ⟨(mem_filter.mp u).2,(mem_filter.mp u).1⟩) (primes K h) sieve i hi).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h1.le)
      (by positivity)
  refine ((single_le_sum hd hi).trans mass).trans ?_
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ C*T^(1/8:ℝ) := mul_le_mul_of_nonneg_left
      (rpow_le_rpow h0.le (le_of_not_ge h) (by norm_num)) hc
    _ = C*T^(1/8:ℝ)/log 2 * log 2 := (div_mul_cancel₀ _ hl.ne').symm
    _ ≤ D * log K := mul_le_mul (le_max_right _ _) (log_le_log (by norm_num) hk) hl.le
      (by unfold D; positivity)

/-- Uniformly over all small subsets, including one selected from the
values of the short polynomial itself. -/
theorem adjoint_common_small {Ω : Finset ι} {d : ι → ℝ} {K C D : ℝ}
    (hk : 2 ≤ K) (hc : 0 ≤ C) (hD : 0 ≤ D) (hd : ∀ i ∈ Ω, 0 ≤ d i)
    (hi : ∀ i ∈ Ω, d i ≤ D*log K / K^(1/8:ℝ)) (X : Finset ι)
    (sub : X ⊆ Ω) (H : ℝ) (hx : (X.card:ℝ) ≤ H * K^(1/16:ℝ)) :
    let M := H*D*log K / K^(1/16:ℝ)
    (∑ i ∈ X, d i ≤ M) ∧
    ∀ f : ι → ℂ, ∀ A : ℝ, 0 ≤ A → (∑ i ∈ Ω, d i * ‖f i‖^2 ≤ C*A) →
      (∑ i ∈ X, d i * ‖f i‖)^2 ≤ M * (C*A) := by
  intro M
  have h0 : 0 < K := zero_lt_two.trans_le hk
  have hl := log_nonneg (one_le_two.trans hk)
  have hm : ∑ i ∈ X, d i ≤ M := by
    refine (sum_le_sum fun i h => hi i (sub h)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ D*log K / K^(1/8:ℝ))).trans_eq ?_
    unfold M
    rw [show K^(1/8:ℝ) = K^(1/16:ℝ)*K^(1/16:ℝ) by rw [← rpow_add h0]; norm_num]
    field_simp
    ring
  refine ⟨hm,?_⟩
  intro f A hA h
  have hd' : ∀ i ∈ X, 0 ≤ d i := fun i u => hd i (sub u)
  have hh : ∑ i ∈ X, d i * ‖f i‖^2 ≤ C*A :=
    (sum_le_sum_of_subset_of_nonneg sub fun i u _ => mul_nonneg (hd i u) (sq_nonneg _)).trans h
  exact (adjoint_good_cauchy (Subset.refl X) hd' f).trans
    ((mul_le_mul_of_nonneg_left hh (sum_nonneg hd')).trans
      (mul_le_mul_of_nonneg_right hm (mul_nonneg hc hA)))

theorem adjoint_common_weight (v : V) (h : V → ℕ) (hh : ∀ j, 2 ≤ h j) :
    2 ≤ ∏ j, 2 * (h j:ℝ) := by
  have hp (j) : (2:ℝ) ≤ 2 * (h j:ℝ) := by
    have hx : (2:ℝ) ≤ h j := by exact_mod_cast hh j
    linarith
  rw [← mul_prod_erase _ _ (mem_univ v)]
  apply (hp v).trans
  apply le_mul_of_one_le_right (by positivity)
  simpa only [prod_const_one] using prod_le_prod (s:=univ.erase v)
    (f:=fun _ : V => (1:ℝ)) (g:=fun j => 2*(h j:ℝ))
    (fun _ _ => zero_le_one) (fun j _ => one_le_two.trans (hp j))

def adjointCommonBounds (E : Finset P) (K C D : ℝ) (Ω : Finset ι)
    (d : ι → ℝ) (a : ι → P → ℂˣ) : Prop :=
  let l := fun i => wwEulerCoeff E (fun w => (a i w:ℂ))
  (∀ i ∈ Ω, 0 ≤ d i) ∧ (∑ i ∈ Ω, d i ≤ C) ∧
  (∀ i ∈ Ω, d i ≤ D*log K / K^(1/8:ℝ)) ∧
  (∀ U : Finset I, U ⊆ awayIdeals (mixedPrimeSet E) (K^(1/4:ℝ)) →
    ∀ y : I → ℂ, ∑ i ∈ Ω, d i * ‖∑ m ∈ U, y m * l i m‖^2 ≤ C * ∑ m ∈ U, ‖y m‖^2) ∧
  ∀ X : Finset ι, X ⊆ Ω → ∀ H : ℝ, (X.card:ℝ) ≤ H*K^(1/16:ℝ) →
    let M := H*D*log K / K^(1/16:ℝ)
    (∑ i ∈ X, d i ≤ M) ∧
    ∀ U : Finset I, U ⊆ awayIdeals (mixedPrimeSet E) (K^(1/4:ℝ)) →
      ∀ y : I → ℂ, (∑ i ∈ X, d i * ‖∑ m ∈ U, y m * l i m‖)^2 ≤
        M * (C * ∑ m ∈ U, ‖y m‖^2)

/-- Constants precede K, the packet, the event and the short polynomial. -/
theorem adjoint_common_ww [IsTotallyReal F] (E : Finset P) (B W : ℝ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ {ι : Type} (K : ℝ), 2 ≤ K →
    ∀ (p Ω : Finset ι), Ω ⊆ p → ∀ (v d : ι → ℝ),
      (∀ i ∈ Ω, 0 ≤ d i) → (∀ i ∈ p, (if i ∈ Ω then d i else 0) ≤ v i) →
      ∀ a : ι → P → ℂˣ, (∀ i ∈ p, ∀ w ∉ E, ‖(a i w:ℂ)‖ = 1) →
      WW (mixedPrimeSet E) K B W p v (fun i => harmonicTraceCoeff E (a i)) →
      adjointCommonBounds E K C D Ω d a := by
  obtain ⟨J,q,T,_,hq,_,count,primes⟩ := adjoint_common_count E
  let C := max 1 (B+W*J^2)
  let D := max (4*C/(3*q)) (C*T^(1/8:ℝ)/log 2)
  have hc : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hD : 0 < D := lt_max_of_lt_left (by positivity)
  refine ⟨C,D,hc,hD,?_⟩
  intro ι K hK p Ω sub v d hd major a ha ww
  let l := fun i => wwEulerCoeff E (fun w => (a i w:ℂ))
  have op (U : Finset I) (hu : U ⊆ awayIdeals (mixedPrimeSet E) (K^(1/4:ℝ))) (y : I → ℂ) :
      ∑ i ∈ Ω, d i * ‖∑ m ∈ U, y m * l i m‖^2 ≤ C * ∑ m ∈ U, ‖y m‖^2 :=
    (adjoint_common_operator E K B W J (one_le_two.trans hK) count p Ω sub v d major a ha
      ww U hu y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨mass,ind⟩ := adjoint_common_individual E K C q T hK hc.le hq primes Ω d hd a
    (fun i hi => ha i (sub hi)) op
  refine ⟨hd,mass,ind,op,?_⟩
  intro X hs H hx M
  obtain ⟨m,h⟩ := adjoint_common_small hK hc.le hD.le hd ind X hs H hx
  exact ⟨m,fun U hu y => h _ _ (by positivity) (op U hu y)⟩


attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper hHaar adelicMeas adelicBorel ttAfMeas ttAfBorel
  trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst axisMeas axisInv
variable [IsTotallyReal F] [Countable F] (E : Finset (FinitePlace F))
    (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (D₀ : ∀ w hw, MixedFamily w (L w hw))
local notation "S₀" => mixedPrimeSet E
open Oscillation

set_option maxHeartbeats 9500000 in
/-- Choose the base cutoff on the original local models and use the
calibrated shell line of the common packet, without choosing fresh
Fourier coefficients or Satake parameters. The same constants work
for any subset of the joint conductor event. -/
theorem adjoint_common_sieve (r c : P → ℕ) :
    ∃ (U : ∀ w hw, SpectralTest (L w hw).D (L w hw).h) (C D : ℝ),
    0 < C ∧ 0 < D ∧
    (∀ w hw σ, (U w hw).A σ = if ((D₀ w hw).label σ).1 ≤ max 2 (c w+2*r w) then 1 else 0) ∧
    let R := fun w hw => { L w hw with B := U w hw }
    ∀ {ι : Type} (η : V → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
      (_v : V) (_cover : ∀ w : P, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
      (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
      (s : Set (AdeleRing (𝓞 F) F)) (_axis : IsAddFundamentalDomain F s ξ)
      (_ha : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹),
    ∀ h : V → ℕ, ∀ hh : ∀ j, 2 ≤ h j,
    let K := ∏ j, 2 * (h j:ℝ)
    let n := fun j => 2*h j-1
    let even : ∀ j, Even (n j+1) := fun j => (tt_row_weight (hh j)).2
    ∀ {component : ∀ w (hw : w ∈ E), ι → (R w hw).D.Ω} {p : Finset ι}
      (α : ι → P → ℂˣ),
    let sat := fun i (q : Places S₀ K) => 2 * (α i (goodPlace q) : ℂ).re
    ∀ {A : TraceLevels E mixedTraceChar R component p}
      (_vol : ∀ w : E, (R w.val w.property).D.μ ((A.family w).levels 0) = 1)
      {M : PacketModel E mixedTraceChar R component p (fun _ => 0) sat η n
        (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
      (_powers : M.AllPowers)
      (regular : M.ρ = traceRight (finitePGLHaar F) η)
      (_support : A.wwLevel.FullSupport)
      {cusp : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
      (_law : KLOperatorLaw η cusp n even)
      (low : ∀ i u, M.fixedVector A i u ∈ cusp)
      (_exhaust : KLFixed η cusp (wwLevelIdeal E A.R) ≤ M.fixedSpan A)
      (_dim : FiniteDimensional ℂ ↥(KLFixed η cusp (wwLevelIdeal E A.R)))
      (reps : ContinuousReps (KLFixed η cusp (wwLevelIdeal E A.R))),
    let bad := fun w => (mixed_prime_mem E w).symm
    let vec := M.shellIn A regular (fun w => (bad w).mp) low
    let ev := evaluation (KLFixed η cusp (wwLevelIdeal E A.R)) reps
    let φ := fun i z => ev z (vec i)
    let a := fun i => ttLineCoefficient E R ξ s (φ i)
    let m := fun i => ∏ w ∈ E, if hw : w ∈ E then (R w hw).B.A (component w hw i) else 1
    (∀ i ∈ p, ∀ w ∉ E, ‖(α i w : ℂ)‖ = 1) →
    ∀ (twist : ∀ w hw, (L w hw).D.Ω → (L w hw).D.Ω),
    (∀ w hw, Function.Involutive (twist w hw)) →
    (∀ w hw σ, ∃ z : ℕ, ((D₀ w hw).label (twist w hw σ)).1 ≤
      ((D₀ w hw).label σ).1 + r w*(2-z)) →
    ∀ Ω : Finset ι, Ω ⊆ p →
    (∀ i ∈ Ω, ∀ w hw,
      ((D₀ w hw).label (component w hw i)).1 ≤ c w ∨
      ((D₀ w hw).label (twist w hw (component w hw i))).1 ≤ c w) →
    let d := fun i => spectralMass E n (a i)
    let Z := Real.sqrt (absDiscWW F) * ∏ j, projMass (n j)
    (∀ i ∈ p, (if i ∈ Ω then d i else 0) ≤ d i * m i) ∧
    adjointCommonBounds E K C D Ω d α ∧
    ∀ b : ι → Finset P → ℝ, (∀ i ∈ Ω, b i E = ‖a i‖^2) →
    (∀ i ∈ Ω, adjointMass (b i) Z E = d i) ∧
    adjointCommonBounds E K C D Ω (fun i => adjointMass (b i) Z E) α := by
  choose U hU using fun w hw => harmonic_packet_cutoff w (L w hw) (D₀ w hw)
    (mixed_trace_exact w) (r w) (c w)
  let R := fun w hw => { L w hw with B := U w hw }
  obtain ⟨C,D,hC,hD,bounds⟩ := adjoint_common_ww E (∏ w ∈ E, familyIntegral E mixedTraceChar R w)
    (ttWWCost E R (1/4))
  refine ⟨U,C,D,hC,hD,hU,?_⟩
  intro R' ι η _ v cover ξ _ _ s axis ha h hh K n even component p α sat A vol M powers
    regular support cusp law low exhaust dim reps bad vec ev φ a m unit twist inv corbett Ω sub
    cond d Z
  have ww := tt_ww_packet E R η v cover ξ s axis ha h hh (component:=component) (p:=p)
    α (A:=A) vol (M:=M) powers regular support law low exhaust dim reps unit
  have H := tt_ww_sieve E R ww
  have pos (i) : 0 ≤ d i :=
    div_nonneg (sq_nonneg _) (spectralDen_pos E n (fun j => (tt_row_weight (hh j)).1)).le
  have loc (w) (hw : w ∈ E) (i) :
      (R' w hw).B.A (component w hw i) =
      if ((D₀ w hw).label (component w hw i)).1 ≤ max 2 (c w+2*r w) then 1 else 0 :=
    hU w hw _
  have major (i) (_ : i ∈ p) : (if i ∈ Ω then d i else 0) ≤ d i * m i := by
    by_cases hi : i ∈ Ω
    · have hm : m i = 1 := by
        refine prod_eq_one fun w hw => ?_
        rw [dif_pos hw,loc w hw i,if_pos]
        apply le_trans _ (le_max_right _ _)
        have hc := (conductor_pair (D₀ w hw).label (twist w hw) (inv w hw) (corbett w hw)
          (component w hw i)).2
        rcases cond i hi w hw with h₁|h₂
        · exact h₁.trans (Nat.le_add_right _ _)
        · exact hc.trans (Nat.add_le_add_right h₂ _)
      rw [if_pos hi,hm,mul_one]
    rw [if_neg hi]
    refine mul_nonneg (pos i) (prod_nonneg fun w hw => ?_)
    rw [dif_pos hw,loc w hw i]
    split <;> norm_num
  have applyBounds := bounds K (adjoint_common_weight v h hh) p Ω sub (fun i => d i * m i)
  refine ⟨major,applyBounds d (fun i _ => pos i) major α unit H,?_⟩
  intro b hb
  have mass (i) (hi : i ∈ Ω) : adjointMass (b i) Z E = d i :=
    adjoint_packet_mass E n (b i) (a i) (hb i hi)
  refine ⟨mass,applyBounds _ (fun i hi => (pos i).trans_eq (mass i hi).symm) ?_ α unit H⟩
  intro i hi
  by_cases hx : i ∈ Ω
  · rw [mass i hx]
    exact major i hi
  simpa only [if_neg hx] using major i hi

end QuadraticTwists.Hilbert.Hecke
