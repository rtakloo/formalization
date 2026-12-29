import HilbertWWCalibratedEstimate
import HilbertAdjointSieveRange
import HilbertMollifierEulerIdentify
import HilbertHecke

/-! §29, lines 6810–6834. Identify all common ideal divisors with
the local Chebyshev contraction choices, then apply the short sieve. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation
open scoped ComplexConjugate Classical nonZeroDivisors ENNReal
section
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X : ℝ}
local notation "I" => Ideal (𝓞 F)

theorem ww_away_index {a : I} (ha : a ∈ awayIdeals S X) :
    idealIndex (heckeExponents (S:=S) (K:=X) a) = a := by
  obtain ⟨hn,hu,hc⟩ := (awayIdeals_mem _).mp ha
  refine full_index ?_ hu (fun w => hc _)
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hn)

theorem ww_index_factor {d a : Places S X → ℕ} (h : ∀ j, d j ≤ a j) :
    factorOut (idealIndex d) (idealIndex a) = idealIndex (fun j => a j - d j) := by
  have hn : idealIndex d ≠ 0 := prod_ne_zero_iff.mpr fun q _ => pow_ne_zero _ q.property.1
  apply mul_left_cancel₀ hn
  rw [factor_spec ((idealIndex_dvd _ _).mpr h)]
  unfold idealIndex
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by rw [← pow_add,Nat.add_sub_of_le (h j)]

set_option maxHeartbeats 1400000 in
theorem ww_ideal_product (f : I → ℝ)
    (law : ∀ k : Places S X → ℕ, f (idealIndex k) = Primes.basis k (fun q => f q.val))
    {a b : I} (ha : a ∈ awayIdeals S X) (hb : b ∈ awayIdeals S X) :
    f a * f b = ∑ d ∈ (awayIdeals S X).filter (fun d => d ∣ a ∧ d ∣ b),
      f (factorOut d a * factorOut d b) := by
  let u := heckeExponents (S:=S) (K:=X) a
  let v := heckeExponents (S:=S) (K:=X) b
  have eu : idealIndex u = a := ww_away_index ha
  have ev : idealIndex v = b := ww_away_index hb
  let g := fun d : Choices u v => fun j => (d j).val
  have le (d : Choices u v) (j) : g d j ≤ min (u j) (v j) := Nat.le_of_lt_succ (d j).isLt
  rw [← eu,← ev,law,law,basis_mul]
  refine sum_bij (fun d _ => idealIndex (g d)) ?_ ?_ ?_ ?_
  · intro d _
    have hu := (idealIndex_dvd (g d) u).mpr fun j => (le d j).trans (min_le_left _ _)
    have hv := (idealIndex_dvd (g d) v).mpr fun j => (le d j).trans (min_le_right _ _)
    refine mem_filter.mpr ⟨(awayIdeals_mem _).mpr ?_,hu,hv⟩
    rw [eu] at hu
    obtain ⟨hn,ht,hc⟩ := (awayIdeals_mem _).mp ha
    refine ⟨fun e => hn (zero_dvd_iff.mp ((dvd_of_eq e.symm).trans hu)),?_,fun p hp hd => hc p hp (hd.trans hu)⟩
    exact le_trans (Nat.cast_le.mpr (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hn)) (map_dvd Ideal.absNorm hu))) ht
  · intro d _ e _ he
    funext j
    exact Fin.ext (le_antisymm ((idealIndex_dvd (g d) (g e)).mp (dvd_of_eq he) j)
      ((idealIndex_dvd (g e) (g d)).mp (dvd_of_eq he.symm) j))
  · intro D hD
    obtain ⟨hd,h1,h2⟩ := mem_filter.mp hD
    have he := ww_away_index hd
    rw [← he,idealIndex_dvd] at h1 h2
    exact ⟨fun j => ⟨_,Nat.lt_succ_of_le (le_min (h1 j) (h2 j))⟩,mem_univ _,he⟩
  · intro d _
    rw [ww_index_factor (fun j => (le d j).trans (min_le_left _ _)),
      ww_index_factor (fun j => (le d j).trans (min_le_right _ _)),← law]
    congr 1
    unfold idealIndex contract
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j _ => pow_add _ _ _


theorem ww_euler_real (bad : Finset (FinitePlace F))
    (bad_eq : ∀ w : FinitePlace F, w ∈ bad ↔ w.maximalIdeal.asIdeal ∈ S)
    (α : FinitePlace F → ℂˣ) (ha : ∀ w, ‖(α w : ℂ)‖ = 1)
    {a : I} (h : a ∈ awayIdeals S X) :
    let z := wwEulerCoeff bad (fun w => (α w : ℂ)) a
    (z.re : ℂ) = z := by
  intro z
  have H := ww_euler_index bad bad_eq α ha (heckeExponents (S:=S) (K:=X) a)
  dsimp only at H
  rw [ww_away_index h] at H
  unfold z
  rw [H,Complex.ofReal_re]

theorem ww_cost_nonnegative {ι : Type} {K B D : ℝ} {s : Finset ι}
    {v : ι → ℝ} {a : ι → I → ℝ} (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    (hk : 1 ≤ K) (ww : WW S K B D s v a) : 0 ≤ D := by
  have h1 : (Ideal.absNorm (1 : I) : ℝ) = 1 := by simp
  have H := ww 1 h1.ge (h1.le.trans hk) (fun p hp h => (Ideal.prime_of_isPrime
    (hs p hp).1 (hs p hp).2).not_unit (isUnit_of_dvd_one h))
  rw [h1,Real.one_rpow,mul_one] at H
  have hp : 0 < K := zero_lt_one.trans_le hk
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans H) (Real.rpow_pos_of_pos hp _)

end
variable {ι F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F
attribute [local instance] adelicMeas adelicBorel fieldMeas planeAction localMeas localBorel
  axisIntMeas axisIntBorel localProper hHaar pairSigma pairInv

attribute [local instance] addA addAA rationalInv rationalConst rationalMeas axisAction axisConst axisMeas axisInv
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right
set_option synthInstance.maxHeartbeats 200000

set_option maxHeartbeats 9000000 in
theorem ww_fixed_sieve (v : V)
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    (even : ∀ j, Even (n j + 1))
    {K : ℝ} (weight : ∏ j, ((n j:ℝ)+1) = K)
    {S : Set (Ideal (𝓞 F))} (bad : Finset (FinitePlace F))
    (bad_eq : ∀ w : FinitePlace F, w ∈ bad ↔ w.maximalIdeal.asIdeal ∈ S)
    (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    (R : ℝ) (count : ∀ Y : ℝ, 1 ≤ Y → ((awayIdeals (F:=F) ∅ Y).card:ℝ) ≤ R * Y)
    (l : Finset ι)
    (data : ∀ w ∈ bad, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (component : ∀ w (hw : w ∈ bad), ι → (data w hw).D.Ω)
    {sat : ι → Places S K → ℝ}
    {η : InfinitePlace F → Measure RealPGL} [∀ j, (η j).IsHaarMeasure]
    (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (η j))
    {levels : TraceLevels bad mixedTraceChar data component l}
    (hMass : ∀ w : bad, (data w.val w.property).D.μ ((levels.family w).levels 0) = 1)
    {P : PacketModel bad mixedTraceChar data component l (fun _ => 0) sat η n
      (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (powers : P.AllPowers)
    (hb : ∀ i : l, ∀ j, ‖klGoodAction (P.good i j) 1‖ ≤ 2)
    (regular : P.ρ = traceRight (finitePGLHaar F) η)
    (support : levels.wwLevel.FullSupport)
    {cusp : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (law : KLOperatorLaw η cusp n even)
    (low : ∀ i u, P.fixedVector levels i u ∈ cusp)
    (exhaust : KLFixed η cusp (wwLevelIdeal bad levels.R) ≤ P.fixedSpan levels)
    (dim : FiniteDimensional ℂ ↥(KLFixed η cusp (wwLevelIdeal bad levels.R)))
    (reps : ContinuousReps (KLFixed η cusp (wwLevelIdeal bad levels.R)))
    (hbad : ∀ w ∉ bad, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    :
    ∃ (μ : Measure U) (s : Set U) (α : ι → FinitePlace F → ℂˣ),
    μ.IsAddHaarMeasure ∧ μ.Regular ∧ IsAddFundamentalDomain F s μ ∧ μ s = 1 ∧
    (∀ i w, ‖(α i w : ℂ)‖ = 1) ∧
    (∀ i ∈ l, ∀ j, sat i j = 2 * (α i (goodPlace j) : ℂ).re) ∧
    let ψ : U → ℂ := mixedDomainChar mixedTraceChar
    let vec := P.shellIn levels regular (fun w => (bad_eq w).mp) low
    let point := traceAxis bad mixedTraceChar data
    let evalAt := evaluation (KLFixed η cusp (wwLevelIdeal bad levels.R)) reps
    let t := traceTests bad mixedTraceChar data
    let A := fun i => ∏ w ∈ bad, if hw : w ∈ bad then (data w hw).B.A (component w hw i) else 1
    let E := Real.exp (-2*Real.pi*Fintype.card V)
    let phase := fun x => conj (ψ x)
    let ev := fun x => phase x • evalAt (point x)
    let W := fun i x => ev x (vec i)
    let L := coverIdeal bad t.fixed
    let d := fun w => coverCost w (t.fixed w).indices (t.fixed w).B
    let C := ∏ w ∈ bad, max 1 (d w)
    let ν := μ.restrict s
    let ρ := fun i => (∫ x, W i x ∂ν) / (E : ℂ)

    let a := fun i => wwEulerCoeff bad (fun w => (α i w : ℂ))
    let B := ∏ w ∈ bad, familyIntegral bad mixedTraceChar data w
    let cost := wwCost (Fintype.card V) (C * divisorCost F (1/8)) (Ideal.absNorm L) (1/8)

    ∀ (Ω : Finset ι), Ω ⊆ l → ∀ d₀ : ι → ℝ,
    (∀ i ∈ l, (if i ∈ Ω then d₀ i else 0) ≤ spectralMass bad n (ρ i) * A i) →
    ∀ T : Finset (Ideal (𝓞 F)), T ⊆ awayIdeals S (K^(1/4:ℝ)) →
    ∀ x : Ideal (𝓞 F) → ℂ,
    ∑ i ∈ Ω, d₀ i * ‖∑ m ∈ T, x m * a i m‖^2 ≤
      (B + cost * R^2) * ∑ m ∈ T, ‖x m‖^2 := by
  obtain ⟨μ,s,α,hμ,hr,hdom,hvol,ha,hx,hi,ww⟩ :=
    ww_calibrated_estimate (P:=P) (levels:=levels) v n hn even weight bad bad_eq l
      data component kl hMass powers hb regular support law low exhaust dim reps hbad
  refine ⟨μ,s,α,hμ,hr,hdom,hvol,ha,hx,?_⟩
  intro ψ vec point evalAt t A E phase ev W L d C ν ρ a B cost Ω sub d₀ major T ht x
  have hk : 1 ≤ K := by
    rw [← weight]
    simpa using (prod_le_prod (s:=univ) (f:=fun _ : V => (1:ℝ)) (g:=fun j => (n j:ℝ)+1) (fun _ _ => zero_le_one) (fun _ _ => by simp))
  have hd : 0 ≤ cost := ww_cost_nonnegative hs hk ww
  let f := fun i m => (a i m).re
  have H := adjoint_sieve_range hs K B cost R hk hd count l Ω sub
    (fun i => spectralMass bad n (ρ i) * A i) d₀ major f ww T ht
    (fun i h i₁ h₁ i₂ h₂ => ww_ideal_product (f i) (hi _ i h) (ht h₁) (ht h₂)) x
  refine le_trans (le_of_eq ?_) (H.trans (adjoint_sieve_uniform K B cost R hk hd T x))
  refine sum_congr rfl fun i _ => ?_
  have eq : (∑ m ∈ T, x m * a i m) = ∑ m ∈ T, x m * (f i m : ℂ) :=
    sum_congr rfl fun m hm => congrArg (x m * ·) (ww_euler_real bad bad_eq (α i) (ha i) (ht hm)).symm
  rw [eq]

end QuadraticTwists.Hilbert.Hecke
