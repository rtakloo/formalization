import HilbertHarmonicActualCentral
import Mathlib.NumberTheory.LSeries.Deriv

/-! §22, line 5097. The classical continuation from a single unitary Euler ray. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Finset
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000

/-- Roots of the twisted local factor, padded by zeros in degrees one and zero. -/
def harmonicRayRoots (N : ℕ) (D : ℤ) (l s α β : ℕ → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime →
    if p ∣ D.natAbs then α p = 0 ∧ β p = 0
    else if p ∣ N then
      α p = (rationalKronecker D p:ℂ) * (-s p) / (Real.sqrt p:ℂ) ∧ β p = 0
    else ∃ a b : ℂ, a+b = l p ∧ a*b = 1 ∧
      α p = (rationalKronecker D p:ℂ)*a ∧ β p = (rationalKronecker D p:ℂ)*b

theorem harmonic_ray_rescale {N : ℕ} {D : ℤ} (hD : rationalFundamental D)
    {l s α β : ℕ → ℂ} (h : harmonicRayRoots N D l s α β) (n : ℕ)
    (p : ℕ) (hp : p.Prime) :
    α p + β p = ((rationalKronecker D p:ℂ) * harmonicPrimeClassical N n l s p) /
      (p:ℂ)^((n:ℂ)+1/2) ∧
    α p * β p = ((rationalKronecker D p:ℂ)^2 * harmonicSecondClassical N n p) /
      ((p:ℂ)^((n:ℂ)+1/2))^2 := by
  have hh := h p hp
  by_cases hd : p ∣ D.natAbs
  · rw [if_pos hd] at hh
    have hz := (harmonic_primitive_kronecker hD).choose_spec.2.2.2 p hp.pos
      (mt hp.coprime_iff_not_dvd.mp (not_not.mpr hd))
    simp [hh.1,hh.2,hz]
  rw [if_neg hd] at hh
  have ne : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have nr : (Real.sqrt p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)).ne'
  have hs : (p:ℂ)^(1/2:ℂ) = (Real.sqrt p:ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
    simp
  rw [Complex.cpow_add _ _ ne,Complex.cpow_natCast,hs]
  unfold harmonicPrimeClassical harmonicSecondClassical
  by_cases hn : p ∣ N
  · rw [if_pos hn] at hh
    rw [if_pos hn,if_pos hn,hh.1,hh.2]
    constructor
    · field_simp; ring
    simp
  rw [if_neg hn] at hh
  obtain ⟨a,b,ha,hb,h₁,h₂⟩ := hh
  rw [if_neg hn,if_neg hn,h₁,h₂,← ha]
  have sq : (Real.sqrt p:ℂ)^2 = p := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg p)
  constructor
  · field_simp
    ring
  rw [pow_add,pow_one,pow_mul,mul_pow,sq]
  field_simp
  linear_combination (rationalKronecker D p:ℂ)^2 * (p:ℂ) * (p:ℂ)^(n*2) * hb

theorem harmonic_ray_halfplane (a : ℕ → ℂ) (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (B C : ℝ) (abs : ∀ s : ℂ, B < s.re → Summable
      (fun i : ℕ => ‖a (i+1) / (↑((i:ℝ)+1):ℂ)^s‖))
    (ray : ∀ x : ℝ, C < x → HasSum
      (fun i : ℕ => a (i+1) / (↑((i:ℝ)+1):ℂ)^(x:ℂ)) (L x)) :
    ∀ s : ℂ, B < s.re → HasSum (fun i : ℕ => a (i+1) / (↑((i:ℝ)+1):ℂ)^s) (L s) := by
  have sh (s t : ℂ) : HasSum (fun i : ℕ => a (i+1) / (↑((i:ℝ)+1):ℂ)^s) t ↔
      LSeriesHasSum a s t := by
    unfold LSeriesHasSum
    conv_rhs => rw [← hasSum_nat_add_iff' 1]
    simp [LSeries.term_def]
  have sm (s : ℂ) (hs : B < s.re) : LSeriesSummable a s :=
    ((sh s _).mp (abs s hs).of_norm.hasSum).LSeriesSummable
  have bd : LSeries.abscissaOfAbsConv a ≤ B :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun x hx => sm x hx)
  have an : AnalyticOnNhd ℂ (LSeries a) {s : ℂ | B < s.re} :=
    (LSeries_analyticOnNhd a).mono (fun _ hs => bd.trans_lt (EReal.coe_lt_coe_iff.mpr hs))
  have al : AnalyticOnNhd ℂ L {s : ℂ | B < s.re} :=
    (hL.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  let t := max B C + 1
  intro s hs
  rw [sh,LSeriesHasSum_iff]
  refine ⟨sm s hs,an.eqOn_of_preconnected_of_frequently_eq al
    (convex_halfSpace_re_gt B).isPreconnected
    (show B < (t:ℂ).re by simp [t]; linarith [le_max_left B C])
    (mixed_real_ray_freq t ?_) hs⟩
  intro x hx
  exact ((sh _ _).mp (ray x (by unfold t at hx; linarith [le_max_right B C]))).LSeries_eq

theorem harmonic_ray_translate {a e d w : ℕ → ℂ} (h : harmonicEulerFactors a e d)
    (n : ℕ) (hw : harmonicEulerFactors w
      (fun p => e p / (p:ℂ)^((n:ℂ)+1/2)) (fun p => d p / ((p:ℂ)^((n:ℂ)+1/2))^2))
    (abs : ∀ s : ℂ, (n:ℝ)+3 < s.re → Summable
      (fun i : ℕ => ‖a (i+1) / (↑((i:ℝ)+1):ℂ)^s‖))
    (L : ℂ → ℂ) (hL : Differentiable ℂ L) (B : ℝ)
    (ray : ∀ x : ℝ, B < x → HasSum
      (fun i : ℕ => w (i+1) / (↑((i:ℝ)+1):ℂ)^(x:ℂ)) (L x)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ s : ℂ, (n:ℝ)+3 < s.re → HasSum
        (fun i : ℕ => a (i+1) / (↑((i:ℝ)+1):ℂ)^s) (F s)) ∧
      (∀ s : ℂ, F (s+((n:ℂ)+1/2)) = L s) ∧ F ((n:ℂ)+1) = L (1/2) := by
  let δ : ℂ := n+1/2
  let F := fun s : ℂ => L (s-δ)
  have hf : Differentiable ℂ F := hL.comp (differentiable_id.sub_const δ)
  refine ⟨F,hf,harmonic_ray_halfplane a F hf _ (B+δ.re) abs ?_,
    fun s => by simp [F,δ],?_⟩
  · intro x hx
    have hδ : ((δ.re:ℝ):ℂ) = δ := by simp [δ]
    have ht := ray (x-δ.re) (by linarith)
    rw [Complex.ofReal_sub,hδ] at ht
    convert ht using 1
    funext i
    have ne : (↑((i:ℝ)+1):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [harmonic_factors_compare h δ hw _ (Nat.succ_pos i)]
    rw [show (↑(i+1:ℕ):ℂ) = (↑((i:ℝ)+1):ℂ) by simp, Complex.cpow_sub _ _ ne,div_div_eq_mul_div]
  · unfold F δ
    congr 1
    ring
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
set_option quotPrecheck false
local notation "signs" => (fun p => (labelSign ((J (W p)).label (σ₀ (W p))).2 : ℂ))
include hN hD in
theorem harmonic_actual_euler_ray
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
      a 1 ≠ 0 ∧ b 1 ≠ 0 ∧
      ∀ (α β w : ℕ → ℂ), harmonicRayRoots Nlev D l signs α β →
        harmonicEulerFactors w (fun p => α p + β p) (fun p => α p * β p) →
      ∀ L : ℂ → ℂ, Differentiable ℂ L → ∀ C : ℝ, (∀ x : ℝ, C < x → HasSum
        (fun i : ℕ => w (i+1) / (↑((i:ℝ)+1):ℂ)^(x:ℂ)) (L x)) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        (∀ s : ℂ, (n:ℝ)+3 < s.re → HasSum
          (fun i : ℕ => (b (i+1) / b 1) / (↑((i:ℝ)+1):ℂ)^s) (F s)) ∧
        (∀ s : ℂ, F (s+((n:ℂ)+1/2)) = L s) ∧ F ((n:ℂ)+1) = L (1/2) := by
  obtain ⟨Ξ,U,σ,V,x,y,hv,hu,tor,hx,hy,ha,hb,ht,hs⟩ :=
    harmonic_actual_expansion ν Nlev D hN hD M J σ₀ j exh fell ir cond n B norm smu tail act l base
  have row := harmonic_actual_row ν Nlev D hN hD M J σ₀ cond n B smu tail act l base x hx ha
  let b := harmonicAxisPositive (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) y))
  obtain ⟨tw,_⟩ := harmonic_row_twist row hD (fun i => b i / b 1) ht
  refine ⟨Ξ,U,σ,V,x,y,hv,hu,tor,hx,hy,ha,hb,?_⟩
  intro α β w roots factors L hL C ray
  refine harmonic_ray_translate (harmonic_row_factors tw) n (w:=w) ?_
    (fun s h => (hs s h).1) L hL C ray
  refine ⟨factors.1,factors.2.1,?_⟩
  intro p hp
  obtain ⟨e,d⟩ := harmonic_ray_rescale hD roots n p hp
  have h := factors.2.2 p hp
  dsimp only at h ⊢
  rw [e,d] at h
  exact h

end QuadraticTwists.Hilbert.Hecke
