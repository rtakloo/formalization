import HilbertHarmonicCanonicalRay
import HilbertHarmonicIncompleteEuler
import Mathlib.NumberTheory.EulerProduct.Basic

/-! §22, v1 line 5097. From the full rational Euler product to a Dirichlet ray. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Finset
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000

theorem harmonic_root_bound {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a+b‖ ≤ 2 ∧ ‖a*b‖ ≤ 1 := by
  constructor
  · exact (norm_add_le _ _).trans (by linarith)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb

def harmonicRootTerm (a b : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => a+b
  | k+2 => (a+b)*harmonicRootTerm a b (k+1) - a*b*harmonicRootTerm a b k

theorem harmonic_root_exists (α β : ℕ → ℂ) :
    ∃ w, harmonicEulerFactors w (fun p => α p + β p) (fun p => α p * β p) := by
  let w := fun n : ℕ => ∏ p ∈ n.primeFactors, harmonicRootTerm (α p) (β p) (n.factorization p)
  have pp (p : ℕ) (hp : p.Prime) (k : ℕ) : w (p^k) = harmonicRootTerm (α p) (β p) k := by
    cases k with
    | zero => simp [w,harmonicRootTerm]
    | succ k =>
      unfold w
      rw [Nat.primeFactors_prime_pow (by omega) hp,prod_singleton,hp.factorization_pow,
        Finsupp.single_eq_same]
  refine ⟨w,by simp [w],?_,?_⟩
  · intro i j hi hj cop
    unfold w
    rw [cop.primeFactors_mul,prod_union cop.disjoint_primeFactors]
    congr 1
    · refine prod_congr rfl ?_
      intro p hp
      have hn : ¬ p ∣ j := fun hd => disjoint_left.mp cop.disjoint_primeFactors hp
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hd,hj.ne'⟩)
      rw [Nat.factorization_mul hi.ne' hj.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hn,add_zero]
    refine prod_congr rfl ?_
    intro p hp
    have hn : ¬ p ∣ i := fun hd => disjoint_left.mp cop.symm.disjoint_primeFactors hp
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hd,hi.ne'⟩)
    rw [Nat.factorization_mul hi.ne' hj.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hn,zero_add]
  intro p hp
  constructor
  · simpa [harmonicRootTerm] using pp p hp 1
  intro k
  rw [pp p hp,pp p hp,pp p hp,harmonicRootTerm]

variable {α β w : ℕ → ℂ}

theorem harmonic_root_growth
    (h : harmonicEulerFactors w (fun p => α p + β p) (fun p => α p * β p))
    (bound : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ 1 ∧ ‖β p‖ ≤ 1) :
    ∀ i : ℕ, 0 < i → ‖w i‖ ≤ (i:ℝ)^2 := by
  refine Nat.recOnPrimeCoprime (P:=fun i => 0 < i → ‖w i‖ ≤ (i:ℝ)^2) (by simp) ?_ ?_
  · intro p k hp pos
    clear pos
    obtain ⟨ha,hb⟩ := harmonic_root_bound (bound p hp).1 (bound p hp).2
    have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [Nat.cast_pow,← pow_mul,mul_comm,pow_mul]
    refine le_trans (b:=(4:ℝ)^k) ?_ (pow_le_pow_left₀ (by norm_num) (by nlinarith) _)
    induction k using Nat.twoStepInduction with
    | zero => simp [h.1]
    | one => rw [pow_one,(h.2.2 p hp).1,pow_one]; linarith
    | more k ih jh =>
      rw [(h.2.2 p hp).2]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,norm_mul]
      refine (add_le_add (mul_le_mul ha jh (norm_nonneg _) (by norm_num))
        (mul_le_mul hb ih (norm_nonneg _) (by norm_num))).trans ?_
      rw [pow_succ _ (k+1),pow_succ _ k]
      linarith [show 0 ≤ (4:ℝ)^k by positivity]
  intro i j hi hj cop ih jh _
  rw [h.2.1 i j (by omega) (by omega) cop,norm_mul,Nat.cast_mul,mul_pow]
  exact mul_le_mul (ih (by omega)) (jh (by omega)) (norm_nonneg _) (sq_nonneg _)

theorem harmonic_root_local (g : ℕ → ℂ) (a b : ℂ)
    (sum : Summable g) (h₀ : g 0 = 1) (h₁ : g 1 = a+b)
    (rec : ∀ k, g (k+2) = (a+b)*g (k+1) - a*b*g k) :
    ∑' k, g k = (1-a)⁻¹ * (1-b)⁻¹ := by
  have tail := (summable_nat_add_iff 1).mpr sum
  have h := sum.tsum_eq_zero_add
  have t := tail.tsum_eq_zero_add
  rw [h₀] at h
  change (∑' k, g (k+1)) = g 1 + ∑' k, g (k+2) at t
  rw [h₁] at t
  have r : (∑' k, g (k+2)) = (a+b)*(∑' k, g (k+1)) - a*b*(∑' k, g k) := by
    simp_rw [rec]
    rw [Summable.tsum_sub (tail.mul_left _) (sum.mul_left _),tsum_mul_left,tsum_mul_left]
  rw [← mul_inv]
  apply eq_inv_of_mul_eq_one_left
  linear_combination (1-a-b)*h + t + r

theorem harmonic_root_summable
    (h : harmonicEulerFactors w (fun p => α p + β p) (fun p => α p * β p))
    (bound : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ 1 ∧ ‖β p‖ ≤ 1)
    (s : ℂ) (hs : 3 < s.re) :
    LSeriesSummable w s := by
    refine LSeriesSummable_of_le_const_mul_rpow hs ⟨1,?_⟩
    intro n hn
    rw [show (3:ℝ)-1 = ↑(2:ℕ) by norm_num,Real.rpow_natCast,one_mul]
    exact harmonic_root_growth h bound n (Nat.pos_of_ne_zero hn)

theorem harmonic_root_product
    (h : harmonicEulerFactors w (fun p => α p + β p) (fun p => α p * β p))
    (bound : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ 1 ∧ ‖β p‖ ≤ 1)
    (s : ℂ) (hs : 3 < s.re) :
    HasProd (fun p : Nat.Primes => (1-α p.val*(p.val:ℂ)^(-s))⁻¹ *
      (1-β p.val*(p.val:ℂ)^(-s))⁻¹) (LSeries w s) := by
  let f := LSeries.term w s
  have sum : Summable f := harmonic_root_summable h bound s hs
  have f0 : f 0 = 0 := by simp [f,LSeries.term_def]
  have f1 : f 1 = 1 := by simp [f,LSeries.term_def,h.1]
  have mul : ∀ {i j : ℕ}, i.Coprime j → f (i*j) = f i * f j := by
    intro i j cop
    by_cases hi : i = 0
    · simp [hi,f0]
    by_cases hj : j = 0
    · simp [hj,f0]
    simp only [f,LSeries.term_def,if_neg hi,if_neg hj,if_neg (mul_ne_zero hi hj),
      h.2.1 i j (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero hj) cop,Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow,div_mul_div_comm]
  have hp := EulerProduct.eulerProduct_hasProd f1 mul sum.norm f0
  refine HasProd.congr_fun hp ?_
  rintro ⟨p,pr⟩
  symm
  change (∑' k, f (p^k)) = (1-α p*(p:ℂ)^(-s))⁻¹ * (1-β p*(p:ℂ)^(-s))⁻¹
  refine harmonic_root_local (fun k => f (p^k)) _ _
    (sum.comp_injective (Nat.pow_right_injective pr.two_le)) (by simpa using f1) ?_ ?_
  · simp only [pow_one,f,LSeries.term_def,if_neg pr.ne_zero,(h.2.2 p pr).1,
      div_eq_mul_inv,Complex.cpow_neg,add_mul]
  intro k
  simp only [f,LSeries.term_def,if_neg (pow_ne_zero _ pr.ne_zero),(h.2.2 p pr).2]
  rw [pow_succ' p (k+1),pow_succ' p k]
  have cp (i j : ℕ) : ((↑(i*j:ℕ)):ℂ)^s = (i:ℂ)^s * (j:ℂ)^s := by
    rw [Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
  simp only [cp,div_eq_mul_inv,mul_inv_rev,
    Complex.cpow_neg]
  ring

local notation "P" => FinitePlace ℚ
local notation "W" => harmonicRatPlace

theorem harmonic_root_full_ray (a b : P → ℂ)
    (bound : ∀ v, ‖a v‖ ≤ 1 ∧ ‖b v‖ ≤ 1)
    (L : ℂ → ℂ) (ray : harmonicFullRay a b L) :
    ∃ w : ℕ → ℂ, harmonicEulerFactors w (fun p => a (W p) + b (W p))
      (fun p => a (W p) * b (W p)) ∧ ∃ C : ℝ, ∀ x : ℝ, C < x →
      HasSum (fun i : ℕ => w (i+1) / (↑((i:ℝ)+1):ℂ)^(x:ℂ)) (L x) := by
  obtain ⟨B,hB⟩ := ray
  obtain ⟨u,h⟩ := harmonic_root_exists (a ∘ W) (b ∘ W)
  refine ⟨u,h,max B 3,?_⟩
  intro x hx
  obtain ⟨hb,hs⟩ := max_lt_iff.mp hx
  have prod : HasProd (fun v : P => goodEuler v (a v) (b v) x) (LSeries u x) := by
    apply harmonicRatEquiv.hasProd_iff.mp
    refine HasProd.congr_fun (harmonic_root_product h (fun p _ => bound (W p)) x hs) ?_
    intro p
    change (1-a (W p.val)*(harmonicRatNorm (W p.val):ℂ)^(-(x:ℂ)))⁻¹ *
      (1-b (W p.val)*(harmonicRatNorm (W p.val):ℂ)^(-(x:ℂ)))⁻¹ = _
    rw [(harmonic_rat_place p.val p.property).2]
    rfl
  rw [hB x hb,prod.tprod_eq]
  have sm := harmonic_root_summable h (fun p _ => bound (W p)) x hs
  have su : HasSum (LSeries.term u x) (LSeries u x) := sm.hasSum
  rw [← hasSum_nat_add_iff' 1] at su
  simpa [LSeries.term_def] using su

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
local notation "G" => TraceGroup ℚ
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))

variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)
local notation "R" => traceRight (finitePGLHaar ℚ) ν
variable (Nlev : ℕ) (D : ℤ) (hN : Squarefree Nlev) (hD : rationalFundamental D)
local notation "S" => patternPrimes Nlev D
local notation "B₀" => D.natAbs.primeFactors

local notation "Λ" => MonoidHom.range (diagonalPGL ℚ)
local notation "E" => harmonicRatSupport Nlev D
variable (M : ∀ v : P, TracePlace v (mixedTraceChar v)
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (J : ∀ v, MixedFamily v (M v)) (σ₀ : ∀ v, (M v).D.Ω)
local notation "u₁" => (fun v : E => harmonicAxisNew M J σ₀ v)
set_option quotPrecheck false
local notation "signs" => (fun p => (labelSign ((J (W p)).label (σ₀ (W p))).2 : ℂ))
include hN hD in
theorem harmonic_actual_full_ray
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
      ∀ (c d : P → ℂ), harmonicRayRoots Nlev D l signs (c ∘ W) (d ∘ W) →
      ∀ (T : Finset P) (z : P → ℂˣ), (∀ v ∉ T, ‖(z v:ℂ)‖ = 1) →
        (∀ v ∉ T, c v + d v = (z v:ℂ)+(z v:ℂ)⁻¹ ∧ c v * d v = 1) →
        (∀ v ∈ T, ‖c v‖ ≤ 1 ∧ ‖d v‖ ≤ 1) →
      ∀ L : ℂ → ℂ, Differentiable ℂ L → harmonicFullRay c d L →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        (∀ s : ℂ, (n:ℝ)+3 < s.re → HasSum
          (fun i : ℕ => (b (i+1) / b 1) / (↑((i:ℝ)+1):ℂ)^s) (F s)) ∧
        (∀ s : ℂ, F (s+((n:ℂ)+1/2)) = L s) ∧ F ((n:ℂ)+1) = L (1/2) := by
  obtain ⟨Ξ,U,σ,V,x,y,hv,hu,tor,hx,hy,ha,hb,he⟩ :=
    harmonic_actual_euler_ray ν Nlev D hN hD M J σ₀ j exh fell ir cond n B norm smu tail act l base
  refine ⟨Ξ,U,σ,V,x,y,hv,hu,tor,hx,hy,ha,hb,?_⟩
  intro c d roots T z hz hg ht L hL ray
  have bound (v : P) : ‖c v‖ ≤ 1 ∧ ‖d v‖ ≤ 1 := by
    by_cases hv : v ∈ T
    · exact ht v hv
    obtain ⟨hc,hd⟩ := harmonic_good_root_norm (hz v hv) (hg v hv).1 (hg v hv).2
    exact ⟨hc.le,hd.le⟩
  obtain ⟨u,hu',C,hC⟩ := harmonic_root_full_ray c d bound L ray
  exact he _ _ u roots hu' L hL C hC

end QuadraticTwists.Hilbert.Hecke
