import QuadraticTwists.StationWeight
import QuadraticTwists.RankSaddleGeometry
import QuadraticTwists.RankWeightJet

/-! # Recovery of the differentiated stationary weights, §21.1

The §6 recovery discards a candidate whose stationary point lies above
the scale cutoff.  The same argument serves the differentiated weights:
the high line of `DiffTrace.V_high` gives an arbitrary power saving
above the cutoff, while the mild growth of the jets gives a bound of
absolute size at the stationary point of any candidate, because that
point has logarithmic size `O(log K) = O(T)`.  The partition itself
carries no weight, so the mass of §6 is reused verbatim.
-/
noncomputable section
namespace QuadraticTwists.StationWeight.Rank
open Real Finset Arithmetic Arithmetic.Sieve DoublePoisson SaddleSum
open Arithmetic.RankKernel (V)
open Arithmetic.Joint.LogTilt.RankProfile (T)
open Arithmetic.MellinBounds (ell ell_pos twice_ell)
open Arithmetic.SmoothMellin (E upperAt)
open scoped Classical

variable {Z : ℕ} {t : Triple}

/-! ### Elementary size of the data of a candidate -/

theorem A_one (ht : Candidate Z t) : 1 ≤ SaddleMellin.A t := by
  have h := Nat.pos_of_mul_pos_right (x_pos ht)
  rw [SaddleMellin.A]
  exact_mod_cast h

theorem B_one (ht : Candidate Z t) : 1 ≤ SaddleMellin.B t := by
  have h := Nat.pos_of_mul_pos_left (x_pos ht)
  rw [SaddleMellin.B]
  exact_mod_cast h

theorem A_le (ht : Candidate Z t) : SaddleMellin.A t ≤ (Z:ℝ) := by
  have hb : 0 < t.2.2.natAbs := Nat.pos_of_mul_pos_left (x_pos ht)
  have h : t.2.1.natAbs ≤ Z := (Nat.le_mul_of_pos_right _ hb).trans ht.2.2.1.le
  rw [SaddleMellin.A]
  exact_mod_cast h

theorem B_le (ht : Candidate Z t) : SaddleMellin.B t ≤ (Z:ℝ) := by
  have ha : 0 < t.2.1.natAbs := Nat.pos_of_mul_pos_right (x_pos ht)
  have h : t.2.2.natAbs ≤ Z := (Nat.le_mul_of_pos_left _ ha).trans ht.2.2.1.le
  rw [SaddleMellin.B]
  exact_mod_cast h

theorem index_le (ht : Candidate Z t) : (t.1:ℝ) ≤ (Z:ℝ) := by
  have h := (Nat.le_of_dvd (y_pos ht) ht.2.2.2).trans (Nat.sub_le Z (x t))
  exact_mod_cast h

/-- The arithmetic of a stationary scale, with every quantity abstract. -/
theorem star_core {k c q w r s : ℝ} (hk : 8*π ≤ k) (hc1 : 1 ≤ c) (hck : c ≤ s*s)
    (hq1 : 1 ≤ q) (hqs : q ≤ s) (hw1 : 1 ≤ w) (hws : w ≤ s) (hra : 1/s ≤ r)
    (hrs : r ≤ s) (hs1 : 1 ≤ s) (hsk : s*s ≤ k) :
    1/k ≤ (k-1)*c*q/(4*π*w)*r ∧ (k-1)*c*q/(4*π*w)*r ≤ k^3 := by
  have hpi := Real.pi_gt_three
  have hk2 : (2:ℝ) ≤ k := by nlinarith
  have hkp : (0:ℝ) < k := by linarith
  have hsp : (0:ℝ) < s := by linarith
  have hwp : (0:ℝ) < w := by linarith
  have hrp : (0:ℝ) < r := lt_of_lt_of_le (by positivity) hra
  have hpip : (0:ℝ) < 4*π*w := by positivity
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ hpip]
    have a1 : 1/k*(4*π*w) ≤ 1/k*(4*π*s) := by
      have h := mul_le_mul_of_nonneg_left hws
        (show (0:ℝ) ≤ 1/k*(4*π) by positivity)
      linarith
    have a2 : 1/k*(4*π*s) ≤ (k-1)*(1/s) := by
      rw [div_mul_eq_mul_div, one_mul, mul_one_div, div_le_div_iff₀ hkp hsp]
      nlinarith [mul_le_mul_of_nonneg_left hsk (show (0:ℝ) ≤ 4*π by positivity),
        mul_le_mul_of_nonneg_right hk hkp.le, mul_lt_mul_of_pos_right hpi hkp]
    have a3 : (1:ℝ)/s ≤ c*q*r := by
      calc (1:ℝ)/s = 1*1*(1/s) := by ring
        _ ≤ c*q*r := by gcongr
    have a4 : (k-1)*(1/s) ≤ (k-1)*c*q*r := by
      have h := mul_le_mul_of_nonneg_left a3 (show (0:ℝ) ≤ k-1 by linarith)
      linarith
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ hpip]
    have hss0 : (0:ℝ) ≤ s*s := mul_nonneg hsp.le hsp.le
    have e1 : (k-1)*c ≤ k*(s*s) :=
      mul_le_mul (by linarith) hck (by linarith) hkp.le
    have e2 : q*r ≤ s*s := mul_le_mul hqs hrs hrp.le hsp.le
    have e3 : (k-1)*c*q*r ≤ (k*(s*s))*(s*s) := by
      calc (k-1)*c*q*r = ((k-1)*c)*(q*r) := by ring
        _ ≤ (k*(s*s))*(s*s) :=
            mul_le_mul e1 e2 (mul_nonneg (by linarith) hrp.le)
              (mul_nonneg hkp.le hss0)
    have e4 : (k*(s*s))*(s*s) ≤ k^3 := by
      nlinarith [mul_le_mul hsk hsk hss0 hkp.le]
    have e5 : (1:ℝ) ≤ 4*π*w := by
      nlinarith [mul_le_mul_of_nonneg_left hw1 (show (0:ℝ) ≤ 4*π by positivity)]
    have e6 : k^3 ≤ k^3*(4*π*w) := le_mul_of_one_le_right (pow_pos hkp 3).le e5
    linarith

/-- Both stationary scales of a candidate have polynomial size.
`mStar` and `nStar` differ only by the ratio. -/
theorem star_range {J : Instance} {Q v : ℕ} {a b : ℝ} (hk : 8*π ≤ K J)
    (hz : ((Q^2*v:ℕ):ℝ) ≤ K J) (ht : Candidate (Q^2*v) t)
    (ha : 1 ≤ a) (haz : a ≤ ((Q^2*v:ℕ):ℝ)) (hb : 1 ≤ b)
    (hbz : b ≤ ((Q^2*v:ℕ):ℝ)) :
    1/K J ≤ (K J-1)*t.1*Q/(4*π*√(y (Q^2*v) t:ℝ))*√(b/a) ∧
      (K J-1)*t.1*Q/(4*π*√(y (Q^2*v) t:ℝ))*√(b/a) ≤ K J^3 := by
  have hpi := Real.pi_gt_three
  have hk2 : (2:ℝ) ≤ K J := by nlinarith
  have hq := SaddleCut.q_pos ht
  have hv := SaddleCut.v_pos ht
  have hQ1 : (1:ℝ) ≤ (Q:ℝ) := by exact_mod_cast hq
  have hv1 : (1:ℝ) ≤ (v:ℝ) := by exact_mod_cast hv
  have hZ1 : (1:ℝ) ≤ ((Q^2*v:ℕ):ℝ) := by push_cast; nlinarith
  have hZp : (0:ℝ) < ((Q^2*v:ℕ):ℝ) := by linarith
  have hss : √((Q^2*v:ℕ):ℝ)*√((Q^2*v:ℕ):ℝ) = ((Q^2*v:ℕ):ℝ) :=
    Real.mul_self_sqrt hZp.le
  have hs1 : (1:ℝ) ≤ √((Q^2*v:ℕ):ℝ) := by
    rw [show (1:ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt hZ1
  have hsp : (0:ℝ) < √((Q^2*v:ℕ):ℝ) := by linarith
  have hQs : (Q:ℝ) ≤ √((Q^2*v:ℕ):ℝ) := by
    have hqq : ((Q:ℝ))^2 ≤ ((Q^2*v:ℕ):ℝ) := by push_cast; nlinarith
    calc (Q:ℝ) = √(((Q:ℝ))^2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := Real.sqrt_le_sqrt hqq
  have hy1 : (1:ℝ) ≤ (y (Q^2*v) t:ℝ) := by exact_mod_cast y_pos ht
  have hyZ : ((y (Q^2*v) t:ℕ):ℝ) ≤ ((Q^2*v:ℕ):ℝ) := by exact_mod_cast Nat.sub_le _ _
  have hys : √(y (Q^2*v) t:ℝ) ≤ √((Q^2*v:ℕ):ℝ) := Real.sqrt_le_sqrt hyZ
  have hy1' : (1:ℝ) ≤ √(y (Q^2*v) t:ℝ) := by
    rw [show (1:ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt hy1
  have hc1 : (1:ℝ) ≤ (t.1:ℝ) := by exact_mod_cast ht.1
  have hcZ : (t.1:ℝ) ≤ ((Q^2*v:ℕ):ℝ) := index_le ht
  have hap : (0:ℝ) < a := by linarith
  have hratio : b/a ≤ ((Q^2*v:ℕ):ℝ) := by
    rw [div_le_iff₀ hap]
    nlinarith
  have hrs : √(b/a) ≤ √((Q^2*v:ℕ):ℝ) := Real.sqrt_le_sqrt hratio
  have hra : 1/√((Q^2*v:ℕ):ℝ) ≤ √(b/a) := by
    have hz' : (((Q^2*v:ℕ):ℝ))⁻¹ ≤ b/a := by
      rw [inv_le_iff_one_le_mul₀ hZp, div_mul_eq_mul_div, le_div_iff₀ hap]
      nlinarith
    calc 1/√((Q^2*v:ℕ):ℝ) = √((((Q^2*v:ℕ):ℝ))⁻¹) := by
          rw [Real.sqrt_inv]
          field_simp
      _ ≤ √(b/a) := Real.sqrt_le_sqrt hz'
  exact star_core hk hc1 (by rw [hss]; exact hcZ) hQ1 hQs hy1' hys hra hrs hs1
    (by rw [hss]; exact hz)

theorem mStar_range {J : Instance} {Q u v : ℕ} (hk : 8*π ≤ K J)
    (hz : ((Q^2*v:ℕ):ℝ) ≤ K J) (hu : 0 < u) (hul : (u:ℝ) ≤ K J)
    (ht : Candidate (Q^2*v) t) :
    1/K J ≤ (u:ℝ) * mStar (K J-1) Q (Q^2*v) t ∧
      (u:ℝ) * mStar (K J-1) Q (Q^2*v) t ≤ K J^4 := by
  have hpi := Real.pi_gt_three
  have hk2 : (2:ℝ) ≤ K J := by nlinarith
  have hkp : (0:ℝ) < K J := by linarith
  have h := star_range hk hz ht (A_one ht) (A_le ht) (B_one ht) (B_le ht)
  have hu1 : (1:ℝ) ≤ (u:ℝ) := by exact_mod_cast hu
  rw [mStar, (SaddleMellin.ratios ht).1]
  set w := (K J-1)*(t.1:ℝ)*(Q:ℝ)/(4*π*√(y (Q^2*v) t:ℝ))*
    √(SaddleMellin.B t/SaddleMellin.A t) with hw
  have hwp : 0 < w := lt_of_lt_of_le (by positivity) h.1
  refine ⟨h.1.trans ?_, ?_⟩
  · calc w = 1*w := (one_mul w).symm
      _ ≤ (u:ℝ)*w := mul_le_mul_of_nonneg_right hu1 hwp.le
  · calc (u:ℝ)*w ≤ K J*K J^3 := mul_le_mul hul h.2 hwp.le (by linarith)
      _ = K J^4 := by ring

theorem nStar_range {J : Instance} {Q v : ℕ} (hk : 8*π ≤ K J)
    (hz : ((Q^2*v:ℕ):ℝ) ≤ K J) (ht : Candidate (Q^2*v) t) :
    1/K J ≤ nStar (K J-1) Q (Q^2*v) t ∧
      nStar (K J-1) Q (Q^2*v) t ≤ K J^4 := by
  have hpi := Real.pi_gt_three
  have hk2 : (2:ℝ) ≤ K J := by nlinarith
  have hkp : (0:ℝ) < K J := by linarith
  have h := star_range hk hz ht (B_one ht) (B_le ht) (A_one ht) (A_le ht)
  rw [nStar, (SaddleMellin.ratios ht).2]
  refine ⟨h.1, h.2.trans ?_⟩
  have hm : (0:ℝ) ≤ K J^3*(K J-1) := mul_nonneg (pow_pos hkp 3).le (by linarith)
  nlinarith

/-- The logarithm of either stationary scale is `O(T)`. -/
theorem point_log {J : Instance} {Q u v : ℕ} (hk : 8*π ≤ K J)
    (hz : ((Q^2*v:ℕ):ℝ) ≤ K J) (hu : 0 < u) (hul : (u:ℝ) ≤ K J)
    (ht : Candidate (Q^2*v) t) (hTK : Real.log (K J) ≤ T J) (hT : 1 ≤ T J) :
    |Real.log ((u:ℝ) * mStar (K J-1) Q (Q^2*v) t)| ≤ 4*T J ∧
      |Real.log (nStar (K J-1) Q (Q^2*v) t)| ≤ 4*T J := by
  have hpi := Real.pi_gt_three
  have hk2 : (2:ℝ) ≤ K J := by nlinarith
  have hkp : (0:ℝ) < K J := by linarith
  have hlk : 0 ≤ Real.log (K J) := Real.log_nonneg (by linarith)
  have hinv : Real.log (1/K J) = -Real.log (K J) := by
    rw [one_div, Real.log_inv]
  have key : ∀ z : ℝ, 1/K J ≤ z → z ≤ K J^4 → |Real.log z| ≤ 4*T J := by
    intro z h1 h2
    have hzp : 0 < z := lt_of_lt_of_le (by positivity) h1
    have hup : Real.log z ≤ 4*Real.log (K J) := by
      have h := Real.log_le_log hzp h2
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hlo : -Real.log (K J) ≤ Real.log z := by
      have h := Real.log_le_log (by positivity) h1
      rwa [hinv] at h
    rw [abs_le]
    constructor <;> nlinarith
  exact ⟨key _ (mStar_range hk hz hu hul ht).1 (mStar_range hk hz hu hul ht).2,
    key _ (nStar_range hk hz ht).1 (nStar_range hk hz ht).2⟩

/-! ### The two estimates for the differentiated weight -/

/-- Above the scale cutoff the differentiated weight saves an
arbitrary power of the weight. -/
theorem one_weight (hs : DiffTrace.GaussianShift) {ξ A : ℝ} (hξ : 0 < ξ)
    (ha : 0 < A) (j : ℕ) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → 1 ≤ T J → ∀ Q : ℕ,
      J.D.q ≤ Q → ∀ x : ℝ, K J*Q*K J^ξ/2 ≤ x → |V J j x| ≤ C*K J^(-A) := by
  set m : ℕ := ⌈A/ξ⌉₊ + 1 with hmdef
  have hmpos : 0 < m := by rw [hmdef]; omega
  have hm0 : (0:ℝ) < (m:ℝ) := by exact_mod_cast hmpos
  have hmA : A ≤ ξ*m := by
    have h : A/ξ ≤ (m:ℝ) := by
      rw [hmdef]
      push_cast
      linarith [Nat.le_ceil (A/ξ)]
    rw [div_le_iff₀ hξ] at h
    linarith
  have hcap := DiffTrace.cap_nonneg j
  refine ⟨DiffTrace.cap j * |upperAt 0 m| * 2^m + 1, max (8*π) (2*m),
    by positivity, ?_⟩
  intro J hj hT Q hq x hx
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp hj
  have hpi := Real.pi_gt_three
  have hkp : (0:ℝ) < K J := by nlinarith
  have hk1 : (1:ℝ) ≤ K J := by nlinarith
  have hell : (m:ℝ) ≤ ell J := by
    have h := twice_ell J
    linarith
  have hq0 : 0 < Q := lt_of_lt_of_le J.D.positive hq
  have hQ : (0:ℝ) < (Q:ℝ) := by exact_mod_cast hq0
  have hqr : (J.D.q:ℝ) ≤ (Q:ℝ) := by exact_mod_cast hq
  have hxi : (0:ℝ) < K J^ξ := Real.rpow_pos_of_pos hkp ξ
  have hxp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hV := DiffTrace.V_high J hs hT j 0 hm0 hell hxp
  rw [Function.iterate_zero_apply] at hV
  have hVe : |V J j x| ≤ DiffTrace.cap j * (upperAt 0 m * (K J*(J.D.q:ℝ)/x)^m) := by
    rw [Arithmetic.RankKernel.V]
    exact hV
  refine hVe.trans ?_
  have hratio : K J*(J.D.q:ℝ)/x ≤ 2/K J^ξ := by
    rw [div_le_div_iff₀ hxp hxi]
    have h1 : K J*(J.D.q:ℝ)*K J^ξ ≤ K J*(Q:ℝ)*K J^ξ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqr hkp.le) hxi.le
    linarith
  have hrnn : (0:ℝ) ≤ K J*(J.D.q:ℝ)/x :=
    div_nonneg (mul_nonneg hkp.le (by positivity)) hxp.le
  have hpow : (K J*(J.D.q:ℝ)/x)^m ≤ (2/K J^ξ)^m := pow_le_pow_left₀ hrnn hratio m
  have hscale : (2/K J^ξ)^m = 2^m*K J^(-(ξ*m)) := by
    rw [div_pow, ← Real.rpow_natCast (K J^ξ) m, ← Real.rpow_mul hkp.le,
      Real.rpow_neg hkp.le, div_eq_mul_inv]
  have hAp : (0:ℝ) < K J^(-A) := Real.rpow_pos_of_pos hkp _
  have hrp : K J^(-(ξ*m)) ≤ K J^(-A) :=
    Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
  have hstep : (K J*(J.D.q:ℝ)/x)^m ≤ 2^m*K J^(-A) := by
    refine hpow.trans ?_
    rw [hscale]
    exact mul_le_mul_of_nonneg_left hrp (by positivity)
  have hpow0 : (0:ℝ) ≤ (K J*(J.D.q:ℝ)/x)^m := pow_nonneg hrnn m
  calc DiffTrace.cap j * (upperAt 0 m * (K J*(J.D.q:ℝ)/x)^m)
      ≤ DiffTrace.cap j * (|upperAt 0 m| * (2^m*K J^(-A))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (le_abs_self _) hstep hpow0 (abs_nonneg _)) hcap
    _ = (DiffTrace.cap j * |upperAt 0 m| * 2^m) * K J^(-A) := by ring
    _ ≤ (DiffTrace.cap j * |upperAt 0 m| * 2^m + 1) * K J^(-A) :=
        mul_le_mul_of_nonneg_right (by linarith) hAp.le

/-- On arguments of logarithmic size `O(T)` the differentiated weight
is bounded by an absolute constant. -/
theorem bounded (st : DiffTrace.StirlingRatio) (hs : DiffTrace.GaussianShift)
    (j : ℕ) (A : ℝ) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → 1 ≤ T J →
      T J = Real.log (K J*(J.D.q:ℝ)) → 2 ≤ ell J → ∀ x : ℝ, 0 < x →
      |Real.log x| ≤ A*T J → |V J j x| ≤ C := by
  obtain ⟨C,K₀,hC,h⟩ := DiffTrace.RankWeight.V_jets st hs j
  have hC0 := hC 0
  have hexp := Real.exp_pos |A|
  refine ⟨C 0 * Real.exp |A| + 1, K₀, by nlinarith, ?_⟩
  intro J hj hT hTe hell x hx hlog
  have hTp : (0:ℝ) < T J := by linarith
  have hv := h J hj hT hTe hell 0 x hx
  rw [Function.iterate_zero_apply] at hv
  refine hv.trans ?_
  have hq : |Real.log x|/T J ≤ |A| := by
    rw [div_le_iff₀ hTp]
    exact hlog.trans (mul_le_mul_of_nonneg_right (le_abs_self A) hTp.le)
  have he : Real.exp (|Real.log x|/T J) ≤ Real.exp |A| := Real.exp_le_exp.mpr hq
  nlinarith [mul_le_mul_of_nonneg_left he hC0]


/-! ### The differentiated recovery -/

variable {J : Instance} {Q u v : ℕ} {D E : Poisson.Primitive}

/-- At a candidate above either scale cutoff the differentiated pair of
weights is negligible. -/
theorem uniform (st : DiffTrace.StirlingRatio) (hs : DiffTrace.GaussianShift)
    {ξ A : ℝ} (hξ : 0 < ξ) (ha : 0 < A) (j l : ℕ) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → 1 ≤ T J →
      T J = Real.log (K J*(J.D.q:ℝ)) → 2 ≤ ell J →
      ∀ u Q v : ℕ, 0 < u → (u:ℝ) ≤ K J → J.D.q ≤ Q →
      ((Q^2*v:ℕ):ℝ) ≤ K J → ∀ t : Triple, Candidate (Q^2*v) t →
      Large (K J) Q (Q^2*v) ξ t →
      ‖SaddleGeometry.Rank.weights J j l (K J-1) u Q (Q^2*v) t‖ ≤ C*K J^(-A) := by
  obtain ⟨C₁,K₁,hC₁,h₁⟩ := one_weight hs hξ ha j
  obtain ⟨C₂,K₂,hC₂,h₂⟩ := one_weight hs hξ ha l
  obtain ⟨D₁,K₃,hD₁,g₁⟩ := bounded st hs j 4
  obtain ⟨D₂,K₄,hD₂,g₂⟩ := bounded st hs l 4
  refine ⟨C₁*D₂ + C₂*D₁, max (max (8*π) K₁) (max K₂ (max K₃ K₄)),
    by positivity, ?_⟩
  intro J hj hT hTe hell u Q v hu hul hq hz t ht hL
  obtain ⟨⟨hk₀,hk₁⟩,hk₂,hk₃,hk₄⟩ := (show (8*π ≤ K J ∧ K₁ ≤ K J) ∧
    K₂ ≤ K J ∧ K₃ ≤ K J ∧ K₄ ≤ K J by simpa only [max_le_iff] using hj)
  have hpi := Real.pi_gt_three
  have hkp : (0:ℝ) < K J := by nlinarith
  have hqr : (1:ℝ) ≤ (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  have hTK : Real.log (K J) ≤ T J := by
    rw [hTe]
    exact Real.log_le_log hkp (le_mul_of_one_le_right hkp.le hqr)
  have hu1 : (1:ℝ) ≤ (u:ℝ) := by exact_mod_cast hu
  have hm := mStar_range (t := t) hk₀ hz hu hul ht
  have hn := nStar_range (t := t) hk₀ hz ht
  have hmp : 0 < (u:ℝ)*mStar (K J-1) Q (Q^2*v) t :=
    lt_of_lt_of_le (by positivity) hm.1
  have hnp : 0 < nStar (K J-1) Q (Q^2*v) t :=
    lt_of_lt_of_le (by positivity) hn.1
  obtain ⟨hlm,hln⟩ := point_log (t := t) hk₀ hz hu hul ht hTK hT
  have hAp : (0:ℝ) < K J^(-A) := Real.rpow_pos_of_pos hkp _
  rw [SaddleGeometry.Rank.weights, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  rcases hL with hbig|hbig
  · have hx : K J*Q*K J^ξ/2 ≤ (u:ℝ)*mStar (K J-1) Q (Q^2*v) t :=
      hbig.trans (le_mul_of_one_le_left (le_trans (by positivity) hbig) hu1)
    have hv₁ := h₁ J hk₁ hT Q hq _ hx
    have hv₂ := g₂ J hk₄ hT hTe hell _ hnp hln
    calc |V J j ((u:ℝ)*mStar (K J-1) Q (Q^2*v) t)| *
          |V J l (nStar (K J-1) Q (Q^2*v) t)|
        ≤ (C₁*K J^(-A))*D₂ :=
          mul_le_mul hv₁ hv₂ (abs_nonneg _) (by positivity)
      _ ≤ (C₁*D₂ + C₂*D₁)*K J^(-A) := by
          have h0 : (0:ℝ) ≤ C₂*D₁ := by positivity
          nlinarith
  · have hv₂ := h₂ J hk₂ hT Q hq _ hbig
    have hv₁ := g₁ J hk₃ hT hTe hell _ hmp hlm
    calc |V J j ((u:ℝ)*mStar (K J-1) Q (Q^2*v) t)| *
          |V J l (nStar (K J-1) Q (Q^2*v) t)|
        ≤ D₁*(C₂*K J^(-A)) :=
          mul_le_mul hv₁ hv₂ (abs_nonneg _) (by positivity)
      _ ≤ (C₁*D₂ + C₂*D₁)*K J^(-A) := by
          have h0 : (0:ℝ) ≤ C₁*D₂ := by positivity
          nlinarith

/-- The retained mass may be any complex factor of norm at most one;
equality is needed only below both scale cutoffs. -/
theorem partition (st : DiffTrace.StirlingRatio) (hs : DiffTrace.GaussianShift)
    {ξ B : ℝ} (hξ : 0 < ξ) (hB : 0 < B) (j l : ℕ) :
    ∃ K₀ : ℝ, ∀ J : Instance, K₀ ≤ K J → 1 ≤ T J →
      T J = Real.log (K J*(J.D.q:ℝ)) → 2 ≤ ell J →
      ∀ u Q v : ℕ, 0 < u → (u:ℝ) ≤ K J → J.D.q ≤ Q →
      ((Q^2*v:ℕ):ℝ) ≤ K J → ∀ t, Candidate (Q^2*v) t →
      ∀ w : ℂ, ‖w‖ ≤ 1 → (¬Large (K J) Q (Q^2*v) ξ t → w = 1) →
      ‖principalTerm (K J-1) Q (Q^2*v) t
        (SaddleGeometry.Rank.weights J j l (K J-1) u Q (Q^2*v) t -
          w * SaddleGeometry.Rank.weights J j l (K J-1) u Q (Q^2*v) t)‖ ≤
        allowance (K J) B Q (Q^2*v) t := by
  obtain ⟨C,K₁,hC,h₁⟩ := uniform st hs hξ (show (0:ℝ) < 2 by norm_num) j l
  refine ⟨max K₁ (max 2 (2*C/B)),?_⟩
  intro J hj hT hTe hell u Q v hu hul hq hz t ht w hw heq
  obtain ⟨hk₁,hk⟩ := max_le_iff.mp hj
  obtain ⟨hk₂,hk₃⟩ := max_le_iff.mp hk
  have pk := zero_lt_one.trans (weight_gt J)
  apply StationWeight.per_entry hk₂ ht
  by_cases h : Large (K J) Q (Q^2*v) ξ t
  · have hZ := Real.one_le_sqrt.mpr (show (1:ℝ) ≤ ((Q^2*v:ℕ):ℝ) by
      exact_mod_cast Nat.zero_lt_of_lt ht.2.2.1)
    have hV := h₁ J hk₁ hT hTe hell u Q v hu hul hq hz t ht h
    rw [← one_sub_mul,norm_mul]
    have hW : ‖1-w‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one];linarith)
    apply (mul_le_mul hW hV (norm_nonneg _) (by norm_num)).trans
    apply le_trans _ (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right hB.le hZ) pk.le)
    rw [Real.rpow_neg pk.le,Real.rpow_two]
    rw [div_le_iff₀ hB] at hk₃
    rw [← div_eq_mul_inv, ← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos pk) pk]
    nlinarith [mul_le_mul_of_nonneg_right hk₃ pk.le]
  · rw [heq h,one_mul,sub_self,norm_zero]
    positivity

/-- The displayed finite leading sum of §21.1. -/
def rankMain (J : Instance) (j l : ℕ) (i : Poisson.Period Q D) (e : Poisson.Period Q E) (u v : ℕ) :=
  SaddleSum.sum i e v (candidates (Q^2*v))
    (fun t => principalTerm (K J-1) Q (Q^2*v) t
      (SaddleGeometry.Rank.weights J j l (K J-1) u Q (Q^2*v) t))

/-- Truncating either differentiated stationary amplitude at a large
scale costs an arbitrary power, even after summing all candidates. -/
theorem summed (st : DiffTrace.StirlingRatio) (hs : DiffTrace.GaussianShift)
    {ξ A : ℝ} (hξ : 0 < ξ) (ha : 0 < A) (j l : ℕ) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → 1 ≤ T J →
      T J = Real.log (K J*(J.D.q:ℝ)) → 2 ≤ ell J →
      ∀ {Q : ℕ} {D E : Poisson.Primitive} (i : Poisson.Period Q D) (e : Poisson.Period Q E)
      (u v : ℕ), 0 < u → (u:ℝ) ≤ K J → J.D.q ≤ Q → (Q:ℝ)^2*v ≤ K J →
      ∀ w : Triple → ℂ, (∀ t, Candidate (Q^2*v) t → ‖w t‖ ≤ 1) →
      (∀ t, Candidate (Q^2*v) t → ¬Large (K J) Q (Q^2*v) ξ t → w t = 1) →
      ‖rankMain J j l i e u v - SaddleSum.sum i e v (candidates (Q^2*v))
        (fun t => principalTerm (K J-1) Q (Q^2*v) t
          (w t * SaddleGeometry.Rank.weights J j l (K J-1) u Q (Q^2*v) t))‖ ≤ C*K J^(-A) := by
  obtain ⟨C,K₁,hC,h₁⟩ := uniform st hs hξ (show (0:ℝ) < A+5 by positivity) j l
  refine ⟨18*C,max 2 K₁, by positivity,?_⟩
  intro J hk hT hTe hell Q D E i e u v hu hul hq hzr w hw hw'
  have hz : ((Q^2*v:ℕ):ℝ) ≤ K J := by push_cast; exact hzr
  have hZ : ((Q^2*v:ℕ):ℝ) ≤ K J := hz
  let W := SaddleGeometry.Rank.weights J j l (K J-1) u Q (Q^2*v)
  have hp := zero_lt_one.trans (weight_gt J)
  let X := 2*(C*K J ^ (-(A+5)))
  have hx : 0 ≤ X := by unfold X; positivity
  have ht : ∀ t, Candidate (Q^2*v) t → ‖W t - w t * W t‖ ≤ X := by
    intro t ht
    by_cases hL : Large (K J) Q (Q^2*v) ξ t
    · rw [← one_sub_mul, norm_mul]
      have hg : ‖1 - w t‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hw _ ht])
      exact mul_le_mul hg (h₁ J (le_of_max_le_right hk) hT hTe hell u Q v hu hul hq
        hz t ht hL) (norm_nonneg _) (by norm_num)
    · rw [hw' _ ht hL,one_mul,sub_self,norm_zero]
      exact hx
  have hb := StationWeight.sum_bound i e (le_of_max_le_left hk) hZ hx _ ht
  simp only [rankMain,SaddleSum.sum, ← sum_sub_distrib, ← mul_sub,principalTerm,leading]
  apply hb.trans_eq
  unfold X
  rw [show -(A+5) = -A + -(5:ℝ) by ring, Real.rpow_add hp,Real.rpow_neg hp.le 5,
    show K J^(5:ℝ) = K J^5 by exact_mod_cast Real.rpow_natCast (K J) 5]
  field_simp
  ring

/-- The concrete estimate for the partition field of SaddleSum.Boxes,
for the differentiated weights. -/
theorem pieces_bound (st : DiffTrace.StirlingRatio) (hs : DiffTrace.GaussianShift)
    {ξ B : ℝ} (hξ : 0 < ξ) (hx : ξ ≤ 1/20) (hB : 0 < B) (j l : ℕ) :
    ∃ K₀ : ℝ, ∀ J : Instance, K₀ ≤ K J → 1 ≤ T J →
      T J = Real.log (K J*(J.D.q:ℝ)) → 2 ≤ ell J →
      ∀ u Q v : ℕ, 0 < u → (u:ℝ) ≤ K J → J.D.q ≤ Q → (Q:ℝ)^2*v ≤ K J →
      ∀ t, Candidate (Q^2*v) t →
      ‖principalTerm (K J-1) Q (Q^2*v) t
        (SaddleGeometry.Rank.weights J j l (K J-1) u Q (Q^2*v) t -
          ∑ b ∈ CandidateSum.boxes J Q v ξ t,
            (Dyadic.box b (SaddleCut.point J Q v t):ℂ) *
              SaddleGeometry.Rank.weights J j l (K J-1) u Q (Q^2*v) t)‖ ≤
        allowance (K J) B Q (Q^2*v) t := by
  obtain ⟨K₁,h⟩ := partition st hs hξ hB j l
  refine ⟨max 6 K₁,?_⟩
  intro J hk hT hTe hell u Q v hu hul hq hz t ht
  rw [← StationWeight.split]
  exact h J (le_of_max_le_right hk) hT hTe hell u Q v hu hul hq
    (by push_cast; exact hz) t ht _ (StationWeight.mass_bound ht J ξ)
    (StationWeight.mass_eq (le_of_max_le_left hk) hz hx ht)

/-- Exact finite leading sum with each differentiated candidate
evaluated only on the boxes selected by the frequency truncation. -/
def rankCut (J : Instance) (j l : ℕ) (i : Poisson.Period Q D) (e : Poisson.Period Q E)
    (u v : ℕ) (ξ : ℝ) :=
  SaddleSum.sum i e v (candidates (Q^2*v))
    (fun t => ∑ b ∈ CandidateSum.boxes J Q v ξ t,
      principalTerm (K J-1) Q (Q^2*v) t
        ((Dyadic.box b (SaddleCut.point J Q v t):ℂ) *
          SaddleGeometry.Rank.weights J j l (K J-1) u Q (Q^2*v) t))

theorem main_truncation (st : DiffTrace.StirlingRatio)
    (hs : DiffTrace.GaussianShift) {ξ A : ℝ}
    (hξ : 0 < ξ) (hx : ξ ≤ 1/20) (ha : 0 < A) (j l : ℕ) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → 1 ≤ T J →
      T J = Real.log (K J*(J.D.q:ℝ)) → 2 ≤ ell J →
      ∀ {Q : ℕ} {D E : Poisson.Primitive} (i : Poisson.Period Q D) (e : Poisson.Period Q E)
      (u v : ℕ), 0 < u → (u:ℝ) ≤ K J → J.D.q ≤ Q → (Q:ℝ)^2*v ≤ K J →
      ‖rankMain J j l i e u v - rankCut J j l i e u v ξ‖ ≤ C*K J^(-A) := by
  obtain ⟨C,K₁,hC,h⟩ := summed st hs hξ ha j l
  refine ⟨C,max 6 K₁,hC,?_⟩
  intro J hk hT hTe hell Q D E i e u v hu hul hq hz
  have h' := h J (le_of_max_le_right hk) hT hTe hell i e u v hu hul hq hz
    (StationWeight.mass J Q v ξ) (fun _ ht => StationWeight.mass_bound ht J ξ)
    (fun _ ht => StationWeight.mass_eq (le_of_max_le_left hk) hz hx ht)
  simpa only [rankCut,principalTerm,leading,← Finset.mul_sum,
    ← StationWeight.split] using h'

end QuadraticTwists.StationWeight.Rank
