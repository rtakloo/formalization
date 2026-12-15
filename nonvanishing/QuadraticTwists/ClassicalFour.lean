import QuadraticTwists.ClassicalFourAmplitude
import QuadraticTwists.ClassicalFourFinite
import QuadraticTwists.ClassicalFourTail

/-! # Lemma 4.1. Exact untwisted cosine and uniform trace remainder

The sole external input is the indicated portion of O. Balkanova and D.
Frolenkov, Moments of L-functions and the Liouville–Green method, JEMS
23 (2021), 1333–1380, Corollary 5.2, Lemmas 5.4, 5.8, 6.1 and 6.2.
The two special kernels are quantified jointly, preserving their appearance
in both the formula and the estimates. See also the separate amplitude_bound.
-/
noncomputable section
namespace QuadraticTwists.ClassicalFour
open Arithmetic Arithmetic.Sieve Arithmetic.TraceError Real

def bfMain (k r : ℕ) :=
  4*tau r / √(r:ℝ) *
    (deriv Real.Gamma k / Real.Gamma k - Real.log (2*π) + euler - Real.log r / 2)

theorem squareMain_one {J : Instance} (hq : J.D.q = 1) (r : ℕ) :
    squareMain J r = bfMain J.F.halfWeight r := by
  haveI : Subsingleton (ZMod J.D.q) := ZMod.subsingleton_iff.mpr hq
  have hv : J.D.value r = 1 := by
    unfold Twist.value
    rw [Subsingleton.elim (r : ZMod J.D.q) 1,map_one]
  have hp := Real.pi_pos
  simp [squareMain,cq,Cq,hv,hq,K,bfMain,sub_eq_add_neg]
  left
  rw [← mul_inv_rev,Real.log_inv]

def bfTerm (Φ : ℝ → ℝ) (r m : ℕ) :=
  tau m * tau (m+r) * Φ ((r:ℝ) / ((m:ℝ)+r))

/-- The series starts at one, implemented by shifting its index. -/
def bfTail (Φ : ℝ → ℝ) (r : ℕ) := (∑' m : ℕ, bfTerm Φ r (m+1)) / √(r:ℝ)

/-- BF (6.1), (6.2) with exponent 1/4, and open-interval kernel data.
K is the full weight, the subscript of both kernels is K/2 and the
parameter called k in BF (6.2) is K/4. The constants are simultaneous. -/
def BalkanovaFrolenkov : Prop :=
  ∃ D c K₀ : ℝ, 0 < D ∧ 0 < c ∧
    ∀ J : Instance, J.D.q = 1 → Even J.F.halfWeight → K₀ ≤ K J →
      ∃ φ Φ : ℝ → ℝ, Legendre J.F.halfWeight (amplitude J.F.halfWeight) φ ∧
        ∀ r : ℕ, 1 ≤ r →
          Summable (fun m : ℕ => bfTerm Φ r (m+1)) ∧
          mean J.F (fun i => eigen J.F i r * (central J i)^2) =
            bfMain J.F.halfWeight r + bfFinite φ r +
              (1 + (-1:ℝ)^J.F.halfWeight) * bfTail Φ r ∧
          ((r:ℝ) ≤ (K J / 4)^2 → |bfTail Φ r| ≤ bfBound D c (K J) r)

theorem amp_scaled {k : ℕ} (hk : 0 < k) (hev : Even k) :
    |amplitude k| / (4*((k:ℝ)-1/2)) ≤
      (4 * √π * gammaRatio 1) / (√(2*(k:ℝ)))^3 := by
  have he : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  apply (div_le_div_of_nonneg_right (amplitude_bound hk hev) (by linarith)).trans
  rw [div_div]
  have h₁ := ratio_pos (show (0:ℝ) < 1 by norm_num)
  have hπ := Real.pi_pos
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [pow_succ,Real.sq_sqrt (by positivity),mul_comm (2*(k:ℝ))]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem lemma_4_1 (hBF : BalkanovaFrolenkov) {ε : ℝ} (hε : 0 < ε) :
    ∃ C K₁ : ℝ, 0 < C ∧ ∀ J : Instance, J.D.q = 1 → Even J.F.halfWeight →
      K₁ ≤ K J → ∀ r : ℕ, 1 ≤ r → (r:ℝ) ≤ K J →
        |squareError J r - amplitude J.F.halfWeight / √2 * cosineSum (K J) r| ≤
          C * K J ^ (-(3/2:ℝ)) * (r:ℝ)^(1/2+ε) := by
  obtain ⟨D,c,K₀,hD,hc,hBF⟩ := hBF
  obtain ⟨B,hB,ht⟩ := Cost.divisorBound (ε/2) (by positivity)
  let X := 8 * B^2 * (4 * √π * gammaRatio 1)
  let Y := decayConstant D c 3
  have hX : 0 < X := by
    have hp := ratio_pos (show (0:ℝ) < 1 by norm_num)
    have hπ := Real.pi_pos
    unfold X
    positivity
  have hY : 0 < Y := by unfold Y decayConstant; positivity
  refine ⟨X + 2 * Y,max K₀ 16,by positivity,?_⟩
  intro J hq hev hK r hr hrK
  obtain ⟨φ,Φ,hφ,htr⟩ := hBF J hq hev ((le_max_left _ _).trans hK)
  obtain ⟨_,htr,htail⟩ := htr r hr
  have hK' := (le_max_right _ _).trans hK
  have hp : 0 < K J := by linarith
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have ht' := (htail (by nlinarith)).trans (bf_rapid hD hc hr' hrK hK' 3)
  have hkr : 1/2 < (J.F.halfWeight:ℝ) := by unfold K at hK'; linarith
  have hfin := finite_error hr hφ hkr hε hB ht
  have he := hfin.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (amp_scaled J.F.weight_pos hev) (by positivity)) (by positivity))
  have he' : |bfFinite φ r - amplitude J.F.halfWeight / √2 * cosineSum (K J) r| ≤
      X / (√(K J))^3 * (r:ℝ)^(1/2+ε) := by
    apply he.trans
    unfold X K
    exact le_of_eq (by ring)
  have ht'' : |2 * bfTail Φ r| ≤ 2 * (Y / (√(K J))^3) * (r:ℝ)^(1/2+ε) := by
    rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    apply (mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 2)).trans
    exact le_mul_of_one_le_right (by change 0 ≤ 2 * (Y / (√(K J))^3); positivity)
      (Real.one_le_rpow hr' (by positivity))
  rw [squareError,squareMain_one hq,htr,hev.neg_one_pow,one_add_one_eq_two,
    show ∀ a b c d : ℝ, a+b+c-a-d=b-d+c by intros; ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add he' ht'').trans
  rw [Real.rpow_neg hp.le,show K J ^ (3/2:ℝ) = (√(K J))^3 by
    rw [sqrt_eq_rpow,← rpow_mul_natCast hp.le]; norm_num]
  exact le_of_eq (by ring)

end QuadraticTwists.ClassicalFour
