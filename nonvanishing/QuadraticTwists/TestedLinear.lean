import QuadraticTwists.Linear
import Mathlib.Tactic.LinearCombination
/-! # Inserting arbitrary fixed local Hecke polynomials in the first moment -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open TraceError Finset Filter Topology Real
open QuadraticTwists.Squarefree

def localMean (B : Box) (s : ℕ) := mean B.J.F (fun i => eigen B.J.F i s * B.value i)
def localAtom (B : Box) (s : ℕ) (m : Divisor B.Place) := mean B.J.F
  (fun i => eigen B.J.F i s * B.atom m i)

theorem local_raw (B : Box) (s : ℕ) :
    localMean B s = (∑ m, sharp B.p B.X m * localAtom B s m)/(2*B.normalizer) := by
  unfold localMean localAtom mean
  simp_rw [B.raw,mix,← mul_div_assoc,mul_sum]
  rw [← Finset.sum_div,sum_comm]
  refine congrArg (fun v : ℝ => v/(2*B.normalizer)) ?_
  refine sum_congr rfl fun m _ => ?_
  exact sum_congr rfl fun i _ => by ring

def LocalIndex (P : Finset ℕ) (s : ℕ) :=
  0 < s ∧ ∀ p : ℕ, Nat.Prime p → p ∣ s → p ∈ P

theorem atom_cancel (B : Box) (m : Divisor B.Place) (H : SecondStart.Hecke)
    {s : ℕ} (hs : LocalIndex B.P s) (hne : s ≠ 1) :
    localAtom B s m = alpha B.J.D (HarmonicBox.ix B m) *
      testedError B.J B.P (s * HarmonicBox.ix B m) := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hne
  have hz : ¬∀ q ∈ B.P, ¬q ∣ s * HarmonicBox.ix B m :=
    fun ht => ht p (hs.2 p hp hd) (dvd_mul_of_dvd_left hd _)
  rw [testedError,testedMain,if_neg hz,sub_zero]
  unfold localAtom mean
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  dsimp only [Box.atom,central]
  have eq := insert_local_monomial B m H i hs.1 hs.2
  linear_combination weight B.J.F i * (B.J.X.central i).re * test B.J B.P i * eq

theorem finite_local (B : Box) (hX : 1 ≤ B.X) {s : ℕ} {E : ℝ} (he : 0 ≤ E)
    (h : ∀ m, sharp B.p B.X m ≠ 0 → |localAtom B s m| ≤ E) :
    |localMean B s| ≤ B.X^3 * E := by
  have hn := h_one B hX
  rw [local_raw,abs_div,abs_of_pos (by linarith : 0 < 2*B.normalizer)]
  apply le_trans (div_le_self (abs_nonneg _) (by linarith : 1 ≤ 2*B.normalizer))
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sharp_cost B hX) he)
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro m _
  rw [abs_mul]
  by_cases hz : sharp B.p B.X m = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (h m hz) (abs_nonneg _)


theorem local_uniform (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) {s : ℕ} (hs : LocalIndex P s)
    {δ a M A : ℝ} (hm : 0 < M) (ha : 0 < a) (hd : δ + a < 1) (hA : 0 < A) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J →
      sign J.F J.D = 1 → (J.D.q:ℝ) ≤ M * K J ^ δ →
      |localMean (box J P a) s - (if s = 1 then 1 else 0)| ≤ C * K J ^ (-A) := by
  by_cases hne : s = 1
  · subst s
    simpa only [localMean,eigen_one,one_mul,if_pos rfl] using first_mollified H hh P hp hm ha hd hA
  have heta : 0 < (1-δ-a)/2 := by linarith
  obtain ⟨C,K₁,hC,ht⟩ := uniform_tested heta (show 0 < A+3*a by positivity) H hh
  let Q : ℕ := s * ∏ p ∈ P, p
  have hQ : 1 ≤ Q := Nat.mul_pos hs.1 (prod_pos (fun p h => (hp p h).pos))
  have hfit := Cost.fit (δ := δ) (θ := a/2) (z := 1-(1-δ-a)/2)
    hm (show 1 ≤ (Q:ℝ) by exact_mod_cast hQ) (show (0:ℝ) < 1 by norm_num) (by linarith)
  obtain ⟨K₂,h₂⟩ := eventually_atTop.mp hfit
  refine ⟨4^P.card*C,max K₁ K₂,by positivity,?_⟩
  intro J hk had hq
  have hk' : 0 < K J := zero_lt_one.trans (weight_gt _)
  have hf := h₂ (K J) ((le_max_right _ _).trans hk) J.D.q (by exact_mod_cast J.D.positive) hq
  unfold Cost.radius at hf
  rw [Real.rpow_one,← Real.rpow_two,← Real.rpow_mul hk'.le,div_mul_cancel₀ a (by norm_num),
    mul_comm (Q:ℝ)] at hf
  let B := box J P a
  rw [if_neg hne,sub_zero,← saving (K J) a A _ hk']
  refine finite_local B (valid _ _ ha) (by positivity) ?_
  intro m hsm
  rw [atom_cancel B m hh hs hne,abs_mul,mul_assoc ((4:ℝ)^P.card)]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (FirstMoment.character _ _))
  apply ht J ((le_max_left _ _).trans hk) had P hp _ (Nat.mul_pos hs.1 (HarmonicBox.ix_pos B m))
  apply le_trans _ hf
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he : s * HarmonicBox.ix B m * (∏ p ∈ P, p) = HarmonicBox.ix B m * Q := by
    unfold Q
    ring
  rw [he,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (sharp_support B m hsm) (Nat.cast_nonneg _)


/-- First moment for every fixed finite linear combination of local
Hecke indices. The limit is the coefficient of the identity. -/
theorem polynomial_limit (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (S : Finset ℕ)
    (hs : ∀ s ∈ S, LocalIndex P s) (c : ℕ → ℝ)
    (J : ℕ → Instance) {δ a M : ℝ} (hm : 0 < M) (ha : 0 < a) (hd : δ + a < 1)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (had : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M * K (J k) ^ δ) :
    Tendsto (fun k => mean (J k).F fun i =>
      (∑ s ∈ S, c s * eigen (J k).F i s) * (box (J k) P a).value i)
      atTop (𝓝 (if 1 ∈ S then c 1 else 0)) := by
  have hl (s : ℕ) (h : s ∈ S) :
      Tendsto (fun k => localMean (box (J k) P a) s) atTop
        (𝓝 (if s = 1 then (1:ℝ) else 0)) := by
    obtain ⟨C,K₀,_,ht⟩ := local_uniform H hh P hp (hs s h) hm ha hd (show (0:ℝ) < 1 by norm_num)
    have hu := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1 by norm_num)).comp hw).const_mul C
    rw [mul_zero] at hu
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
    filter_upwards [hw.eventually (eventually_ge_atTop K₀),had,hq] with k hk hsk hqk
    rw [Real.norm_eq_abs]
    exact ht (J k) hk hsk hqk
  have hsum := tendsto_finset_sum S (fun s hs' => (hl s hs').const_mul (c s))
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq'] at hsum
  apply hsum.congr
  intro k
  unfold localMean mean
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun s _ => by dsimp only [box]; ring

end QuadraticTwists.Arithmetic.Sieve
