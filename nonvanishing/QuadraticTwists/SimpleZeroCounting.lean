import QuadraticTwists.BothMeasures
import QuadraticTwists.RankTail

/-! §21.1. Pass from the fixed truncations to the original harmonic sums
and ordinary counts, including the upper bound on the order of vanishing. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve TraceError Filter Topology Finset Rank Rank.Twists Instance
open scoped Classical

variable (X : ℕ → Instance)
abbrev Events := ∀ k, Finset (Fin (X k).F.d)

def bothLower (s : Events X) (p : ℝ) :=
  Moments.Lower (fun k => min (((s k).card:ℝ)/(X k).F.d)
    (∑ i ∈ s k, weight (X k).F i)) p

def upperMass (s : Events X) (k : ℕ) :=
  max (((s k).card:ℝ)/(X k).F.d) (∑ i ∈ s k, weight (X k).F i)

variable (R : Transfer.Inputs (fun k => (X k).F))

include R in
theorem disjoint_upper (s t : Events X) {p : ℝ}
    (hl : bothLower X s p) (hd : ∀ k, Disjoint (s k) (t k)) :
    limsup (upperMass X t) atTop ≤ 1-p := by
  have ht (k : ℕ) : ((t k).card:ℝ)/(X k).F.d + ((s k).card:ℝ)/(X k).F.d ≤ 1 := by
    rw [← add_div,← Nat.cast_add,add_comm (t k).card,← card_union_of_disjoint (hd k),
      ← Transfer.uniform_mass]
    exact Law.mass_le_one _ _
  have hu (k : ℕ) : (∑ i ∈ t k, weight (X k).F i) + (∑ i ∈ s k, weight (X k).F i) ≤
      ∑ i, weight (X k).F i := by
    rw [← sum_union (hd k).symm]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (R.pos k i).le)
  have hm (q : ℝ) (hq : 1-p < q) : ∀ᶠ k in atTop, upperMass X t k < q := by
    obtain ⟨z,hz,hz'⟩ := exists_between (show 1-q < p by linarith)
    filter_upwards [hl z hz',(Transfer.harmonic_mass R).eventually_lt_const
      (show 1 < q+z by linarith)] with k hk he
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hk
    exact max_lt (by linarith [ht k]) (by linarith [hu k])
  apply (limsup_le_iff (isCoboundedUnder_le_of_eventually_le _
      (Eventually.of_forall fun k => show 0 ≤ upperMass X t k from
        le_max_of_le_left (by positivity)))
    (isBoundedUnder_of_eventually_le ((hm _ (lt_add_one _)).mono fun _ h => h.le))).mpr hm

def rankSet (n : ℕ) (b : ℕ → ℝ) : Events X :=
  fun k => univ.filter fun i => ∃ j ∈ indices n, (X k).scale (b k) ≤ ‖normalized X k i j‖

def highOrder (n : ℕ) : Events X :=
  fun k => univ.filter fun i => ∀ j, j < n+2 → unscaled X k i j = 0

def derivativeSet (b : ℕ → ℝ) : Events X := fun k => univ.filter fun i =>
  RankTail.threshold (X k) (b k) ≤ ‖deriv ((X k).X.L i) ((X k).F.halfWeight : ℂ)‖

def simpleSet : Events X := fun k => univ.filter (X k).SimpleZero

def allClips (n : ℕ) (b : ℕ → ℝ) (δ : ℝ) :=
  ∀ N : ℕ, 0 < N → RankTail.Input X (fun k => Transfer.tilted (X k).F N (R.pos k)) n b δ

variable (L : Legendre) (H : RankTail.Bonnet L) (rule : Residue.Leibniz) {n : ℕ} {b : ℕ → ℝ}
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2)

include rule hd hd'

theorem rank_count (n : ℕ) (b : ℕ → ℝ) (h : allClips X R n b δ) :
    bothLower X (rankSet X n b) (L.S n (Residue.length δ)/(1+L.S n (Residue.length δ))) := by
  apply Transfer.both R
  intro N hN
  have ht := (Residue.conditional_rank X _ L rule n b hd hd' (h N hN)).1
  unfold Moments.Family.mass Moments.Family.mean at ht
  simpa [Law.mass,sum_filter,Rank.Twists.event,rankSet,family,mul_ite] using ht

theorem rank_upper (n : ℕ) (b : ℕ → ℝ) (h : allClips X R n b δ) :
    limsup (upperMass X (highOrder X n)) atTop ≤ 1/(1+L.S n (Residue.length δ)) := by
  have hlen : 0 < Residue.length δ := div_pos (by linarith) (by positivity)
  have hp := L.S_nonneg n hlen.le
  have he : 1 - L.S n (Residue.length δ)/(1+L.S n (Residue.length δ)) =
      1/(1+L.S n (Residue.length δ)) := by
    field_simp
  rw [← he]
  apply disjoint_upper X R _ _ (rank_count X R L rule hd hd' n b h)
  intro k
  apply Finset.disjoint_left.mpr
  intro i hi ht
  obtain ⟨j,hj,hb⟩ := (mem_filter.mp hi).2
  have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hz := (mem_filter.mp ht).2 j (by omega)
  simp [normalized,hz] at hb
  exact not_le_of_gt (RankTail.scale_pos _ _) hb

include H

theorem exponential_count (n : ℕ) (b : ℕ → ℝ) (h : allClips X R n b δ) :
    limsup (upperMass X (highOrder X n)) atTop ≤
      32*((n:ℝ)+1)/(Residue.length δ * RankTail.Λ (Residue.length δ)^(2*n)) :=
  (rank_upper X R L rule hd hd' n b h).trans
    (RankTail.tail_bound L (RankTail.expansion H) n (div_pos (by linarith) (by positivity)))

theorem derivative_count (b : ℕ → ℝ) (h : allClips X R 1 b δ)
    (fe : ∀ k, (X k).FE) (neg : ∀ k, sign (X k).F (X k).D = -1) :
    bothLower X (derivativeSet X b) (1 - ((3+3*δ)/(4+δ))^3) := by
  apply Transfer.both R
  intro N hN
  have ht := RankTail.lower_one X _ b L H rule hd hd' (h N hN) fe neg
  unfold Moments.Family.mass Moments.Family.mean at ht
  simpa [Law.mass,sum_filter,derivativeEvent,derivativeSet,family,mul_ite] using ht

omit hd hd' in
theorem simple_count (b : ℕ → ℝ) (h : allClips X R 1 b 0)
    (fe : ∀ k, (X k).FE) (neg : ∀ k, sign (X k).F (X k).D = -1) :
    bothLower X (simpleSet X) (37/64) := by
  apply Transfer.both R
  intro N hN
  have ht := RankTail.simple_zeros L H rule X _ b (h N hN) fe neg
  unfold Moments.Family.mass Moments.Family.mean at ht
  simpa [Law.mass,sum_filter,simpleEvent,simpleSet,family,mul_ite] using ht

omit hd hd' in
theorem endpoint_count (n : ℕ) (b : ℕ → ℝ)
    (h : ∀ δ, 0 < δ → δ < 1/2 → allClips X R n b δ) :
    limsup (upperMass X (highOrder X n)) atTop ≤ 96*((n:ℝ)+1)/(((4+√(7:ℝ))/3)^(2*n)) := by
  have ht := exponential_count X R L H rule (le_refl (0:ℝ)) (by norm_num) n b
    (fun N hN => RankTail.all_lengths X _ n b fun δ hd hd' => h δ hd hd' N hN)
  rw [show Residue.length 0 = 1/3 by norm_num [Residue.length],RankTail.base_at_third] at ht
  convert ht using 1
  ring

open Real

def logLoss (ε : ℝ) (k : ℕ) := ε * √(log (log (K (X k))))

omit H hd hd' rule in
theorem logLoss_top (hw : Tendsto (fun k => K (X k)) atTop atTop) {ε : ℝ} (he : 0 < ε) :
    Tendsto (logLoss X ε) atTop atTop := by
  have ht := tendsto_log_atTop.comp (tendsto_log_atTop.comp hw)
  change Tendsto (fun k => ε * √(log (log (K (X k))))) atTop atTop
  simp only [sqrt_eq_rpow]
  exact ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp ht).const_mul_atTop he

def powerSet (ε : ℝ) : Events X := fun k => univ.filter fun i =>
  log (K (X k)) ^ ((1/2:ℝ)-ε) ≤ ‖deriv ((X k).X.L i) ((X k).F.halfWeight : ℂ)‖

theorem power_count (hw : Tendsto (fun k => K (X k)) atTop atTop) {ε : ℝ} (he : 0 < ε)
    (h : ∀ b, Tendsto b atTop atTop → allClips X R 1 b δ)
    (fe : ∀ k, (X k).FE) (neg : ∀ k, sign (X k).F (X k).D = -1) :
    bothLower X (powerSet X ε) (1 - ((3+3*δ)/(4+δ))^3) := by
  have ht := derivative_count X R L H rule hd hd' (logLoss X ε)
    (h _ (logLoss_top X hw he)) fe neg
  intro p hp
  filter_upwards [ht p hp,(tendsto_log_atTop.comp (tendsto_log_atTop.comp hw)).eventually
    (eventually_ge_atTop 0)] with k hk hK
  have hl := log_pos (weight_gt (X k))
  change 0 ≤ log (log (K (X k))) at hK
  have heq : RankTail.threshold (X k) (logLoss X ε k) = log (K (X k)) ^ ((1/2:ℝ)-ε) := by
    change log (K (X k)) ^ (1/2:ℝ) * exp (-(ε * √(log (log (K (X k))))) *
      √(log (log (K (X k))))) = _
    rw [rpow_def_of_pos hl,rpow_def_of_pos hl,← exp_add,neg_mul,mul_assoc,
      ← sq,sq_sqrt hK]
    congr 1
    ring
  have hs : derivativeSet X (logLoss X ε) k = powerSet X ε k := by
    simp only [derivativeSet,powerSet,heq]
  rw [← hs]
  exact hk

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
