import QuadraticTwists.ListCharacters
import QuadraticTwists.ListCrossSharp
import QuadraticTwists.UnionMoments

/-! The moments and missed contribution under fixed clipped laws for moving lists. -/
noncomputable section
namespace QuadraticTwists.Exceptions.ListCharacters.Batch
open Arithmetic Arithmetic.Sieve Arithmetic.Transfer Arithmetic.TraceError Arithmetic.Instance
open Filter Topology Real Finset
open scoped Classical

variable (b : ℕ → Batch) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (T : Inputs (fun k => (b k).F)) (D : Ramanujan)
    {N : ℕ} (hN : 0 < N) {δ M a : ℝ} (hd : 0 ≤ δ) (hm : 0 < M)
    (ha : 0 < a) (ha' : a < (1-2*δ)/4)
    (hk : Tendsto (fun n => (b n).k) atTop atTop)
    (hq : ∀ᶠ n in atTop, ∀ i, (((b n).twist i).q:ℝ) ≤ M*(b n).k^δ)

def μ (T : Inputs (fun n => (b n).F)) (N n : ℕ) := tilted (b n).F N (T.pos n)
def V (N : ℕ) (a : ℝ) (n : ℕ) (i : Fin (b n).count) :=
  (box ((b n).single i) (places N) a).value

def miss (h : ℕ → ℝ) (N : ℕ) (a : ℝ) (n : ℕ) (i : Fin (b n).count) (x : Fin (b n).F.d) :=
  if (b n).base.scale (h n) ≤ ‖((b n).continuation i).central x‖ then 0 else |V b N a n i x|

include E H F D hN hd hm ha ha' hk hq

theorem one_column (h : ℕ → ℝ) (hh : Tendsto h atTop atTop) (i : ∀ n, Fin (b n).count) :
    Tendsto (fun n => (μ b T N n).avg (V b N a n (i n))) atTop (𝓝 1) ∧
    (∃ Q : ℕ → ℝ, Tendsto Q atTop (𝓝 (1 + (1+δ)/a)) ∧
      ∀ᶠ n in atTop, (μ b T N n).avg (fun x => V b N a n (i n) x ^ 2) ≤ Q n) ∧
    Tendsto (fun n => (μ b T N n).avg (miss b h N a n (i n))) atTop (𝓝 0) := by
  let J := fun n => (b n).single (i n)
  let P := places N
  let ν := μ b T N
  have hs : ∀ᶠ n in atTop, sign (J n).F (J n).D = 1 :=
    Eventually.of_forall fun n => (b n).admissible _
  have hc : ∀ᶠ n in atTop, ((J n).D.q : ℝ) ≤ M*K (J n)^δ := hq.mono fun n hn => hn _
  have ha3 : a < (1-2*δ)/3 := by linarith
  have hr := assemble J ν P E (places_prime N) hd hm ha hk hc
    (clipped_moments J E H F T D hN hd hm ha ha3 hk hs hc)
  obtain ⟨U,hu,hU⟩ := conductor J hm hk hc
  obtain ⟨Q,hQ,hb⟩ := upper_square J ν P ha hr hu hU
  refine ⟨mean_limit J ν P ha hr,⟨Q,hQ,hb⟩,?_⟩
  obtain ⟨B,hB,hdom⟩ := clip_domination J H.hecke D T hN
  have ht := smoothing_of_domination J _ ν P hB hdom
    (Joint.LogTilt.size_smoothing J P E H (places_prime N) hd hm ha ha3 hk hc T.pos D h hh F hs)
  exact absolute_leakage_limit J ν P ht hQ hb

def Good (a : ℝ) (n : ℕ) (i j : Fin (b n).count) :=
  j ∉ (b n).row.bad (radius a (b n).k (b n).count) i

def residual (N : ℕ) (a : ℝ) (n : ℕ) (i j : Fin (b n).count) (x : Fin (b n).F.d) :=
  if Good b a n i j then V b N a n i x * V b N a n j x - 1 else 0

theorem clipped_pair (ho : OrderedAtOne) {C : ℝ} (hH : Ratio.Hadamard C)
    (ht : Tendsto (fun n => ((b n).count : ℝ)) atTop atTop)
    (i j : ∀ n, Fin (b n).count) :
    Tendsto (fun n => (μ b T N n).avg (residual b N a n (i n) (j n))) atTop (𝓝 0) := by
  let J := fun n => (b n).single (i n)
  let L := fun n => (b n).single (j n)
  let P := places N
  have hp := places_prime N
  have ha3 : a < (1-2*δ)/3 := by linarith
  have hi : ∀ᶠ n in atTop, ((J n).D.q : ℝ) ≤ M*K (J n)^δ := hq.mono fun n hn => hn _
  have hj : ∀ᶠ n in atTop, ((L n).D.q : ℝ) ≤ M*K (L n)^δ := hq.mono fun n hn => hn _
  obtain ⟨X,hx⟩ := CrossPad.sharp_size J P E H F hp hd hm ha ha3 hk
    (Eventually.of_forall fun n => (b n).admissible _) hi
  obtain ⟨Y,hy⟩ := CrossPad.sharp_size L P E H F hp hd hm ha ha3 hk
    (Eventually.of_forall fun n => (b n).admissible _) hj
  have hmass := harmonic_mass T
  refine clip_limit J hN T H.hecke D (fun n => residual b N a n (i n) (j n)) ?_ ?_
  · refine ⟨X+Y+2,?_⟩
    filter_upwards [hx,hy,hmass.eventually_lt_const (show (1:ℝ)<2 by norm_num)] with n hu hv hw
    apply le_trans _ (add_le_add (add_le_add hu hv) hw.le)
    unfold mean
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    let u := V b N a n (i n) x
    let v := V b N a n (j n) x
    have he : |residual b N a n (i n) (j n) x| ≤ u^2 + v^2 + 1 := by
      unfold residual
      split
      · change |u*v-1| ≤ _
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (u+v),sq_nonneg (u-v)]
      · rw [abs_zero]; positivity
    simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left he (T.pos n x).le
  intro S c hS
  have href := tendsto_finset_sum S (fun r hr =>
    (center_trace J H.first.petersson hk (hS r hr).1).const_mul (c r))
  simp only [mul_ite,mul_zero,mul_one,Finset.sum_ite_eq'] at href
  have htk : ∀ᶠ n in atTop, ((b n).count : ℝ) ≤ (b n).k := by
    filter_upwards [hq,product_range hk (by linarith : δ < 1/2) M,hk.eventually
      (eventually_ge_atTop 1)] with n hq' he hk'
    exact (b n).row.list_card hk' ((b n).row.covered hq' he).2
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨n₀,hu⟩ := CrossPad.sharp_uniform P hp H F E ho hH D hd hm ha ha' S hS c (half_pos he)
  filter_upwards [ht.eventually (eventually_ge_atTop (n₀:ℝ)),htk,hq,
    Metric.tendsto_nhds.mp href _ (half_pos he)] with n hn htk' hq' hbase
  by_cases hgood : Good b a n (i n) (j n)
  · obtain ⟨hne,hz⟩ := (b n).row.good hgood
    let R := (b n).pair (i n) (j n) hne
    have hm' := hu R _ hn htk' (hq' (i n)) (hq' (j n)) (T.pos n) R.admissible₁ R.admissible₂
      ((b n).disk_free _ _ hne hz P hp)
    let g := fun x => ∑ r ∈ S, c r * eigen R.F x r
    have eid : mean R.F g = ∑ r ∈ S, c r * mean R.F (fun x => eigen R.F x r) := by
      simp only [g,mean,Finset.mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    change dist (mean R.F (fun x => g x * residual b N a n (i n) (j n) x)) 0 < ε
    have eq : mean R.F (fun x => g x * residual b N a n (i n) (j n) x) =
        mean R.F (fun x => g x * (V b N a n (i n) x * V b N a n (j n) x)) - mean R.F g := by
      simp only [mean,residual,if_pos hgood,mul_sub,mul_one,sum_sub_distrib]
    rw [eq,Real.dist_eq,sub_zero,← Real.dist_eq]
    rw [← Real.dist_eq] at hm'
    refine lt_of_le_of_lt (dist_triangle _ (if 1 ∈ S then c 1 else 0) _) ?_
    rw [dist_comm _ (mean R.F g),eid]
    exact (add_lt_add hm' hbase).trans_le (by linarith)
  · simpa [residual,hgood,mean] using he

end QuadraticTwists.Exceptions.ListCharacters.Batch
