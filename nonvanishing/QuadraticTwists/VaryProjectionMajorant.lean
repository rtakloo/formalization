import QuadraticTwists.SemiMajorant
import QuadraticTwists.VaryProjectionGram

/-! Moving prime and semiprime majorants conditional on the short sums. -/

noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VaryProjection.Trimmed
open Sieve Sieve.SmallProduct TraceError Projection Real Filter Topology Finset Gaussian Intervals
open ShortGaussian PrimeMoment
open Transfer hiding c
open Majorant
variable {J : ℕ → Instance} {x y ρ : Vector (fun k => (J k).F.d)} {m : ℝ}
variable [dl : DetectorLength]
theorem prime_fourth (E : PrimeEstimates) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (h : TransferRows J x y ρ m) (hd : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0))
    :
    Upper x y ρ m (fun k i => |primesPart (J k) i| ^ 4) (3 * (0.91:ℝ)^2) := by
  have hw' : ∀ k p, p ∈ full (J k) → |coeffs (J k) p| ≤ 1 := by
    intro k p hp
    have hl : 1/100 ≤ time (X (J k)) p := by simpa using (mem_filter.mp hp).2.1
    rw [coeffs,abs_mul]
    apply mul_le_one₀ (FirstMoment.character _ _) (abs_nonneg _)
    rw [b₁,abs_of_nonneg (le_min (by linarith) zero_le_one)]
    exact min_le_right _ _
  have hv : ∀ᶠ k in atTop, variance (full (J k)) (coeffs (J k)) ≤ 0.91 := by
    have hm := VaryProjection.self_windows J E hw hd dl.pos
    have h₁ := hm.two (1/100) 1 (by norm_num) (by norm_num) (by norm_num) true
    have h₂ := hm.zero 1 (3/2) (by norm_num) (by norm_num) (by norm_num) false
    have ht := (h₁.add h₂)
    have hl := ht.eventually (gt_mem_nhds (show 1 * (((1:ℝ)^2-(1/100)^2)/2) + 1 * log (3/2/1) < 0.91 by
      rw [div_one]; linarith [log_three_halves_bounds.2]))
    filter_upwards [hl] with k hk
    rw [prime_variance]
    exact le_of_lt hk
  have ht := even_window H hh hw h (r := 2) (l := 1/100) (u := 3/2) (closed := true)
    (w := fun k => coeffs (J k)) (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt,dl.low,dl.high,dl.pad_pos]) hw' hv
  change Upper x y ρ m (fun k i => |poly (full (J k)) (coeffs (J k)) (J k).F i|^(2*2)) (gaussian 2 * (0.91:ℝ)^2) at ht
  norm_num [prime_poly,gaussian] at ht
  norm_num
  exact ht

theorem affine_high (E : PrimeEstimates) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (h : TransferRows J x y ρ m) (hd : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0))
    (r : ℕ) (l u a b V : ℝ) (closed : Bool)
    (hl : 1/100 ≤ l) (hu : l < u) (hu' : u ≤ 2) (hlen : dl.a*u*(2*r:ℕ) ≤ 2-2*dl.pad)
    (ha : ∀ t : ℝ, l ≤ t → t ≤ u → |a*t+b| ≤ 1)
    (hv : integral l u a b < V) :
    Upper x y ρ m (fun k i => |poly (window (X (J k)) l u closed)
      (affine (J k) a b) (J k).F i| ^ (2*r)) (gaussian r * V^r) := by
  have hl' : 0 < l := by linarith
  apply even_window H hh hw h hl (hl'.trans hu) hu' hlen
  · intro k p hp
    obtain ⟨ht,ht'⟩ := (mem_filter.mp hp).2
    rw [affine,abs_mul]
    exact mul_le_one₀ (FirstMoment.character _ _) (abs_nonneg _)
      (ha _ (by split at ht <;> linarith) ht')
  have hm := VaryProjection.self_windows J E hw hd dl.pos
  have h₁ := (hm.two l u hl' hu hu' closed).const_mul (a^2)
  have h₂ := (hm.one l u hl' hu hu' closed).const_mul (2*a*b)
  have h₃ := (hm.zero l u hl' hu hu' closed).const_mul (b^2)
  have ht := ((h₁.add h₂).add h₃)
  simp only [one_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hv)] with k hk
  rw [affine_variance]
  exact le_of_lt hk


theorem diag_bound (E : PrimeEstimates) (D : Ramanujan)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (h : TransferRows J x y ρ m) (hd : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0))
    : Bound x y ρ m (fun k => Third.diag (J k)) 0.62 := by
  have hm := VaryProjection.self_windows J E hw hd dl.pos
  have h₁ := hm.one (1/2) 1 (by norm_num) (by norm_num) (by norm_num) false
  have h₂ := hm.zero (1/2) 1 (by norm_num) (by norm_num) (by norm_num) false
  have ht := ((h₁.sub (h₂.div_const 2)).const_mul 4)
  have hl := ht.eventually (gt_mem_nhds
    (show (4:ℝ)*(1*(1-1/2)-1*log (1/(1/2))/2) < 0.62 by
      rw [show (1:ℝ)/(1/2)=2 by norm_num]; linarith [log_two_bounds.1]))

  refine ⟨fun _ _ => 0.62^3,0.62^3,le_rfl,?_,?_⟩
  · intro a b
    have ht' := (h.plain a b).const_mul ((0.62:ℝ)^3)
    simpa only [prod,mul_sum,mul_assoc,mul_comm,mul_left_comm] using ht'
  filter_upwards [hl] with k hk
  intro i
  have hb := Third.diag_le D (J k) i
  exact pow_le_pow_left₀ (abs_nonneg _) (hb.trans (le_of_lt hk)) 3

section
variable (E : PrimeEstimates) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (h : TransferRows J x y ρ m) (hd : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0))
include E H hh hw h hd

theorem triangle_left :
    Upper x y ρ m (fun k i => |Third.lin (J k) (I1 (X (J k))) 1 (-1/2) i|^6) (15 * 0.0483^3) := by
  have h := affine_high E H hh hw h hd 3 (1/2) 1 1 (-1/2) 0.0483 false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt,dl.low,dl.high,dl.pad_pos])
    (by intro t hl hu; rw [abs_le]; constructor <;> linarith)
    (by rw [integral,show (1:ℝ)/(1/2) = 2 by norm_num]; linarith [log_two_bounds.2])
  rw [constants.2.1] at h
  exact h

theorem triangle_right :
    Upper x y ρ m (fun k i => |Third.lin (J k) (I1 (X (J k))) 0 1 i|^6) (15 * 0.6932^3) := by
  have h := affine_high E H hh hw h hd 3 (1/2) 1 0 1 0.6932 false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt,dl.low,dl.high,dl.pad_pos])
    (by intro t hl hu; rw [abs_le]; constructor <;> linarith)
    (by rw [integral,show (1:ℝ)/(1/2) = 2 by norm_num]; linarith [log_two_bounds.2])
  rw [constants.2.1] at h
  exact h

theorem separated_left :
    Upper x y ρ m (fun k i => |Third.lin (J k) (I0 (X (J k))) 1 0 i|^12) (10395 * 0.125^6) := by
  have h := affine_high E H hh hw h hd 6 (1/100) (1/2) 1 0 0.125 true
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt,dl.low,dl.high,dl.pad_pos])
    (by intro t hl hu; rw [abs_le]; constructor <;> linarith)
    (by norm_num [integral])
  rw [constants.2.2] at h
  exact h

theorem separated_right :
    Upper x y ρ m (fun k i => |Third.lin (J k) (I2 (X (J k))) 0 1 i|^4) (3 * 0.4055^2) := by
  have h := affine_high E H hh hw h hd 2 1 (3/2) 0 1 0.4055 false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt,dl.low,dl.high,dl.pad_pos])
    (by intro t hl hu; rw [abs_le]; constructor <;> linarith)
    (by rw [integral,show ((3/2):ℝ)/1 = 3/2 by norm_num]; linarith [log_three_halves_bounds.2])
  rw [constants.1] at h
  exact h

theorem lower_shift :
    Upper x y ρ m (fun k i => |Third.lin (J k) (I3 (X (J k))) 1 (-1/4) i|^6) (15 * 0.0121^3) := by
  have h := affine_high E H hh hw h hd 3 (1/4) (1/2) 1 (-1/4) 0.0121 false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt,dl.low,dl.high,dl.pad_pos])
    (by intro t hl hu; rw [abs_le]; constructor <;> linarith)
    (by rw [integral,show ((1/2):ℝ)/(1/4) = 2 by norm_num]; linarith [log_two_bounds.2])
  rw [constants.2.1] at h
  exact h

theorem upper_mass :
    Upper x y ρ m (fun k i => |Third.lin (J k) (I4 (X (J k))) 0 1 i|^6) (15 * 0.2877^3) := by
  have h := affine_high E H hh hw h hd 3 (3/4) 1 0 1 0.2877 false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt,dl.low,dl.high,dl.pad_pos])
    (by intro t hl hu; rw [abs_le]; constructor <;> linarith)
    (by rw [integral,show (1:ℝ)/(3/4) = 4/3 by norm_num]; linarith [log_four_thirds_bounds.2])
  rw [constants.2.1] at h
  exact h

theorem lower_mass :
    Upper x y ρ m (fun k i => |Third.lin (J k) (I3 (X (J k))) 0 1 i|^6) (15 * 0.6932^3) := by
  have h := affine_high E H hh hw h hd 3 (1/4) (1/2) 0 1 0.6932 false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt,dl.low,dl.high,dl.pad_pos])
    (by intro t hl hu; rw [abs_le]; constructor <;> linarith)
    (by rw [integral,show ((1/2):ℝ)/(1/4) = 2 by norm_num]; linarith [log_two_bounds.2])
  rw [constants.2.1] at h
  exact h

theorem upper_shift :
    Upper x y ρ m (fun k i => |Third.lin (J k) (I4 (X (J k))) 1 (-3/4) i|^6) (15 * 0.0056^3) := by
  have h := affine_high E H hh hw h hd 3 (3/4) 1 1 (-3/4) 0.0056 false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt,dl.low,dl.high,dl.pad_pos])
    (by intro t hl hu; rw [abs_le]; constructor <;> linarith)
    (by rw [integral,show (1:ℝ)/(3/4) = 4/3 by norm_num]; linarith [log_four_thirds_bounds.2])
  rw [constants.2.1] at h
  exact h

end

theorem combined (E : PrimeEstimates) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (D : Ramanujan) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (h : TransferRows J x y ρ m) (hd : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0))
    : Bound x y ρ m (fun k => semi (J k)) 2.04 := by
  have h₁ := product66 (C := 0.46) (triangle_left E H hh hw h hd)
    (triangle_right E H hh hw h hd) 0.0184 (by norm_num) (by norm_num)
  have h₂ := product124 (C := 0.65) (separated_left E H hh hw h hd)
    (separated_right E H hh hw h hd) 0.5325 (by norm_num) (by norm_num)
  have h₃ := product66 (C := 0.15) (lower_shift E H hh hw h hd)
    (upper_mass E H hh hw h hd) 0.0086 (by norm_num) (by norm_num)
  have h₄ := product66 (C := 0.16) (lower_mass E H hh hw h hd)
    (upper_shift E H hh hw h hd) 1377 (by norm_num) (by norm_num)
  have h₅ := neg_bound (diag_bound E D hw h hd)
  have h₆ := add_bound h₁ h₅ (by norm_num) (by norm_num)
  have h₇ := add_bound h₆ h₂ (by norm_num) (by norm_num)
  have h₈ := add_bound h₃ h₄ (by norm_num) (by norm_num)
  have ht := add_bound h₇ h₈ (by norm_num) (by norm_num)
  rw [show (0.46:ℝ)+0.62+0.65+(0.15+0.16)=2.04 by norm_num] at ht
  convert ht using 1
  funext k i
  exact Third.decompose hh (J k) i


end QuadraticTwists.Arithmetic.Joint.VaryProjection.Trimmed
