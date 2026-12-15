import QuadraticTwists.VaryProjectionGram
import QuadraticTwists.SemiPowers

/-! Moving high moments, following PrimePowers and SemiPowers with moving window limits. -/

noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VaryProjection
open Sieve Sieve.SmallProduct TraceError Projection Real Filter Topology Finset
open Transfer PrimeMoment Third
variable {J : ℕ → Instance} [dl : DetectorLength]

theorem prime_fourth (E : PrimeEstimates) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hω : ∀ k i, 0 < weight (J k).F i) (hd : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0))
    (P : Finset ℕ) :
    HighOn J P (fun k i => |primesPart (J k) i| ^ 4) (3 * (0.91:ℝ)^2) := by
  have h : Short J (fun k => full (J k)) (fun k => coeffs (J k)) (2*2) := by
    apply short_window hw (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt])
    intro k p hp
    have hl : 1/100 ≤ time (X (J k)) p := by simpa using (mem_filter.mp hp).2.1
    rw [coeffs,abs_mul]
    apply mul_le_one₀ (FirstMoment.character _ _) (abs_nonneg _)
    rw [b₁,abs_of_nonneg (le_min (by linarith) zero_le_one)]
    exact min_le_right _ _
  have hv : ∀ᶠ k in atTop, variance (full (J k)) (coeffs (J k)) ≤ 0.91 := by
    have hm := self_windows J E hw hd dl.pos
    have h₁ := hm.two (1/100) 1 (by norm_num) (by norm_num) (by norm_num) true
    have h₂ := hm.zero 1 (3/2) (by norm_num) (by norm_num) (by norm_num) false
    have ht := (h₁.add h₂)
    have hl := ht.eventually (gt_mem_nhds (show 1 * (((1:ℝ)^2-(1/100)^2)/2) + 1 * log (3/2/1) < 0.91 by
      rw [div_one]; linarith [log_three_halves_bounds.2]))
    filter_upwards [hl] with k hk
    rw [prime_variance]
    exact le_of_lt hk
  have ht := even_high H hh hw hω P 2 h hv
  norm_num [prime_poly,gaussian] at ht
  norm_num
  exact ht

theorem affine_high (E : PrimeEstimates) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hω : ∀ k i, 0 < weight (J k).F i) (hd : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0))
    (P : Finset ℕ) (r : ℕ) (l u a b V : ℝ) (closed : Bool)
    (hl : 1/100 ≤ l) (hu : l < u) (hu' : u ≤ 2) (hlen : dl.a*u*(2*r:ℕ) < 2)
    (ha : ∀ t : ℝ, l ≤ t → t ≤ u → |a*t+b| ≤ 1)
    (hv : integral l u a b < V) :
    HighOn J P (fun k i => |poly (window (X (J k)) l u closed)
      (affine (J k) a b) (J k).F i| ^ (2*r)) (gaussian r * V^r) := by
  have hl' : 0 < l := by linarith
  have hs : Short J (fun k => window (X (J k)) l u closed)
      (fun k => affine (J k) a b) (2*r) := by
    apply short_window hw hl (hl'.trans hu) hu' hlen
    intro k p hp
    obtain ⟨ht,ht'⟩ := (mem_filter.mp hp).2
    rw [affine,abs_mul]
    exact mul_le_one₀ (FirstMoment.character _ _) (abs_nonneg _)
      (ha _ (by split at ht <;> linarith) ht')
  apply even_high H hh hw hω P r hs
  have hm := self_windows J E hw hd dl.pos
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
    (hω : ∀ k i, 0 < weight (J k).F i) (hd : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0))
    (P : Finset ℕ) : Bound J P (fun k => diag (J k)) 0.62 := by
  have hm := self_windows J E hw hd dl.pos
  have h₁ := hm.one (1/2) 1 (by norm_num) (by norm_num) (by norm_num) false
  have h₂ := hm.zero (1/2) 1 (by norm_num) (by norm_num) (by norm_num) false
  have ht := ((h₁.sub (h₂.div_const 2)).const_mul 4)
  have hl := ht.eventually (gt_mem_nhds
    (show (4:ℝ)*(1*(1-1/2)-1*log (1/(1/2))/2) < 0.62 by
      rw [show (1:ℝ)/(1/2)=2 by norm_num]; linarith [log_two_bounds.1]))
  intro f _ hf η hη
  filter_upwards [hl] with k hk
  apply le_add_of_le_of_nonneg _ hη.le
  rw [mean,mean,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hb := diag_le D (J k) i
  have hle : |diag (J k) i| ≤ 0.62 := hb.trans (le_of_lt hk)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) hle 3) (hf _ _)) (hω k i).le).trans_eq (by ring)


section
variable (E : PrimeEstimates) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hω : ∀ k i, 0 < weight (J k).F i) (hd : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0))
include E H hh hw hω hd

theorem triangle_left (P : Finset ℕ) :
    HighOn J P (fun k i => |lin (J k) (I1 (X (J k))) 1 (-1/2) i|^6) (15 * 0.0483^3) := by
  have h := affine_high E H hh hw hω hd P 3 (1/2) 1 1 (-1/2) 0.0483 false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt])
    (by intro t hl hu; rw [abs_le]; constructor <;> linarith)
    (by rw [integral,show (1:ℝ)/(1/2) = 2 by norm_num]; linarith [log_two_bounds.2])
  rw [constants.2.1] at h
  exact h

theorem triangle_right (P : Finset ℕ) :
    HighOn J P (fun k i => |lin (J k) (I1 (X (J k))) 0 1 i|^6) (15 * 0.6932^3) := by
  have h := affine_high E H hh hw hω hd P 3 (1/2) 1 0 1 0.6932 false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt])
    (by intro t hl hu; rw [abs_le]; constructor <;> linarith)
    (by rw [integral,show (1:ℝ)/(1/2) = 2 by norm_num]; linarith [log_two_bounds.2])
  rw [constants.2.1] at h
  exact h

theorem separated_left (P : Finset ℕ) :
    HighOn J P (fun k i => |lin (J k) (I0 (X (J k))) 1 0 i|^12) (10395 * 0.125^6) := by
  have h := affine_high E H hh hw hω hd P 6 (1/100) (1/2) 1 0 0.125 true
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt])
    (by intro t hl hu; rw [abs_le]; constructor <;> linarith)
    (by norm_num [integral])
  rw [constants.2.2] at h
  exact h

theorem separated_right (P : Finset ℕ) :
    HighOn J P (fun k i => |lin (J k) (I2 (X (J k))) 0 1 i|^4) (3 * 0.4055^2) := by
  have h := affine_high E H hh hw hω hd P 2 1 (3/2) 0 1 0.4055 false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt])
    (by intro t hl hu; rw [abs_le]; constructor <;> linarith)
    (by rw [integral,show ((3/2):ℝ)/1 = 3/2 by norm_num]; linarith [log_three_halves_bounds.2])
  rw [constants.1] at h
  exact h

theorem lower_shift (P : Finset ℕ) :
    HighOn J P (fun k i => |lin (J k) (I3 (X (J k))) 1 (-1/4) i|^6) (15 * 0.0121^3) := by
  have h := affine_high E H hh hw hω hd P 3 (1/4) (1/2) 1 (-1/4) 0.0121 false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt])
    (by intro t hl hu; rw [abs_le]; constructor <;> linarith)
    (by rw [integral,show ((1/2):ℝ)/(1/4) = 2 by norm_num]; linarith [log_two_bounds.2])
  rw [constants.2.1] at h
  exact h

theorem upper_mass (P : Finset ℕ) :
    HighOn J P (fun k i => |lin (J k) (I4 (X (J k))) 0 1 i|^6) (15 * 0.2877^3) := by
  have h := affine_high E H hh hw hω hd P 3 (3/4) 1 0 1 0.2877 false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt])
    (by intro t hl hu; rw [abs_le]; constructor <;> linarith)
    (by rw [integral,show (1:ℝ)/(3/4) = 4/3 by norm_num]; linarith [log_four_thirds_bounds.2])
  rw [constants.2.1] at h
  exact h

theorem lower_mass (P : Finset ℕ) :
    HighOn J P (fun k i => |lin (J k) (I3 (X (J k))) 0 1 i|^6) (15 * 0.6932^3) := by
  have h := affine_high E H hh hw hω hd P 3 (1/4) (1/2) 0 1 0.6932 false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt])
    (by intro t hl hu; rw [abs_le]; constructor <;> linarith)
    (by rw [integral,show ((1/2):ℝ)/(1/4) = 2 by norm_num]; linarith [log_two_bounds.2])
  rw [constants.2.1] at h
  exact h

theorem upper_shift (P : Finset ℕ) :
    HighOn J P (fun k i => |lin (J k) (I4 (X (J k))) 1 (-3/4) i|^6) (15 * 0.0056^3) := by
  have h := affine_high E H hh hw hω hd P 3 (3/4) 1 1 (-3/4) 0.0056 false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt])
    (by intro t hl hu; rw [abs_le]; constructor <;> linarith)
    (by rw [integral,show (1:ℝ)/(3/4) = 4/3 by norm_num]; linarith [log_four_thirds_bounds.2])
  rw [constants.2.1] at h
  exact h

end

theorem combined (E : PrimeEstimates) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (D : Ramanujan) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hω : ∀ k i, 0 < weight (J k).F i) (hd : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0))
    (P : Finset ℕ) : Bound J P (fun k => semi (J k)) 2.04 := by
  have h₁ := product66 (C := 0.46) hω (triangle_left E H hh hw hω hd P)
    (triangle_right E H hh hw hω hd P) 0.0184 (by norm_num) (by norm_num)
  have h₂ := product124 (C := 0.65) hω (separated_left E H hh hw hω hd P)
    (separated_right E H hh hw hω hd P) 0.5325 (by norm_num) (by norm_num)
  have h₃ := product66 (C := 0.15) hω (lower_shift E H hh hw hω hd P)
    (upper_mass E H hh hw hω hd P) 0.0086 (by norm_num) (by norm_num)
  have h₄ := product66 (C := 0.16) hω (lower_mass E H hh hw hω hd P)
    (upper_shift E H hh hw hω hd P) 1377 (by norm_num) (by norm_num)
  have h₅ := neg_bound (diag_bound E D hw hω hd P)
  have h₆ := add_bound hω h₁ h₅ (by norm_num) (by norm_num)
  have h₇ := add_bound hω h₆ h₂ (by norm_num) (by norm_num)
  have h₈ := add_bound hω h₃ h₄ (by norm_num) (by norm_num)
  have ht := add_bound hω h₇ h₈ (by norm_num) (by norm_num)
  rw [show (0.46:ℝ)+0.62+0.65+(0.15+0.16)=2.04 by norm_num] at ht
  convert ht using 1
  funext k i
  exact decompose hh (J k) i


theorem powers (J : ℕ → Instance) (P : Finset ℕ) (E : PrimeEstimates) (H : Petersson.Inputs)
    (hh : SecondStart.Hecke) (D : Ramanujan) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hω : ∀ k i, 0 < weight (J k).F i)
    (hd : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0)) :
    DetectorPowers J P :=
  ⟨⟨3*(0.91:ℝ)^2,by norm_num,by norm_num,prime_fourth E H hh hw hω hd P⟩,
   ⟨(2.04:ℝ)^3,by norm_num,by norm_num,combined E H hh D hw hω hd P⟩⟩

end QuadraticTwists.Arithmetic.Joint.VaryProjection
