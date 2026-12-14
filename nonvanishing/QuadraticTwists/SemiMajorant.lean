import QuadraticTwists.PrimeMajorant
import QuadraticTwists.SemiPowers

/-! # Positive majorants for the cubic semiprime moment on short-sum rectangles -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Majorant
open Sieve Transfer TraceError Filter Topology Real Finset Projection PrimeMoment Gaussian

variable {n : ℕ → ℕ} {x y ρ U V : Vector n} {m A B C : ℝ}

def Bound (x y ρ : Vector n) (m : ℝ) (Y : Vector n) (c : ℝ) :=
  Upper x y ρ m (fun k i => |Y k i| ^ 3) (c^3)

theorem product66
    (hu : Upper x y ρ m (fun k i => |U k i|^6) A)
    (hv : Upper x y ρ m (fun k i => |V k i|^6) B)
    (t : ℝ) (ht : 0 < t) (hc : 1/(2*t)*A + t/2*B ≤ C^3) :
    Bound x y ρ m (fun k i => U k i * V k i) C := by
  refine mix_high hu hv (by positivity) (by positivity) hc ?_
  intro k i
  rw [abs_mul,mul_pow]
  field_simp
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (|U k i|^3-t*|V k i|^3)]

theorem product124
    (hu : Upper x y ρ m (fun k i => |U k i|^12) A)
    (hv : Upper x y ρ m (fun k i => |V k i|^4) B)
    (t : ℝ) (ht : 0 < t) (hc : 1/(4*t^3)*A + 3*t/4*B ≤ C^3) :
    Bound x y ρ m (fun k i => U k i * V k i) C := by
  refine mix_high hu hv (by positivity) (by positivity) hc ?_
  intro k i
  rw [abs_mul,mul_pow]
  field_simp
  rw [le_div_iff₀ (by positivity)]
  have h : 0 ≤ (|U k i|^3-t*|V k i|)^2 *
      (|U k i|^6+2*t*|U k i|^3*|V k i|+3*t^2*|V k i|^2) := by positivity
  linarith only [h]

theorem add_bound
    (hu : Bound x y ρ m U A) (hv : Bound x y ρ m V B) (ha : 0 < A) (hb : 0 < B) :
    Bound x y ρ m (fun k i => U k i + V k i) (A+B) := by
  refine mix_high hu hv (a := (A+B)^2/A^2) (b := (A+B)^2/B^2)
    (by positivity) (by positivity) (by apply le_of_eq; field_simp; ring) ?_
  intro k i
  apply (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) 3).trans
  field_simp
  rw [le_div_iff₀ (by positivity)]
  have h : 0 ≤ (B*|U k i|-A*|V k i|)^2 *
      (B*(2*A+B)*|U k i| + A*(A+2*B)*|V k i|) := by positivity
  linarith only [h]

theorem neg_bound (hu : Bound x y ρ m U A) : Bound x y ρ m (fun k i => -U k i) A := by
  simpa only [Bound,abs_neg] using hu

variable {J : ℕ → Instance} {x y ρ : Vector (fun k => (J k).F.d)}

variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

theorem diag_bound (E : PrimeEstimates) (D : Ramanujan)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (h : TransferRows J x y ρ m) (hd : ∀ k, (J k).D = (J 0).D)
    : Bound x y ρ m (fun k => Third.diag (J k)) 0.62 := by
  have hm := self_windows (J 0).D E
  have h₁ := hm.one (1/2) 1 (by norm_num) (by norm_num) (by norm_num) false
  have h₂ := hm.zero (1/2) 1 (by norm_num) (by norm_num) (by norm_num) false
  have ht := ((h₁.sub (h₂.div_const 2)).const_mul 4).comp
    ((tendsto_rpow_atTop (by linarith only [dl.pos,dl.lt,dl.low,dl.high,dl.pad_pos] : 0 < dl.a)).comp hw)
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
  rw [hd k] at hb
  exact pow_le_pow_left₀ (abs_nonneg _) (hb.trans (le_of_lt hk)) 3

section
variable (E : PrimeEstimates) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (h : TransferRows J x y ρ m) (hd : ∀ k, (J k).D = (J 0).D)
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
    (h : TransferRows J x y ρ m) (hd : ∀ k, (J k).D = (J 0).D)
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

end QuadraticTwists.Arithmetic.Joint.Majorant
