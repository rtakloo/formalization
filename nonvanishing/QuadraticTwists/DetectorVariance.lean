import QuadraticTwists.DetectorFactor
import QuadraticTwists.DetectorSymmetry
import QuadraticTwists.DetectorSplit
import QuadraticTwists.DetectorSecond

/-! # The variance in (14.2) from one-dimensional prime moments -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Sieve TraceError Projection Real Filter Topology

structure WindowMoments (D E : Twist) (z : ℝ) : Prop where
  zero : ∀ a b : ℝ, 0 < a → a < b → b ≤ 2 → ∀ l : Bool,
    Tendsto (fun X => wm X D E (window X a b l) 0) atTop (𝓝 (z * log (b/a)))
  one : ∀ a b : ℝ, 0 < a → a < b → b ≤ 2 → ∀ l : Bool,
    Tendsto (fun X => wm X D E (window X a b l) 1) atTop (𝓝 (z * (b-a)))
  two : ∀ a b : ℝ, 0 < a → a < b → b ≤ 2 → ∀ l : Bool,
    Tendsto (fun X => wm X D E (window X a b l) 2) atTop (𝓝 (z * ((b^2-a^2)/2)))

def bilinearValue (a b u v : ℝ) :=
  ((b^2-a^2)/2)*log (v/u) + log (b/a)*((v^2-u^2)/2) +
  log (b/a)*log (v/u) + 2*((b-a)*(v-u)) -
  2*((b-a)*log (v/u)) - 2*(log (b/a)*(v-u))

theorem rect_limit (D E : Twist) {z : ℝ} (h : WindowMoments D E z)
    {a b u v : ℝ} (ha : 0 < a) (hb : a < b) (hb' : b ≤ 2)
    (hu : 0 < u) (hv : u < v) (hv' : v ≤ 2) :
    Tendsto (fun X => rectSum X D E (window X a b false) (window X u v false))
      atTop (𝓝 (z^2 * bilinearValue a b u v)) := by
  have a₀ := h.zero _ _ ha hb hb' false
  have a₁ := h.one _ _ ha hb hb' false
  have a₂ := h.two _ _ ha hb hb' false
  have b₀ := h.zero _ _ hu hv hv' false
  have b₁ := h.one _ _ hu hv hv' false
  have b₂ := h.two _ _ hu hv hv' false
  have hh := (((((a₂.mul b₀).add (a₀.mul b₂)).add (a₀.mul b₀)).add
    ((a₁.mul b₁).const_mul 2)).sub ((a₁.mul b₀).const_mul 2)).sub ((a₀.mul b₁).const_mul 2)
  simp_rw [rectSum_eq]
  convert hh using 2
  unfold bilinearValue
  ring

variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

theorem scalar_limit (J : ℕ → Instance) (D E : Twist)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    {z : ℝ} (hz : z^2 = z) (h : WindowMoments D E z) :
    Tendsto (fun k => scalar (J k) D E) atTop (𝓝 (z * c)) := by
  have hX := (tendsto_rpow_atTop (show 0 < dl.a by linarith only [dl.pos,dl.lt])).comp hw
  have h1 := h.two (1/100) 1 (by norm_num) (by norm_num) (by norm_num) true
  have h2 := h.zero 1 (3/2) (by norm_num) (by norm_num) (by norm_num) false
  have h3 := h.two (1/100) (1/2) (by norm_num) (by norm_num) (by norm_num) true
  have ht := rect_limit D E h (a:=1/2) (b:=1) (u:=1/2) (v:=1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr := rect_limit D E h (a:=1/4) (b:=1/2) (u:=3/4) (v:=1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd := (tri_limit D E).add (ht.div_const 2)
  simp only [I1,sub_add_cancel,zero_add] at hd
  have hs := ((((h1.add h2).add hd).add (h3.mul h2)).add hr).comp hX
  simp only [hz,Function.comp_def] at hs
  simp only [scalar_split,rectLeft_eq,I0,I01,I1,I2,I3,I4]
  convert hs using 2
  unfold c c₃ bilinearValue
  rw [show (1:ℝ)/(1/2)=2 by norm_num,show (1:ℝ)/(3/4)=4/3 by norm_num,
    show (1:ℝ)/2/(1/4)=2 by norm_num,div_one]
  linear_combination -(1/4 - 1/10000)/2 * log (3/2) * hz

/-- In particular, only the univariate window moments are needed for
the joint detector average with an arbitrary fixed Hecke index. -/
theorem gram_of_windows (J : ℕ → Instance) (D E : Twist)
    (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    {z : ℝ} (hz : z^2 = z) (h : WindowMoments D E z) (s : ℕ) (hs : 0 < s) :
    Tendsto (fun k => mean (J k).F (fun i => eigen (J k).F i s *
      (UAt (J k) D i * UAt (J k) E i))) atTop (𝓝 (if s = 1 then z*c else 0)) := by
  have ht := detector_second J (fun _ => D) (fun _ => E) H hh hw s hs
  by_cases he : s = 1
  · simp only [if_pos he] at ht ⊢
    simpa only [sub_add_cancel, zero_add] using ht.add (scalar_limit J D E hw hz h)
  · simpa only [if_neg he, sub_zero] using ht

end QuadraticTwists.Arithmetic.Joint
