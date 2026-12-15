import QuadraticTwists.DiffTraceTaylor
import QuadraticTwists.SimpleZeroShift

/-! # Signed functional equation and the normalized differentiated contour
The analytic continuation, rather than pointwise Gamma at a pole,
is used on the reflected line. Derivatives are identified locally.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankFirst
open MeasureTheory Filter Topology Sieve TraceError DiffTrace MellinBounds
open Joint.LogTilt.RankProfile

/-- Standard completion theorem (Lau §1), with boundedness of each
completion on the fixed vertical strip. Neither a differentiated
formula nor a uniformity condition is part of this input. -/
structure Completion (I : Instance) (i : Fin I.F.d) where
  F : ℂ → ℂ
  entire : AnalyticOnNhd ℂ F Set.univ
  bounded : Functional.strip F
  right : ∀ z : ℂ, 0 < (I.F.halfWeight:ℝ) + z.re → F z = I.completed i z
  symmetry : ∀ z, F z = sign I.F I.D * F (-z)

def Lau : Prop := ∀ I : Instance, ∀ i, Nonempty (Completion I i)

variable (I : Instance)

theorem functional_eq (h : Lau) : I.FE := by
  apply I.strip_of_completion (fun i => (h I i).some.F)
  · exact fun i => (h I i).some.right
  · exact fun i => (h I i).some.symmetry

def value (j : ℕ) (i : Fin I.F.d) :=
  (iteratedDeriv j (I.completed i) 0 / (T I:ℂ)^j).re

theorem value_eq (J : ℕ → Instance) (j k : ℕ) :
    value (J k) j = derivativeStat J j k := by
  funext i
  rw [value,iteratedDeriv_eq_iterate]
  rfl

theorem raw_eq (J : ℕ → Instance) (j k : ℕ) (i : Fin (J k).F.d) :
    Rank.Twists.unscaled J k i j = iteratedDeriv j ((J k).completed i) 0 := by
  rw [iteratedDeriv_eq_iterate]
  rfl

variable {I} {i : Fin I.F.d} (L : Completion I i)

theorem near_zero : L.F =ᶠ[𝓝 0] I.completed i := by
  have hp : (0:ℝ) < I.F.halfWeight := Nat.cast_pos.mpr I.F.weight_pos
  have hc : ContinuousAt (fun z : ℂ => (I.F.halfWeight:ℝ) + z.re) 0 := by fun_prop
  exact (hc.eventually (lt_mem_nhds (by simpa using hp))).mono L.right

def integral (I : Instance) (j : ℕ) (F : ℂ → ℂ) :=
  ∫ t : ℝ, H (T I) j (Functional.s t) * F (Functional.s t)

theorem right_line (j : ℕ) :
    gaussianLine j (numerator (T I) j) 2 L.F = integral I j L.F := by
  unfold gaussianLine integral
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [even_eq (T I) j (line_ne (by norm_num : (2:ℝ) ≠ 0) t)]
  simp only [H,Functional.s,line,Complex.ofReal_ofNat,mul_assoc]

theorem left_line (j : ℕ) (hsgn : sign I.F I.D = (-1:ℂ)^j) :
    gaussianLine j (numerator (T I) j) (-2) L.F = -integral I j L.F := by
  unfold gaussianLine integral
  rw [← integral_neg,← integral_neg_eq_self (fun t : ℝ =>
    evenKernel j (numerator (T I) j) (line (-2) t) *
      (Functional.g (line (-2) t) * L.F (line (-2) t))) volume]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  have he : line (-2) (-t) = -Functional.s t := by simp [line,Functional.s,add_comm]
  rw [even_eq (T I) j (line_ne (by norm_num : (-2:ℝ) ≠ 0) (-t)),← mul_assoc,he,← H,
    reflection,L.symmetry (Functional.s t),hsgn]
  ring

theorem double (j : ℕ) (hsgn : sign I.F I.D = (-1:ℂ)^j) (hs : GaussianShift) :
    2*integral I j L.F = iteratedDeriv j (I.completed i) 0 / (T I:ℂ)^j := by
  have hb : ∃ B : ℝ, ∀ z : ℂ, z.re ∈ Set.uIcc 2 (-2) → ‖L.F z‖ ≤ B := by
    obtain ⟨B,h⟩ := L.bounded
    refine ⟨B,fun z hz => h z ?_⟩
    rw [Set.uIcc_comm,Set.uIcc_of_le (by norm_num : (-2:ℝ) ≤ 2)] at hz
    exact abs_le.mpr hz
  have hu := shifted hs (T I) j (by norm_num : (-2:ℝ) ≠ 0) L.F
    (fun z _ => (L.entire z (Set.mem_univ _)).differentiableAt) hb
  rwa [right_line L,left_line L j hsgn,if_pos (by norm_num : (-2:ℝ) < 0),
    (near_zero L).iteratedDeriv_eq j,sub_neg_eq_add,← two_mul] at hu

end QuadraticTwists.Arithmetic.RankFirst
