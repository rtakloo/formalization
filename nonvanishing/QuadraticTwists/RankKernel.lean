import QuadraticTwists.RankFirstAFE
import QuadraticTwists.Kernel

/-! # The two differentiated weights in the double Poisson kernel -/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankKernel
open Real MeasureTheory Set Filter Topology Joint.LogTilt.RankProfile
open Petersson (bessel order argument)

def V (J : Instance) (j : ℕ) (x : ℝ) :=
  DiffTrace.weighted J (T J) j 2 x

def F (J : Instance) (j l u v c : ℕ) (p : ℝ × ℝ) : ℂ :=
  if 0 < p.1 ∧ 0 < p.2 then
    ((V J j (u*p.1)*V J l p.2 / √(p.1*p.2) * bessel (order J) (4*π*√(v*p.1*p.2)/c):ℝ):ℂ)
  else 0

def I₀ (J : Instance) (j l : ℕ) (u v : ℝ) :=
  ∫ x in Ioi (0:ℝ), ∫ y in Ioi (0:ℝ),
    V J j (u*x)*V J l y / √(x*y) * bessel (order J) (4*π*√(v*x*y)/J.D.q)

theorem F_nat (J : Instance) (j l u v c m n : ℕ) :
    F J j l u v c (m,n) =
      ((V J j ↑(u*m) * V J l n / (√(m:ℝ) * √(n:ℝ)) * bessel (order J) (argument (v*m) n c) : ℝ):ℂ) := by
  rcases Nat.eq_zero_or_pos m with hm|hm
  · simp [F,hm]
  rcases Nat.eq_zero_or_pos n with hn|hn
  · simp [F,hn]
  unfold F
  dsimp only
  rw [if_pos (And.intro (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)),
    ← Nat.cast_mul u m,Real.sqrt_mul (Nat.cast_nonneg m),
    Petersson.argument,Nat.cast_mul v m]

theorem zero (J : Instance) (j l u v : ℕ) :
    (∫ x : ℝ, ∫ y : ℝ, F J j l u v J.D.q (x,y)) = (I₀ J j l u v:ℂ) := by
  let g := fun x y : ℝ => V J j (u*x)*V J l y / √(x*y) * bessel (order J) (4*π*√(v*x*y)/J.D.q)
  have he (x : ℝ) : (∫ y : ℝ, F J j l u v J.D.q (x,y)) =
      (Ioi (0:ℝ)).indicator (fun x => ((∫ y in Ioi (0:ℝ), g x y:ℝ):ℂ)) x := by
    by_cases h : 0 < x
    · have hf : (fun y : ℝ => F J j l u v J.D.q (x,y)) =
          (Ioi (0:ℝ)).indicator (fun y => (g x y:ℂ)) := by
        funext y
        simp [F,h,g,Set.indicator]
      rw [hf,integral_indicator measurableSet_Ioi,integral_complex_ofReal,indicator_of_mem (show x ∈ Ioi (0:ℝ) from h)]
    · simp [F,h,Set.indicator]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi,integral_complex_ofReal]
  rfl
 
def G (J : Instance) (j l : ℕ) (u v x : ℝ) :=
  V J j (u*x)*(DiffTrace.B J (T J) l (v*x) - V J l (v*x))/x

end QuadraticTwists.Arithmetic.RankKernel
