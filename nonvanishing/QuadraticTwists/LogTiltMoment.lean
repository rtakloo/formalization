import QuadraticTwists.LogTiltLength

/-! # Second moments at the Gaussian cutoff, before normalization by the box mass -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve TraceError ShortGaussian Real Filter Topology Finset Typical

def sumAt (I : Instance) (P : Finset ℕ) (a : ℝ) (i : Fin I.F.d) :=
  primeSum (box I P a) (Y (K I)) (eigen I.F i)

def tiltedAt (I : Instance) (P : Finset ℕ) (a : ℝ) (j : ℕ) (i : Fin I.F.d) :=
  tapered (box I P a) j (eigen I.F i) * amp (degree (K I)) (sumAt I P a i)

variable (J : ℕ → Instance) (P : Finset ℕ) {a : ℝ}
    (E : PrimeEstimates) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (ha : 0 < a) (ha' : a < 1/3) (hw : Tendsto (fun k => K (J k)) atTop atTop)
include E H hh ha ha' hw

theorem prime_second :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, mean (J k).F (fun i => sumAt (J k) P a i ^ 2) ≤
      C * B (K (J k)) := by
  obtain ⟨A,hA,hb⟩ := reciprocal_bounds E
  obtain ⟨K₀,ht⟩ := compare_prime H hh
  refine ⟨A+2,by positivity,?_⟩
  filter_upwards [hw.eventually (lengths ha ha'),hw.eventually (eventually_ge_atTop K₀)]
    with k hk hk'
  obtain ⟨hk,hR,hy,hyx,hy2,_⟩ := hk
  let I := J k
  let Q := box I P a
  have hx : Q.X ≤ K I := rpow_le_self_of_one_le (weight_gt _).le (by linarith)
  obtain ⟨M⟩ := quadrature (K I) hk
  have hp := (hb Q hk hy (hyx.trans hx) hx).1
  have hmodel := (prime_variance Q hx M (Y (K I))).trans hp
  have herr := (abs_le.mp (ht Q hk' _ hy hy2 M)).2
  refine (sub_le_iff_le_add.mp herr).trans ((add_le_add le_rfl hmodel).trans ?_)
  change 1 + (B (K I)+A) ≤ (A+2)*B (K I)
  change 2 ≤ B (K I) at hR
  nlinarith

theorem taper_second (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      mean (J k).F (fun i => tiltedAt (J k) P a j i ^ 2) ≤
        C * exp (3*B (K (J k))+2*root (K (J k))) := by
  obtain ⟨A,hA,hb⟩ := reciprocal_bounds E
  obtain ⟨C,hC,hm⟩ := model_moment (taper j) (taper_smooth j) (Fourier.taper_compact j)
    (fun x hx => taper_support j x (Or.inr hx)) hA
  obtain ⟨K₀,ht⟩ := compare_profile H hh
  refine ⟨1+C,by positivity,?_⟩
  filter_upwards [hw.eventually (lengths ha ha'),hw.eventually (eventually_ge_atTop K₀)]
    with k hk hk'
  obtain ⟨hk,hR,hy,hyx,_,hlen⟩ := hk
  let I := J k
  let Q := box I P a
  let R := B (K I)
  let t := root (K I) / R
  have hr : 2 ≤ R := hR
  have he : t * R = root (K I) := div_mul_cancel₀ _ (by linarith)
  have hx : Q.X ≤ K I := rpow_le_self_of_one_le (weight_gt _).le (by linarith)
  have hx' : 1 < Q.X := one_lt_rpow (weight_gt _) ha
  obtain ⟨M⟩ := quadrature (K I) hk
  obtain ⟨hp,hu⟩ := hb Q hk hy (hyx.trans hx) hx
  obtain ⟨hd,_,hd',_⟩ := degree_bounds (K I) hR
  have hm' := hm Q hx' hx M (Y (K I)) t R _ (by linarith) hd hd' hp (by rw [he]; exact hu)
  rw [show (3+2*t)*R = 3*R + 2*root (K I) by rw [add_mul,mul_assoc,he]] at hm'
  have hw' (x : ℝ) : |taper j x| ≤ 1 := by
    rw [abs_of_nonneg (taper_range j x).1]
    exact (taper_range j x).2
  have herr := (abs_le.mp (ht Q hk' _ hw' _ hd _ hy hx'.le hlen M)).2
  simp only [tiltedAt,sumAt,mul_pow,tapered]
  refine (sub_le_iff_le_add.mp herr).trans ((add_le_add le_rfl hm').trans ?_)
  rw [add_mul,one_mul]
  exact add_le_add (Real.one_le_exp (by
    have : 0 ≤ root (K I) := Real.rpow_nonneg (by unfold R at hr; linarith) _
    change 0 ≤ 3*R+2*root (K I)
    linarith)) le_rfl

end QuadraticTwists.Arithmetic.Joint.LogTilt
