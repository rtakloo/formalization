import QuadraticTwists.TaperInversion
import QuadraticTwists.TiltLength
import QuadraticTwists.TiltWeight
import QuadraticTwists.TiltCompare
import QuadraticTwists.TiltBounds
import QuadraticTwists.ModelProduct
import QuadraticTwists.BoundaryMass

/-! # The two moment estimates used in the exceptional-set argument

For a fixed positive loss t we take log Y = (log K)^(1−t) and
degree ⌈4 log log K⌉. This permits a small loss (log K)^(2t) in
the tilted moment. Both parameters are uniform in the character. -/
noncomputable section
namespace QuadraticTwists.Typical
open Arithmetic Arithmetic.Sieve Arithmetic.TraceError Real Finset Filter Topology
open scoped ContDiff

theorem model_moment (w : ℝ → ℝ) (hd : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) (hs : ∀ x : ℝ, 1 ≤ x → w x = 0)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : Box, 1 < B.X → B.X ≤ K B.J → ∀ (M : Model (K B.J))
      (Y t R : ℝ) (d : ℕ), 1 ≤ R → 0 < d → 4*R ≤ (d:ℝ) →
      (∑ p ∈ B.support, 1/(p:ℝ)) ≤ R+A →
      (∑ p ∈ B.support \ small B Y, 1/(p:ℝ)) ≤ t*R+2*A →
      M.μ.avg (fun i => (taperedOf B w (M.l i))^2 * (amp d (primeSum B Y (M.l i)))^2) ≤
        C * exp ((3+2*t)*R) := by
  obtain ⟨E,hE,he⟩ := euler_bound hA
  obtain ⟨D,hD,hf⟩ := transfer_for inversion w hd hc hs
  refine ⟨D*E,by positivity,?_⟩
  intro B hx hx' M Y t R d hr hd hd' hp hu
  have ht := hf B hx M.μ M.l (fun i => (amp d (primeSum B Y (M.l i)))^2)
    _ (fun _ => sq_nonneg _) (he B hx' M Y t R d hr hd hd' hp hu)
  rw [mul_assoc D]
  simpa only [mul_comm ((amp d _)^2)] using ht

theorem estimates (J : ℕ → Instance) (P : Finset ℕ)
    (E : PrimeEstimates) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1/3) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (w : ℝ → ℝ) (hd : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hs : ∀ x : ℝ, 1 ≤ x → w x = 0) (hb : ∀ x, |w x| ≤ 1)
    (t : ℝ) (ht : 0 < t) (ht' : t < 1) : UniformBoundsFor J P w a t := by
  obtain ⟨A,K₀,hA,hl⟩ := lengths (reciprocals E) ha ha' ht ht'
  obtain ⟨C,hC,hm⟩ := model_moment w hd hc hs hA
  obtain ⟨K₁,h₁⟩ := compare_prime H hh
  obtain ⟨K₂,h₂⟩ := compare_profile H hh
  refine ⟨A+C+2,by positivity,?_⟩
  filter_upwards [hw.eventually (eventually_ge_atTop K₀),hw.eventually (eventually_ge_atTop K₁),
    hw.eventually (eventually_ge_atTop K₂),hw.eventually (eventually_ge_atTop 2)]
    with k hk hk₁ hk₂ hk'
  let B := box (J k) P a
  let R := log (log (K (J k)))
  let Y := cutoff (K (J k)) t
  let d := depth (K (J k))
  have hx : 1 < B.X := Real.one_lt_rpow (weight_gt _) ha
  obtain ⟨hr,hd,hd',hy,hy',hx',hz,hp,hu⟩ := hl (J k) hk P
  obtain ⟨M⟩ := quadrature (K (J k)) hk'
  refine ⟨fun i => primeSum B Y (eigen (J k).F i),d,hd',?_,?_⟩
  · have hmodel := (prime_variance B hx' M Y).trans hp
    have herr := (abs_le.mp (h₁ B hk₁ Y hy hy' M)).2
    have hr' : 1 ≤ R := hr
    apply le_trans (sub_le_iff_le_add.mp herr)
    apply (add_le_add_left hmodel _).trans
    change 1 + (R+A) ≤ (A+C+2)*R
    nlinarith only [hr',mul_nonneg (add_nonneg hA hC.le) (sub_nonneg.mpr hr'),hC]
  · have hmodel := hm B hx hx' M Y t R d hr hd hd' hp hu
    have herr := (abs_le.mp (h₂ B hk₂ w hb d hd Y hy hx.le hz M)).2
    have hr' : 1 ≤ R := hr
    have hh' : 1 ≤ exp ((3+2*t)*R) := Real.one_le_exp (by positivity)
    apply le_trans (sub_le_iff_le_add.mp herr)
    apply (add_le_add_left hmodel _).trans
    change 1 + C * exp ((3+2*t)*R) ≤ (A+C+2) * exp ((3+2*t)*R)
    nlinarith only [hh',mul_nonneg hA (exp_pos ((3+2*t)*R)).le]

theorem taper_estimates (J : ℕ → Instance) (P : Finset ℕ)
    (E : PrimeEstimates) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1/3) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (j : ℕ) (t : ℝ) (ht : 0 < t) (ht' : t < 1) : UniformBounds J P j a t :=
  estimates J P E H hh ha ha' hw (taper j) (taper_smooth j) (Fourier.taper_compact j)
    (fun x hx => taper_support j x (Or.inr hx)) (fun x => by
      rw [abs_of_nonneg (taper_range j x).1]
      exact (taper_range j x).2) t ht ht'

end QuadraticTwists.Typical
