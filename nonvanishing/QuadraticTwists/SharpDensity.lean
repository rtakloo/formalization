import QuadraticTwists.LocalMoment
import QuadraticTwists.CenterTest
import QuadraticTwists.ClipLimit
import QuadraticTwists.ClipLeakage

/-! # A size bound in both measures from the sharp mollifier

The unsmoothed argument proves the density constant of Theorem 1.4 at
the smaller threshold (log K)^(-3/2-ε). The conclusion at the threshold
(log K)^(-1/2-ε) additionally needs the typical-size argument. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open TraceError Real Finset Filter Topology Instance Moments

variable (J : ℕ → Instance) {a δ M ε : ℝ}

theorem centered_avg {n : ℕ} (μ : Law n) (f : Fin n → ℝ) (c : ℝ) :
    μ.avg (fun i => f i - c) = μ.avg f - c := by
  simp only [Law.avg,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,μ.total,one_mul]

/-- In each fixed clipped law, both discrepancies tend to zero. -/
theorem clipped_moments (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (T : Transfer.Inputs (fun k => (J k).F)) (D : Transfer.Ramanujan)
    {N : ℕ} (hN : 0 < N) (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a) (ha' : a < (1-2*δ)/3)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) :
    Remainder J (fun k => Transfer.tilted (J k).F N (T.pos k)) (Transfer.places N) a := by
  let P := Transfer.places N
  let μ := fun k => Transfer.tilted (J k).F N (T.pos k)
  have hp := Transfer.places_prime N
  have h2 : LocalSquareMeans J P a := local_second J P E H F hp hd hm ha ha' hw hs hq
  obtain ⟨h₁,h₂⟩ := center_bounds J P ha hd hm H.first.petersson E hp hw hq T.pos h2
  constructor
  · have ht := Transfer.clip_limit J hN T H.hecke D _ h₁
      (center_linear J P H.first H.hecke hp hm ha (by linarith) hw hs hq)
    refine ht.congr' (Eventually.of_forall fun k => ?_)
    change (μ k).avg (fun i => (box (J k) P a).value i - 1) = _
    rw [centered_avg,Box.first_identity _ _ (valid _ _ ha),add_sub_cancel_left]
  · have ht := Transfer.clip_limit J hN T H.hecke D _ h₂
      (center_square J P ha hd hm H.first.petersson E hp hw hq h2)
    refine ht.congr' (Eventually.of_forall fun k => ?_)
    let B := box (J k) P a
    change (μ k).avg (fun i => (B.value i)^2 - expectationTwo B) = B.errorTwo (μ k)
    erw [centered_avg,B.second_identity (μ k) (valid _ _ ha),expectationTwo,add_sub_cancel_left]

/-- The only event-specific estimate needed after the moment calculation
is that the first moment missed by the event tends to zero. -/
theorem threshold_of_leakage (μ : Weights J) (P : Finset ℕ) (b : ℕ → ℝ)
    (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (data : ∀ a : ℝ, 0 < a → a < (1-2*δ)/3 →
      RawEstimates J μ P a ∧
      Tendsto ((family J μ).leakage (event J μ b) (stat J μ P a)) atTop (𝓝 0)) :
    (1-2*δ)/(4+δ) ≤ liminf (fun k =>
      (μ k).mass (Transfer.thresholdSet (J k) (b k))) atTop := by
  obtain ⟨U,hu,hc⟩ := conductor J hm hw hq
  have hp : (family J μ).Profile (event J μ b) 1 1 (1+δ) ((1-2*δ)/3) := by
    intro a ha ha'
    obtain ⟨r,t⟩ := data a ha ha'
    obtain ⟨Q,hQ,hb⟩ := upper_square J μ P ha r hu hc
    rw [one_mul]
    exact ⟨stat J μ P a,Q,mean_limit J μ P ha r,t,hQ,hb⟩
  have hh := (family J μ).single_twist (event J μ b) hd hd' hp
  rw [one_mul] at hh
  have hl := (family J μ).liminf_of_lower _ hh
    (Eventually.of_forall fun k => (total_one J μ k).le)
  unfold Moments.Family.mass Moments.Family.mean at hl
  simpa [Law.mass,Finset.sum_filter,event,Transfer.thresholdSet,Instance.family,mul_ite] using hl

/-- The harmonic version needs no weight comparison or prime eigenvalue bound. -/
theorem harmonic_sharp (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (hω : ∀ k i, 0 < weight (J k).F i)
    (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M) (he : 0 < ε)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) :
    (1-2*δ)/(4+δ) ≤ liminf (fun k =>
      (Transfer.tilted (J k).F 1 (hω k)).mass
        (Transfer.thresholdSet (J k) (log (K (J k))^(-(3/2:ℝ)-ε)))) atTop := by
  refine threshold_of_leakage J _ ∅ _ hd hd' hm hw hq ?_
  intro a ha ha'
  refine ⟨assemble J _ ∅ E (by simp) hd hm ha hw hq ?_,
    sharp_leakage J E H.first.petersson H.hecke ha (by linarith) hd hm he hw hq hω⟩
  exact ⟨linear J ∅ H.first H.hecke (by simp) hω hm ha (by linarith) hw hs hq,
    quadratic_limit J ∅ ha hd hm H.first.petersson E (by simp) hw hq hω
      (sharp_mean_limit J E H F hd hm ha ha' hw hs hq)⟩

/-- The sharp cutoff gives the same density constant simultaneously for
the ordinary fraction and the unnormalized harmonic mass. -/
theorem sharp_density (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (T : Transfer.Inputs (fun k => (J k).F)) (D : Transfer.Ramanujan)
    (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M) (he : 0 < ε)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) :
    Moments.Lower (fun k =>
      let s := Transfer.thresholdSet (J k) (log (K (J k)) ^ (-(3/2:ℝ)-ε))
      min ((s.card:ℝ)/(J k).F.d) (∑ i ∈ s, weight (J k).F i)) ((1-2*δ)/(4+δ)) := by
  let b := fun k => log (K (J k)) ^ (-(3/2:ℝ)-ε)
  apply Transfer.both T (fun k => Transfer.thresholdSet (J k) (b k))
  intro N hN
  refine threshold_of_leakage J _ (Transfer.places N) b hd hd' hm hw hq ?_
  intro a ha ha'
  exact ⟨assemble J _ _ E (Transfer.places_prime N) hd hm ha hw hq
    (clipped_moments J E H F T D hN hd hm ha ha' hw hs hq),
    clip_leakage J E H.first.petersson H.hecke T D hN ha (by linarith) hd hm he hw hq⟩

/-- Specialization with the outside weight comparison given by its
two explicit formulas. Petersson supplies the Gram limit. -/
theorem sharp_density_from_formulas (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (D : Transfer.Ramanujan)
    (hω : ∀ k i, 0 < weight (J k).F i)
    {L : ∀ k, Fin (J k).F.d → ℝ} {A : ℤ → ℝ}
    (heich : Transfer.EichlerSelberg (fun k => (J k).F) A)
    (hsym : Transfer.SymmetricSquare (fun k => (J k).F) L)
    (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M) (he : 0 < ε)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) :
    Moments.Lower (fun k =>
      let s := Transfer.thresholdSet (J k) (log (K (J k)) ^ (-(3/2:ℝ)-ε))
      min ((s.card:ℝ)/(J k).F.d) (∑ i ∈ s, weight (J k).F i)) ((1-2*δ)/(4+δ)) :=
  sharp_density J E H F (Transfer.from_formulas J H.first.petersson hw hω heich hsym)
    D hd hd' hm he hw hs hq

/-- The same quarter holds for subpower conductors, along any compatible
sequence, at the sharp-mollifier threshold. -/
theorem sharp_quarter (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (T : Transfer.Inputs (fun k => (J k).F)) (D : Transfer.Ramanujan)
    (he : 0 < ε)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0)) :
    Moments.Lower (fun k =>
      let s := Transfer.thresholdSet (J k) (log (K (J k)) ^ (-(3/2:ℝ)-ε))
      min ((s.card:ℝ)/(J k).F.d) (∑ i ∈ s, weight (J k).F i)) (1/4) := by
  have ht : Tendsto (fun x : ℝ => (1-2*x)/(4+x)) (𝓝[>] 0) (𝓝 (1/4)) := by
    have hc : ContinuousAt (fun x : ℝ => (1-2*x)/(4+x)) 0 := by fun_prop (disch := norm_num)
    simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Set.Ioi 0)
  apply Moments.lower_of_limit ht
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))] with x hx hx'
  change 0 < x at hx
  refine sharp_density J E H F T D hx.le hx' zero_lt_one he hw hs ?_
  filter_upwards [hq.eventually_lt_const hx] with k hk
  have hj := Real.log_pos (weight_gt (J k))
  have hp := zero_lt_one.trans (weight_gt (J k))
  have hd : (0:ℝ) < (J k).D.q := Nat.cast_pos.mpr (J k).D.positive
  rw [one_mul,← Real.log_le_log_iff hd (by positivity),Real.log_rpow hp]
  exact ((div_lt_iff₀ hj).mp hk).le

/-- The nonzero event in both measures uses no estimate for the size
of the mollifier away from its product with the central value. -/
theorem both_nonzero (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (T : Transfer.Inputs (fun k => (J k).F)) (D : Transfer.Ramanujan)
    (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) :
    Moments.Lower (fun k =>
      let s := univ.filter fun i => (J k).X.central i ≠ 0
      min ((s.card:ℝ)/(J k).F.d) (∑ i ∈ s, weight (J k).F i)) ((1-2*δ)/(4+δ)) := by
  apply Transfer.both T (fun k => univ.filter fun i => (J k).X.central i ≠ 0)
  intro N hN
  have hl := weighted J (fun k => Transfer.tilted (J k).F N (T.pos k)) (Transfer.places N)
    E (Transfer.places_prime N) hd hd' hm hw hq
    (fun _ ha ha' => clipped_moments J E H F T D hN hd hm ha ha' hw hs hq)
  unfold Moments.Family.mass Moments.Family.mean at hl
  simpa [Law.mass,Finset.sum_filter,nonzero,Instance.family,mul_ite] using hl

/-- The paper's stronger size bound, still conditional on the cost
and exceptional-set estimates for the prescribed smooth tapers. -/
theorem density_of_smoothing (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (T : Transfer.Inputs (fun k => (J k).F)) (D : Transfer.Ramanujan)
    (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M) (he : 0 < ε)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (smooth : ∀ N : ℕ, 0 < N → ∀ a : ℝ, 0 < a → a < (1-2*δ)/3 →
      Smoothing J (fun k => Transfer.tilted (J k).F N (T.pos k)) (Transfer.places N) a
        (fun k => log (K (J k)) ^ (-(1/2:ℝ)-ε))) :
    Moments.Lower (fun k =>
      let s := Transfer.thresholdSet (J k) (log (K (J k)) ^ (-(1/2:ℝ)-ε))
      min ((s.card:ℝ)/(J k).F.d) (∑ i ∈ s, weight (J k).F i)) ((1-2*δ)/(4+δ)) :=
  Transfer.density J E T hd hd' hm hw hq he fun N hN =>
    ⟨Transfer.places N,Transfer.places_prime N,fun _ ha ha' =>
      ⟨clipped_moments J E H F T D hN hd hm ha ha' hw hs hq,smooth N hN _ ha ha'⟩⟩

end QuadraticTwists.Arithmetic.Sieve
