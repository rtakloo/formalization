import QuadraticTwists.SharpDensity

/-! # The individual moments used in the two-twist problem

The covariance of different twists and the projection estimates are
separate from the diagonal assertions of Proposition 12.1.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Real Finset Filter Topology TraceError Instance Projection

variable (J : ℕ → Instance) {a : ℝ}

/-- An admissible positive margin for every subpower sequence. -/
theorem subpower_range (ha : a < 1/3)
    (hq : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 ≤ δ ∧ a < (1-2*δ)/3 ∧
      ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ 1*K (J k)^δ := by
  let δ := (1-3*a)/4
  have hd : 0 < δ := by unfold δ; linarith
  refine ⟨δ,hd.le,by unfold δ; linarith,?_⟩
  filter_upwards [hq.eventually_lt_const hd] with k hk
  have hj := Real.log_pos (weight_gt (J k))
  have hp := zero_lt_one.trans (weight_gt (J k))
  have hc : (0:ℝ) < (J k).D.q := Nat.cast_pos.mpr (J k).D.positive
  rw [one_mul,← Real.log_le_log_iff hc (by positivity),Real.log_rpow hp]
  exact ((div_lt_iff₀ hj).mp hk).le

/-- For every fixed finite expansion, both limits with i=j in (12.2)
are obtained for the same test and the same normalized mollifier. -/
theorem polynomial_moments (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (S : Finset ℕ) (hS : ∀ s ∈ S, LocalIndex P s) (c : ℕ → ℝ)
    (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (ha : 0 < a) (ha' : a < 1/3) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0)) :
    let f := fun k i => ∑ s ∈ S, c s * eigen (J k).F i s
    let m := if 1 ∈ S then c 1 else 0
    Tendsto (fun k => mean (J k).F fun i => f k i * (box (J k) P a).value i) atTop (𝓝 m) ∧
    Tendsto (fun k => mean (J k).F fun i => f k i * (box (J k) P a).value i ^ 2)
      atTop (𝓝 (m * (1 + 1/a))) := by
  intro f m
  obtain ⟨δ,hd,hδ,hc⟩ := subpower_range J ha' hq
  refine ⟨polynomial_limit H.first H.hecke P hp S hS c J zero_lt_one ha
    (by linarith) hw hs hc,?_⟩
  have h2 := local_second J P E H F hp hd zero_lt_one ha hδ hw hs hc
  obtain ⟨hsize,hlog⟩ := normalizers J P E hp hd zero_lt_one ha hw hc
  have hmain : Tendsto (fun k => expectationTwo (box (J k) P a)) atTop (𝓝 (1+1/a)) := by
    have ht := (hsize.mul (hq.const_add 1)).add hlog
    rw [add_zero,mul_one,add_comm] at ht
    apply ht.congr
    intro k
    have hk := zero_lt_one.trans (weight_gt (J k))
    have hq' := zero_lt_one.trans_le (conductor_ge (J k).D)
    simp only [expectationTwo,Box.C,box,Real.log_mul hk.ne' hq'.ne',add_div,
      div_self (Real.log_pos (weight_gt _)).ne']
  have ht := (center_square J P ha hd zero_lt_one H.first.petersson E hp hw hc h2 S c hS).add
    ((center_linear J P H.first H.hecke hp zero_lt_one ha (by linarith) hw hs hc S c hS).sub
      (polynomial_limit H.first H.hecke P hp S hS c J zero_lt_one ha (by linarith) hw hs hc)
      |>.mul hmain |>.neg)
  simp only [sub_zero,zero_sub,neg_mul,neg_neg,zero_add] at ht
  refine ht.congr' (Eventually.of_forall fun k => ?_)
  dsimp only [mean]
  rw [← sum_sub_distrib,Finset.sum_mul,← sum_neg_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold f
  ring

theorem projection_remainder (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (T : Transfer.Inputs (fun k => (J k).F)) (D : Transfer.Ramanujan)
    {N : ℕ} (hN : 0 < N) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0)) :
    Remainder J (fun k => Transfer.tilted (J k).F N (T.pos k)) (Transfer.places N) θ := by
  obtain ⟨δ,hd,hδ,hc⟩ := subpower_range J (show θ < 1/3 by norm_num [θ]) hq
  exact clipped_moments J E H F T D hN hd zero_lt_one (by norm_num [θ]) hδ hw hs hc

end QuadraticTwists.Arithmetic.Sieve

namespace QuadraticTwists.Arithmetic.Joint
open Sieve Transfer TraceError Finset Real Filter Topology

/-- Both individual moment calculations have been discharged. Only
the mixed covariance and the projected estimates remain as internal
hypotheses in this reduction of the nonzero event. -/
theorem pair_of_cross_estimates (R : ℕ → Pair) (E : PrimeEstimates)
    (H : SquareTrace.External) (F : Active.Fourier)
    (T : Inputs (fun k => (R k).F)) (D : Ramanujan)
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (hl : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (hr : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (right R k))) atTop (𝓝 0))
    (hc : ∀ j : ℕ, 0 < j →
      let μ := fun k => tilted (R k).F j (T.pos k)
      Cov R μ (LeftV R (places j)) (RightV R (places j)) 1 ∧ ProjectedEstimates R μ (places j)) :
    Moments.Lower (fun k => min (((R k).simultaneous.card:ℝ)/(R k).F.d)
      (∑ i ∈ (R k).simultaneous, weight (R k).F i)) (1 / 10^16) := by
  apply pair_density R E T hw hl hr
  intro j hj
  exact ⟨places j,places_prime j,
    projection_remainder (left R) E H F T D hj hw (Eventually.of_forall fun k => (R k).admissible₁) hl,
    projection_remainder (right R) E H F T D hj hw (Eventually.of_forall fun k => (R k).admissible₂) hr,
    (hc j hj).1,(hc j hj).2⟩

end QuadraticTwists.Arithmetic.Joint
