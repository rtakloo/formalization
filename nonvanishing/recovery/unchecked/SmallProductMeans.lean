import QuadraticTwists.SmallProductError
import QuadraticTwists.SmallProductSiegel
import QuadraticTwists.ListCrossSharp
import QuadraticTwists.MixedCenter

/-! # Theorem 20.3. Sharp mixed means for any fixed test primes

The test set need neither contain nor avoid the conductor primes.
Use the small primitive product only for the constant Hecke mode. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.SmallProduct
open Filter Topology MeasureTheory Real TraceError Squarefree MixedTransport CrossPad
open QuadraticTwists.Exceptions DirichletCharacter Finset
open scoped ContDiff

variable (R : ℕ → Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (H : SquareTrace.External) (F : QuadraticTwists.Active.Fourier)
    (E : PrimeEstimates) (ho : OrderedAtOne) {C : ℝ} (hH : Ratio.Hadamard C)
    (hs : Siegel) (D : Transfer.Ramanujan) (hω : ∀ k i, 0 < weight (R k).F i)
    {A a : ℝ} (hA : 0 < A) (ha : 0 < a) (ha' : a < 1/3)
    (hk : Tendsto (fun k => K (left (R k))) atTop atTop)
    (hi : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (left (R k)))) atTop (𝓝 0))
    (hj : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (left (R k)))) atTop (𝓝 0))
    (si : ∀ᶠ k in atTop, sign (R k).F (R k).D₁ = 1)
    (sj : ∀ᶠ k in atTop, sign (R k).F (R k).D₂ = 1)
    (hq : ∀ᶠ k in atTop, ((analyticPair (R k) P hp).ψ.conductor:ℝ) ≤ (log (K (left (R k))))^A)

include hp H F E ho hH hs hA ha ha' hk hi hj hq

theorem smooth_mode {h : ℝ → ℝ} (hsm : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hsup : ∀ u, 1 ≤ u → h u = 0) (hb : ∀ u, |h u| ≤ 1)
    {r : ℕ} (hr : LocalIndex P r) :
    Tendsto (fun k => mean (R k).F (fun i => eigen (R k).F i r * CrossPad.value (R k) P a h i))
      atTop (𝓝 (if r = 1 then (∫ y in Set.Ioc (0:ℝ) 1, h y : ℝ)^2 else 0)) := by
  have hb' (J : Instance) := smooth_box (box J P a)
    (show 1 < K J ^ a from one_lt_rpow (weight_gt J) ha) hsup hb
  by_cases hr' : r = 1
  · subst r
    rw [if_pos rfl]
    have hl := moving_local_remainder R P hp hr H.poisson H.first H.hecke F ha ha' hk hi hj
      _ _ (fun k => hb' (Joint.first (R k))) (fun k => hb' (Joint.second (R k)))
    have hδ : (0:ℝ) < 1/4 := by norm_num
    have hi' := subpower (fun k => Nat.cast_pos.mpr (R k).D₁.positive)
      (fun k => weight_gt (left (R k))) hi hδ
    have hj' := subpower (fun k => Nat.cast_pos.mpr (R k).D₂.positive)
      (fun k => weight_gt (left (R k))) hj hδ
    have hz := no_exception R P hp hs hA ha hk hq
    have he := twist_main_limit (fun k => Joint.first (R k)) (fun k => Joint.second (R k))
      (fun _ => rfl) P hp E hH hδ.le (by norm_num) zero_lt_one ha hk
      (by simpa only [one_mul] using hi') (by simpa only [one_mul] using hj') hk
      (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun k => (R k).distinct)
      hz hsm hc hsup 1
    rw [one_mul] at he
    have hm := (Complex.continuous_re.tendsto _).comp he
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hm
    have hm' : Tendsto (fun k => CrossPad.main (R k) P a h) atTop
        (𝓝 ((∫ y in Set.Ioc (0:ℝ) 1, h y : ℝ)^2)) := by
      apply hm.congr
      intro k
      exact (congrArg Complex.re (main_eq (R k) P hp ho ha hsup)).trans (Complex.ofReal_re _)
    simpa only [if_true,CrossPad.main,sub_add_cancel,zero_add,CrossPad.value] using hl.add hm'
  · rw [if_neg hr']
    exact moving_nonconstant R P hp hr H.poisson H.first H.hecke F ha ha' hk hi hj
      _ _ (fun k => hb' (Joint.first (R k))) (fun k => hb' (Joint.second (R k))) hr'

include D hω si sj

/-- All individual Hecke tests supported on the prescribed finite set. -/
theorem mixed : MixedMeans R P a := by
  intro r hr
  let δ := (1-3*a)/4
  have hd : 0 < δ := by unfold δ; linarith
  have ha3 : a < (1-2*δ)/3 := by unfold δ; linarith
  have hi' : ∀ᶠ k in atTop, ((R k).D₁.q:ℝ) ≤ 1*K (left (R k))^δ := by
    simp only [one_mul]
    exact subpower (fun k => Nat.cast_pos.mpr (R k).D₁.positive)
      (fun k => weight_gt (left (R k))) hi hd
  have hj' : ∀ᶠ k in atTop, ((R k).D₂.q:ℝ) ≤ 1*K (left (R k))^δ := by
    simp only [one_mul]
    exact subpower (fun k => Nat.cast_pos.mpr (R k).D₂.positive)
      (fun k => weight_gt (left (R k))) hj hd
  let J := fun k => Joint.first (R k)
  let L := fun k => Joint.second (R k)
  obtain ⟨X,hx⟩ := sharp_size J P E H F hp hd.le zero_lt_one ha ha3 hk si hi'
  obtain ⟨Y,hy⟩ := sharp_size L P E H F hp hd.le zero_lt_one ha ha3 hk sj hj'
  obtain ⟨B,_,hb⟩ := taper_cost_raw J P E H F hp hd.le zero_lt_one ha ha3 hk si hi'
  obtain ⟨U,_,hu⟩ := taper_cost_raw L P E H F hp hd.le zero_lt_one ha ha3 hk sj hj'
  let b := fun j : ℕ => B / ((j:ℝ)+1)
  let u := fun j : ℕ => U / ((j:ℝ)+1)
  have ht' : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun j : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hb' : Tendsto b atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht'
  have hu' : Tendsto u atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht'
  let Z := (r:ℝ)^2
  have he := ((((hb'.mul_const Y).sqrt.const_mul Z).add
    ((hu'.const_mul X).sqrt.const_mul Z)).add ((hb'.mul hu').sqrt.const_mul Z))
  simp only [zero_mul,mul_zero,Real.sqrt_zero,add_zero] at he
  have hl (j : ℕ) := smooth_mode R P hp H F E ho hH hs hA ha ha' hk hi hj hq
    (taper_smooth j) (Typical.Fourier.taper_compact j)
    (fun x h => taper_support j x (.inr h))
    (fun u => by rw [abs_of_nonneg (taper_range j u).1]; exact (taper_range j u).2) hr
  refine approx_limit he ?_ hl ?_
  · by_cases hr' : r = 1
    · simpa only [if_pos hr',one_pow] using integral_taper.pow 2
    · simp only [if_neg hr']
      exact tendsto_const_nhds
  intro j
  filter_upwards [hx,hy,hb j,hu j] with k hx' hy' hb₀ hu₀
  have hx₀ (I : Instance) : 1 < (box I P a).X := one_lt_rpow (weight_gt I) ha
  simp only [CrossPad.value,profile_taper _ (hx₀ _) j]
  exact CrossPad.compare (R k).F (hω k) (fun i => eigen (R k).F i r)
    (box (J k) P a).value (box (L k) P a).value
    (fun i => central (J k) i * (box (J k) P a).smooth j i)
    (fun i => central (L k) i * (box (L k) P a).smooth j i)
    (fun i => Transfer.eigen_bound H.hecke D _ i r hr.1) (sq_nonneg _) hx' hy' hb₀ hu₀

end QuadraticTwists.Arithmetic.Sieve.SmallProduct
