import HilbertHarmonicSharpWitness

/-! §28, lines 6655–6672. Work at half the threshold parameter with the
same sharp ideal observable as in the two moment estimates. The boundary
strip constant is independent of the width. The two amplified bounds and
the weight from which they hold may depend on the chosen smoothing. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real Filter Topology
open scoped Classical
set_option maxHeartbeats 1400000
variable {F ι : Type} [Field F] [NumberField F]
local notation "I" => Ideal (𝓞 F)

theorem sharp_harmonic_growth (T : Finset (Ideal (𝓞 F))) (hT : ∀ p ∈ T, p ≠ ⊥ ∧ p.IsPrime)
    {κ A δ M θ : ℝ} (hk : 0 < excludedResidue T κ) (ht : 0 < θ)
    (hd : 0 < δ) (hd' : δ ≤ 1) (ha : 0 ≤ A)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ A * Y ^ (1 - δ))
    (hp : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    {K : ℕ → ℝ} (hK : Tendsto K atTop atTop) :
    ∀ᶠ n in atTop, (excludedResidue T κ * θ / 2) * (√(log (K n)))^2 ≤
      idealHarmonic (T : Set I) (K n^θ) := by
  let k := excludedResidue T κ
  let V := (2:ℝ)^T.card * (A + |κ|)
  let C := exp (14 * (max M (log 2) + T.card + 1)) * (|k| + V + V / δ)
  have hc : 0 < k*θ/2 := by unfold k; positivity
  filter_upwards [hK.eventually (eventually_gt_atTop 1),
    (tendsto_log_atTop.comp hK).eventually (eventually_ge_atTop (C/(k*θ/2)))] with n hn hu
  have hb : C ≤ log (K n) * (k*θ/2) := (div_le_iff₀ hc).mp hu
  have hm : |idealHarmonic (T : Set I) (K n^θ) - k*log (K n^θ)| ≤ C :=
    harmonic_estimate T hT hd hd' ha count hp _ (one_lt_rpow hn ht).le
  rw [log_rpow (zero_lt_one.trans hn)] at hm
  rw [sq_sqrt (log_nonneg hn.le)]
  change k*θ/2 * log (K n) ≤ _
  linarith only [hb,(abs_le.mp hm).1]

theorem sharp_discard_estimates {s : ℕ → Finset ι} {w : ℕ → ι → ℝ}
    {hit : ℕ → ι → Prop} [∀ k, DecidablePred (hit k)] {θ B mass : ℝ}
    (G : Density.Estimates s w hit θ B)
    (hm : Tendsto (fun n => ∑ i ∈ s n, w n i) atTop (𝓝 mass)) :
    Tendsto (fun n => ∑ i ∈ s n, w n i * (if hit n i then 0 else |G.x n i|)) atTop (𝓝 0) := by
  let c := 2*mass + 2*B*(1+θ)/θ
  have hl : c < |c| + 1 := by linarith [le_abs_self c]
  have bound := ((hm.const_mul 2).add G.second).eventually_lt_const hl
  suffices H : Nonempty (Density.Typical s w G.x hit) from H.some.discard G.nonneg
  refine ⟨⟨|c|+1,by positivity,?_,?_⟩⟩
  · filter_upwards [bound] with n hn
    simpa only [mul_add,sum_add_distrib,← mul_sum,mul_comm _ (2:ℝ)] using hn.le
  intro η hη
  obtain ⟨y,p,q,hd,hp,hq,hg⟩ := G.smooth η hη
  refine ⟨y,fun n => Density.exceptional (s n) (p n) (q n),hd,
    Density.exceptional_vanish G.nonneg hp hq,?_⟩
  filter_upwards [hg] with n hn
  intro i hi miss good
  exact hn i hi miss (le_of_not_gt fun h => good (mem_filter.mpr ⟨hi,Or.inl h⟩))
    (le_of_not_gt fun h => good (mem_filter.mpr ⟨hi,Or.inr h⟩))

def sharpPrimeSum (S : Set I) (K θ : ℝ) (a : I → ℝ) :=
  ∑ q ∈ below S (K^θ) (K^(1/(log (log K))^4:ℝ)), 1/√(normP q)*a q.val

def sharpSmoothValue (S : Set I) (K θ : ℝ) (g : ℝ → ℝ) (a : I → ℝ) :=
  idealMollifier (fun d => g (log (Squarefree.index (normP (S:=S) (X:=K^θ)) d) / log (K^θ))) a

theorem sharp_incomplete_small (T : Finset (Ideal (𝓞 F))) (hT : ∀ p ∈ T, p ≠ ⊥ ∧ p.IsPrime)
    {κ A δ M θ B mass D : ℝ} (hk : 0 < excludedResidue T κ) (ht : 0 < θ)
    (hd : 0 < δ) (hd' : δ ≤ 1) (ha : 0 ≤ A) (hD : 0 ≤ D)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ A * Y ^ (1 - δ))
    (hp : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    {K h : ℕ → ℝ} (hK : Tendsto K atTop atTop) (hh : Tendsto h atTop atTop)
    (s : ℕ → Finset ι) (w L : ℕ → ι → ℝ) (f : ℕ → ι → I → ℝ)
    (hw : ∀ n, ∀ i ∈ s n, 0 ≤ w n i)
    (hm : Tendsto (fun n => ∑ i ∈ s n, w n i) atTop (𝓝 mass)) :
    let S : Set I := T
    let R := fun n => log (log (K n))
    let J := fun n => ⌈(R n)^2⌉₊
    let H := fun n => idealHarmonic S (K n^θ)
    let x := fun n => sharpObservable T (K n) θ (f n) (L n)
    let P := fun n i => sharpPrimeSum S (K n) θ (f n i)
    Tendsto (fun n => ∑ i ∈ s n, w n i * x n i) atTop (𝓝 B) →
    Tendsto (fun n => ∑ i ∈ s n, w n i * x n i ^ 2) atTop (𝓝 (2*B*(1+θ)/θ)) →
    (∀ r : ℝ, 0 < r → r < 1/2 → ∃ (g : ℝ → ℝ) (e : ℕ → ℝ) (C₁ C₂ : ℝ),
      let m := fun n i => sharpSmoothValue S (K n) θ g (f n i)
      Tendsto e atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, ∑ i ∈ s n, w n i * (x n i - m n i*L n i/H n)^2 ≤ D*r + e n) ∧
      (∀ᶠ n in atTop, ∑ i ∈ s n, w n i * P n i^2 ≤ C₁ * R n) ∧
      (∀ᶠ n in atTop, ∑ i ∈ s n, w n i *
        (m n i * QuadraticTwists.Typical.amp (J n) (P n i))^2 ≤ C₂ * (log (K n))^3 * (R n)^8)) →
    Tendsto (fun n => ∑ i ∈ s n, w n i *
      (if centralThreshold (K n) (h n/2) < |L n i| then 0 else |x n i|)) atTop (𝓝 0) := by
  intro S R J H x P h1 h2 smooth
  let t := fun n => √(log (K n))
  let z := fun n => √(R n)
  let M₀ := fun n i => idealMollifier (Squarefree.cut (normP (S:=S) (X:=K n^θ)) (K n^θ)) (f n i)
  have hl := tendsto_log_atTop.comp hK
  have hr : Tendsto R atTop atTop := tendsto_log_atTop.comp hl
  have hz : Tendsto z atTop atTop := by
    unfold z
    simp_rw [sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp hr
  have ht' : ∀ᶠ n in atTop, 0 < t n :=
    (hl.eventually (eventually_gt_atTop 0)).mono fun _ hn => sqrt_pos.mpr hn
  have hj : ∀ᶠ n in atTop, z n ^ 4 ≤ (J n : ℝ) := by
    filter_upwards [hr.eventually (eventually_ge_atTop 0)] with n hn
    unfold z J
    rw [show (4:ℕ) = 2*2 by norm_num,pow_mul,sq_sqrt hn]
    exact Nat.le_ceil _
  suffices G : Nonempty (Density.Raw s w M₀ L t z (fun n => h n/2) H J θ B) from
    sharp_discard_estimates G.some.estimates hm
  refine ⟨⟨excludedResidue T κ*θ/2,by positivity,
    sharp_harmonic_growth T hT hk ht hd hd' ha count hp hK,ht',hz,Density.half_growth hh,hj,
    hw,h1,h2,?_⟩⟩
  intro η hη
  let r := min (1/4:ℝ) (η^2/(2*(D+1)))
  have rp : 0 < r := by unfold r; positivity
  have ru : r < 1/2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hb : D*r ≤ η^2/2 := by
    have hv := (le_div_iff₀ (by positivity : 0 < 2*(D+1))).mp
      (show r ≤ η^2/(2*(D+1)) from min_le_right _ _)
    linarith
  obtain ⟨g,e,C₁,C₂,he,hdiff,hs,ham⟩ := smooth r rp ru
  refine ⟨fun n i => sharpSmoothValue S (K n) θ g (f n i),P,C₁,C₂,?_,?_,?_⟩
  · filter_upwards [hdiff,he.eventually_lt_const (show 0 < η^2/2 by positivity)] with n hn hu
    exact hn.trans (by linarith)
  · filter_upwards [hs,hr.eventually (eventually_ge_atTop 0)] with n hn hu
    unfold z
    rwa [sq_sqrt hu]
  filter_upwards [ham,hr.eventually (eventually_ge_atTop 0),
    hl.eventually (eventually_ge_atTop 0)] with n hn hu hv
  have ht6 : t n^6 = log (K n)^3 := by
    unfold t
    rw [show (6:ℕ) = 2*3 by norm_num,pow_mul,sq_sqrt (show 0 ≤ log (K n) from hv)]
  have hz16 : z n^16 = R n^8 := by
    unfold z
    rw [show (16:ℕ) = 2*8 by norm_num,pow_mul,sq_sqrt hu]
  rwa [ht6,hz16]

end QuadraticTwists.Hilbert.Hecke
