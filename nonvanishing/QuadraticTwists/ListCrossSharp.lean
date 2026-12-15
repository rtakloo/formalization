import QuadraticTwists.CenterTest
import QuadraticTwists.ListCrossUniform
import QuadraticTwists.TaperCost
import QuadraticTwists.TaperFourier
import QuadraticTwists.ObservableBound

/-! Approximation of the sharp mixed moment by compact smooth profiles. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.CrossPad
open Filter Topology Finset Real MeasureTheory TraceError

theorem weighted_cs (F : Population) (hp : ∀ i, 0 < weight F i) (g x y : Fin F.d → ℝ)
    {B X Y : ℝ} (hg : ∀ i, |g i| ≤ B) (hb : 0 ≤ B)
    (hx : mean F (fun i => x i ^ 2) ≤ X) (hy : mean F (fun i => y i ^ 2) ≤ Y) :
    |mean F (fun i => g i * (x i*y i))| ≤ B * √(X*Y) := by
  let v := fun f : Fin F.d → ℝ => fun i => √(weight F i) * |f i|
  have e (f) : (∑ i, v f i ^ 2) = mean F (fun i => f i ^ 2) := by
    exact sum_congr rfl fun i _ => by simp [v,mul_pow,sq_sqrt (hp i).le]
  have hc := sum_mul_sq_le_sq_mul_sq univ (v x) (v y)
  rw [e,e] at hc
  have h0 (f : Fin F.d → ℝ) : 0 ≤ mean F (fun i => f i ^ 2) :=
    sum_nonneg fun i _ => mul_nonneg (hp i).le (sq_nonneg _)
  have hs := le_sqrt_of_sq_le (hc.trans (mul_le_mul hx hy (h0 y) ((h0 x).trans hx)))
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hs hb))
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_pos (hp i),abs_mul,abs_mul]
  have he : v x i * v y i = weight F i * (|x i| * |y i|) := by
    unfold v
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (hp i).le]
  rw [he,mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hg i) (by positivity)) (hp i).le

theorem profile_taper (B : Box) (hx : 1 < B.X) (j : ℕ) (i : Fin B.J.F.d) :
    B.profileValue (smooth B (taper j)) i = central B.J i * B.smooth j i := by
  have he : smooth B (taper j) = Typical.profile B j := by
    funext m
    simp only [smooth, HarmonicBox.ix_cast, Typical.profile, Typical.profileOf,Squarefree.cut]
    split
    · simp
    · rename_i h
      rw [taper_support j _ (.inr ((one_le_div (log_pos hx)).mpr
        (log_le_log (zero_lt_one.trans hx) (le_of_not_ge h)))),zero_mul]
  rw [he,Box.profileValue_eq]
  rfl

theorem integral_taper :
    Tendsto (fun j : ℕ => ∫ y in Set.Ioc (0:ℝ) 1, taper j y) atTop (𝓝 1) := by
  have ht : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun j : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hl := (tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
  · intro j
    let u := 1-1/((j:ℝ)+1)
    have hu : 0 ≤ u := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by simp))
    have hu' : u ≤ 1 := sub_le_self _ (by positivity)
    have hi := (taper_smooth j).continuous.integrableOn_Icc (μ := volume) (a := (0:ℝ)) (b := 1)
    have he : (∫ y in Set.Ioc (0:ℝ) u, taper j y) = u := by
      have e := setIntegral_congr_fun (μ := volume) measurableSet_Ioc
        (show Set.EqOn (taper j) (fun _ => (1:ℝ)) (Set.Ioc 0 u) from
          fun y hy => taper_one j y hy.1.le hy.2)
      rw [e]
      simp [Real.volume_Ioc,hu]
    change u ≤ _
    exact he.ge.trans (setIntegral_mono_set (hi.mono_set Set.Ioc_subset_Icc_self)
      (Eventually.of_forall fun x => (taper_range j x).1)
      (Filter.Eventually.of_forall fun _ hx => ⟨hx.1,hx.2.trans hu'⟩))
  · intro j
    have hi := (taper_smooth j).continuous.integrableOn_Icc (μ := volume) (a := (0:ℝ)) (b := 1)
    have he := setIntegral_mono_on (hi.mono_set Set.Ioc_subset_Icc_self)
      ((integrableOn_const (C := (1:ℝ))).mpr (Or.inr measure_Ioc_lt_top)) measurableSet_Ioc
      (fun x _ => (taper_range j x).2)
    simpa [Real.volume_Ioc] using he


theorem compare (F : Population) (hp : ∀ i, 0 < weight F i)
    (g x y u v : Fin F.d → ℝ) {B X Y D E : ℝ} (hg : ∀ i, |g i| ≤ B) (hb : 0 ≤ B)
    (hx : mean F (fun i => x i ^ 2) ≤ X) (hy : mean F (fun i => y i ^ 2) ≤ Y)
    (hd : mean F (fun i => (x i - u i)^2) ≤ D)
    (he : mean F (fun i => (y i - v i)^2) ≤ E) :
    |mean F (fun i => g i * (x i*y i)) - mean F (fun i => g i * (u i*v i))| ≤
      B * √(D*Y) + B * √(X*E) + B * √(D*E) := by
  have h₁ := weighted_cs F hp g (fun i => x i - u i) y hg hb hd hy
  have h₂ := weighted_cs F hp g x (fun i => y i - v i) hg hb hx he
  have h₃ := weighted_cs F hp g (fun i => x i - u i) (fun i => y i - v i) hg hb hd he
  refine le_trans ?_ (add_le_add (add_le_add h₁ h₂) h₃)
  refine le_trans ?_ ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
  apply le_of_eq
  congr 1
  unfold mean
  rw [← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem approx_limit {x : ℕ → ℝ} {y : ℕ → ℕ → ℝ} {u e : ℕ → ℝ} {c : ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hu : Tendsto u atTop (𝓝 c))
    (hy : ∀ j, Tendsto (y j) atTop (𝓝 (u j)))
    (h : ∀ j, ∀ᶠ k in atTop, |x k - y j k| ≤ e j) :
    Tendsto x atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/3 := by linarith
  obtain ⟨j,hj,hj'⟩ := ((he.eventually_lt_const hp).and (Metric.tendsto_nhds.mp hu _ hp)).exists
  filter_upwards [h j,Metric.tendsto_nhds.mp (hy j) _ hp] with k hk hk'
  rw [← Real.dist_eq] at hk
  linarith [dist_triangle (x k) (y j k) c,dist_triangle (y j k) (u j) c]

theorem sharp_size (J : ℕ → Instance) (P : Finset ℕ) (E : PrimeEstimates)
    (H : SquareTrace.External) (F : Active.Fourier) (hp : ∀ p ∈ P, Nat.Prime p)
    {δ M a : ℝ} (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a) (ha' : a < (1-2*δ)/3)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) :
    ∃ X : ℝ, ∀ᶠ k in atTop, mean (J k).F (fun i => ((box (J k) P a).value i)^2) ≤ X := by
  obtain ⟨C,_,hc⟩ := expectationTwo_bound J P ha hd hm E hp hw hq
  have hp₁ : LocalIndex P 1 :=
    ⟨one_pos,fun p h h' => (h.ne_one (Nat.eq_one_of_dvd_one h')).elim⟩
  have h₂ := local_second J P E H F hp hd hm ha ha' hw hs hq 1 hp₁
  simp only [eigen_one,if_pos rfl,one_mul] at h₂
  refine ⟨C+1,?_⟩
  filter_upwards [hc,h₂.eventually (ge_mem_nhds zero_lt_one)] with k h₁ h₃
  exact (sub_le_iff_le_add'.mp h₃).trans (add_le_add_right h₁.2 _)


open QuadraticTwists.Exceptions DirichletCharacter

theorem sharp_mode (R : ℕ → Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (H : SquareTrace.External) (F : QuadraticTwists.Active.Fourier)
    (E : PrimeEstimates) (ho : OrderedAtOne) {C : ℝ} (hH : Ratio.Hadamard C)
    (D : Transfer.Ramanujan) (hω : ∀ k i, 0 < weight (R k).F i)
    {δ M a : ℝ} (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a) (ha' : a < (1-2*δ)/4)
    (hk : Tendsto (fun k => K (left (R k))) atTop atTop)
    (hi : ∀ᶠ k in atTop, ((R k).D₁.q:ℝ) ≤ M*K (left (R k))^δ)
    (hj : ∀ᶠ k in atTop, ((R k).D₂.q:ℝ) ≤ M*K (left (R k))^δ)
    (si : ∀ᶠ k in atTop, sign (R k).F (R k).D₁ = 1)
    (sj : ∀ᶠ k in atTop, sign (R k).F (R k).D₂ = 1)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (htK : ∀ᶠ k in atTop, t k ≤ K (left (R k)))
    (hz : ∀ᶠ k in atTop, ∀ s : ℂ, ‖s-1‖ ≤ radius a (K (left (R k))) (t k) →
      LFunction (analyticPair (R k) P hp).ψ.primitiveCharacter s ≠ 0)
    {r : ℕ} (hr : LocalIndex P r) :
    Tendsto (fun k => mean (R k).F (fun i => eigen (R k).F i r *
      ((box (Joint.first (R k)) P a).value i * (box (Joint.second (R k)) P a).value i)))
      atTop (𝓝 (if r = 1 then 1 else 0)) := by
  have ha3 : a < (1-2*δ)/3 := by linarith
  let J := fun k => Joint.first (R k)
  let L := fun k => Joint.second (R k)
  obtain ⟨X,hx⟩ := sharp_size J P E H F hp hd hm ha ha3 hk si hi
  obtain ⟨Y,hy⟩ := sharp_size L P E H F hp hd hm ha ha3 hk sj hj
  obtain ⟨B,_,hb⟩ := taper_cost_raw J P E H F hp hd hm ha ha3 hk si hi
  obtain ⟨U,_,hu⟩ := taper_cost_raw L P E H F hp hd hm ha ha3 hk sj hj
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
  have hl (j : ℕ) := unrestricted R P hp H.poisson H.first H.hecke F E ho hH hd hm ha ha' hk hi hj
    ht htK hz (taper_smooth j) (Typical.Fourier.taper_compact j)
    (fun x h => taper_support j x (.inr h)) hr
  refine approx_limit he ?_ hl ?_
  · by_cases hr' : r = 1
    · simpa only [if_pos hr',one_pow] using integral_taper.pow 2
    · simp only [if_neg hr']
      exact tendsto_const_nhds
  intro j
  filter_upwards [hx,hy,hb j,hu j] with k hx' hy' hb₀ hu₀
  have hx₀ (I : Instance) : 1 < (box I P a).X := one_lt_rpow (weight_gt I) ha
  simp only [value,profile_taper _ (hx₀ _) j]
  exact compare (R k).F (hω k) (fun i => eigen (R k).F i r)
    (box (J k) P a).value (box (L k) P a).value
    (fun i => central (J k) i * (box (J k) P a).smooth j i)
    (fun i => central (L k) i * (box (L k) P a).smooth j i)
    (fun i => Transfer.eigen_bound H.hecke D _ i r hr.1) (sq_nonneg _) hx' hy' hb₀ hu₀

theorem sharp_polynomial (R : ℕ → Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (H : SquareTrace.External) (F : QuadraticTwists.Active.Fourier)
    (E : PrimeEstimates) (ho : OrderedAtOne) {C : ℝ} (hH : Ratio.Hadamard C)
    (D : Transfer.Ramanujan) (hω : ∀ k i, 0 < weight (R k).F i)
    {δ M a : ℝ} (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a) (ha' : a < (1-2*δ)/4)
    (hk : Tendsto (fun k => K (left (R k))) atTop atTop)
    (hi : ∀ᶠ k in atTop, ((R k).D₁.q:ℝ) ≤ M*K (left (R k))^δ)
    (hj : ∀ᶠ k in atTop, ((R k).D₂.q:ℝ) ≤ M*K (left (R k))^δ)
    (si : ∀ᶠ k in atTop, sign (R k).F (R k).D₁ = 1)
    (sj : ∀ᶠ k in atTop, sign (R k).F (R k).D₂ = 1)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (htK : ∀ᶠ k in atTop, t k ≤ K (left (R k)))
    (hz : ∀ᶠ k in atTop, ∀ s : ℂ, ‖s-1‖ ≤ radius a (K (left (R k))) (t k) →
      LFunction (analyticPair (R k) P hp).ψ.primitiveCharacter s ≠ 0)
    (S : Finset ℕ) (hS : ∀ r ∈ S, LocalIndex P r) (c : ℕ → ℝ) :
    Tendsto (fun k => mean (R k).F (fun i => (∑ r ∈ S, c r * eigen (R k).F i r) *
      ((box (Joint.first (R k)) P a).value i * (box (Joint.second (R k)) P a).value i)))
      atTop (𝓝 (if 1 ∈ S then c 1 else 0)) := by
  have hl := tendsto_finset_sum S (fun r hr => (sharp_mode R P hp H F E ho hH D hω
    hd hm ha ha' hk hi hj si sj ht htK hz (hS r hr)).const_mul (c r))
  simp only [mul_ite,mul_zero,mul_one,Finset.sum_ite_eq'] at hl
  apply hl.congr
  intro k
  unfold mean
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring

theorem sharp_uniform (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (H : SquareTrace.External) (F : QuadraticTwists.Active.Fourier)
    (E : PrimeEstimates) (ho : OrderedAtOne) {C : ℝ} (hH : Ratio.Hadamard C)
    (D : Transfer.Ramanujan)
    {δ M a : ℝ} (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a) (ha' : a < (1-2*δ)/4)
    (S : Finset ℕ) (hS : ∀ r ∈ S, LocalIndex P r) (c : ℕ → ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ (R : Pair) (t : ℝ), N ≤ t → t ≤ K (left R) →
      (R.D₁.q:ℝ) ≤ M*K (left R)^δ → (R.D₂.q:ℝ) ≤ M*K (left R)^δ →
      (∀ i, 0 < weight R.F i) → sign R.F R.D₁ = 1 → sign R.F R.D₂ = 1 →
      (∀ s : ℂ, ‖s-1‖ ≤ radius a (K (left R)) t →
        LFunction (analyticPair R P hp).ψ.primitiveCharacter s ≠ 0) →
      |mean R.F (fun i => (∑ r ∈ S, c r * eigen R.F i r) *
        ((box (Joint.first R) P a).value i * (box (Joint.second R) P a).value i)) -
        (if 1 ∈ S then c 1 else 0)| < ε := by
  by_contra hn
  push_neg at hn
  choose R t hnt htK hi hj hw si sj hz hbad using hn
  have ht : Tendsto t atTop atTop := tendsto_atTop_mono hnt tendsto_natCast_atTop_atTop
  have hk := tendsto_atTop_mono htK ht
  have hl := sharp_polynomial R P hp H F E ho hH D hw hd hm ha ha' hk
    (Eventually.of_forall hi) (Eventually.of_forall hj) (Eventually.of_forall si)
    (Eventually.of_forall sj) ht (Eventually.of_forall htK) (Eventually.of_forall hz) S hS c
  obtain ⟨k,h⟩ := (Metric.tendsto_nhds.mp hl ε he).exists
  rw [Real.dist_eq] at h
  exact not_lt_of_ge (hbad k) h

end QuadraticTwists.Arithmetic.Sieve.CrossPad
