import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! §30, lines 6998–7006. Use a finite product partition of unity by
normalized tent functions. This gives nonnegative coefficients by sampling
the given function. Apply one-dimensional Weierstrass to the square roots
before taking the finite products. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Filter Topology Finset Polynomial
open scoped Classical
set_option maxHeartbeats 1200000
local notation "I" => Set.Icc (-2:ℝ) 2

theorem harmonic_tent_partition (δ : ℝ) (hd : 0 < δ) :
    ∃ (t : Finset I) (w : t → C(I,ℝ)),
      (∀ i x, 0 ≤ w i x) ∧ (∀ x, (∑ i, w i x) = 1) ∧
      ∀ i x, w i x ≠ 0 → dist (i : I) x < δ := by
  obtain ⟨s,_,hs,hc⟩ := finite_cover_balls_of_compact
    (isCompact_univ : IsCompact (Set.univ : Set I)) hd
  let t := hs.toFinset
  let g := fun i : t => fun x : I => max (δ - dist (i:I) x) 0
  let b := fun x => ∑ i, g i x
  have hn (i x) : 0 ≤ g i x := le_max_right _ _
  have hb (x) : 0 < b x := by
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hc (Set.mem_univ x))
    let i : t := ⟨y,hs.mem_toFinset.mpr hy⟩
    refine sum_pos' (fun j _ => hn j x) ⟨i,mem_univ _,?_⟩
    exact (sub_pos.mpr (show dist y x < δ from (dist_comm _ _).trans_lt hxy)).trans_le
      (le_max_left _ _)
  have hg (i) : Continuous (g i) := by unfold g; fun_prop
  have hb' : Continuous b := continuous_finset_sum _ (fun i _ => hg i)
  refine ⟨t,fun i => ⟨fun x => g i x / b x,(hg i).div hb' (fun x => (hb x).ne')⟩,
    fun i x => div_nonneg (hn i x) (hb x).le,?_,?_⟩
  · intro x
    change (∑ i, g i x / b x) = 1
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (hb x).ne'
  intro i x hx
  apply lt_of_not_ge
  intro h
  apply hx
  change g i x / b x = 0
  rw [show g i x = 0 from max_eq_right (sub_nonpos.mpr h),zero_div]

theorem harmonic_univariate_squares (w : C(I,ℝ)) (hw : ∀ x, 0 ≤ w x) :
    ∃ p : ℕ → ℝ[X], Tendsto (fun n => ((p n).toContinuousMapOn I)^2) atTop (𝓝 w) := by
  let g : C(I,ℝ) := ⟨fun x => Real.sqrt (w x), w.continuous.sqrt⟩
  have hg : g^2 = w := by ext x; exact Real.sq_sqrt (hw x)
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp
    (show g ∈ closure (polynomialFunctions I : Set C(I,ℝ)) from
      continuousMap_mem_polynomialFunctions_closure _ _ g)
  have h (n) : ∃ p : ℝ[X], p.toContinuousMapOn I = f n := by
    obtain ⟨p,_,he⟩ := hf n
    exact ⟨p,he⟩
  choose p hp using h
  refine ⟨p,?_⟩
  simp_rw [hp]
  simpa only [hg] using ht.pow 2

variable {ι : Type} [Fintype ι]

theorem harmonic_cube_approx (f : C(ι → I,ℝ)) (hf : ∀ x, 0 ≤ f x)
    (ε : ℝ) (he : 0 < ε) :
    ∃ (t : Finset I) (c : (ι → t) → ℝ) (p : t → ℝ[X]),
      (∀ u, 0 ≤ c u) ∧ ∀ x : ι → I,
      |(∑ u : ι → t, c u * ∏ i, (p (u i)).eval (x i : ℝ) ^ 2) - f x| < ε := by
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε/2) (half_pos he)
  obtain ⟨t,w,hn,hs,hr⟩ := harmonic_tent_partition δ hd
  let y := fun u : ι → t => fun i => (u i : I)
  let c := fun u => f (y u)
  let W := fun (x : ι → I) (u : ι → t) => ∏ i, w (u i) (x i)
  have hw (x u) : 0 ≤ W x u := prod_nonneg fun i _ => hn _ _
  have hsum (x) : (∑ u, W x u) = 1 := by
    unfold W
    rw [← Fintype.prod_sum (fun (i : ι) (j : t) => w j (x i))]
    exact prod_eq_one fun i _ => hs _
  have herr (x) : |(∑ u, c u * W x u) - f x| ≤ ε/2 := by
    calc
      _ = |∑ u, (c u - f x) * W x u| := by
        simp only [sub_mul,sum_sub_distrib,← mul_sum,hsum,mul_one]
      _ ≤ ∑ u, |(c u - f x) * W x u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u, ε/2 * W x u := by
        refine sum_le_sum fun u _ => ?_
        rw [abs_mul,abs_of_nonneg (hw x u)]
        by_cases h : W x u = 0
        · simp [h]
        refine mul_le_mul_of_nonneg_right ?_ (hw x u)
        have hd' : dist (y u) x < δ := by
          refine (dist_pi_lt_iff hd).mpr fun i => hr _ _ ?_
          exact fun hz => h (prod_eq_zero (mem_univ i) hz)
        exact (Real.dist_eq _ _ ▸ hu hd' : |f (y u) - f x| < ε/2).le
      _ = ε/2 := by rw [← mul_sum,hsum,mul_one]
  choose p hp using fun j => harmonic_univariate_squares (w j) (hn j)
  let R := fun i : ι => (⟨fun x : ι → I => x i,continuous_apply i⟩ : C(ι → I,I))
  let A := fun n => ∑ u : ι → t, ContinuousMap.const (ι → I) (c u) *
    ∏ i, (((p (u i) n).toContinuousMapOn I)^2).comp (R i)
  let B := ∑ u : ι → t, ContinuousMap.const (ι → I) (c u) * ∏ i, (w (u i)).comp (R i)
  have ht : Tendsto A atTop (𝓝 B) := by
    refine tendsto_finset_sum _ fun u _ => tendsto_const_nhds.mul ?_
    exact tendsto_finset_prod _ fun i _ =>
      ((ContinuousMap.continuous_precomp (R i)).tendsto _).comp (hp (u i))
  obtain ⟨n,h⟩ := (ht.eventually (Metric.ball_mem_nhds _ (half_pos he))).exists
  rw [dist_eq_norm,ContinuousMap.norm_lt_iff _ (half_pos he)] at h
  refine ⟨t,c,fun j => p j n,fun u => hf _,fun x => ?_⟩
  have eb : B x = ∑ u, c u * W x u := by
    simp only [B,ContinuousMap.sum_apply,ContinuousMap.mul_apply,ContinuousMap.prod_apply]
    rfl
  have ea : A n x = ∑ u : ι → t, c u * ∏ i, (p (u i) n).eval (x i : ℝ)^2 := by
    simp only [A,ContinuousMap.sum_apply,ContinuousMap.mul_apply,ContinuousMap.prod_apply,
      ContinuousMap.comp_apply,ContinuousMap.pow_apply]
    rfl
  rw [← ea]
  refine (abs_sub_le _ (B x) _).trans_lt ?_
  have ha : |A n x - B x| < ε/2 := h x
  exact (add_lt_add_of_lt_of_le ha (eb.symm ▸ herr x)).trans_eq (add_halves ε)

end QuadraticTwists.Hilbert.Hecke
