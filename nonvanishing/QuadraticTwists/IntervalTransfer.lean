import QuadraticTwists.NormalInterval

/-! # From open bounded windows to all interval conventions without a new probability input -/
noncomputable section
namespace QuadraticTwists.Gaussian
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ → ℕ} {x y f g : Vector n} {m s : ℝ}

def window (x y : Vector n) (I J : Set ℝ) : Event n :=
  fun k => (univ.filter fun i => x k i ∈ I) ∩ (univ.filter fun i => y k i ∈ J)

def inside (x y f : Vector n) (I J : Set ℝ) (k : ℕ) :=
  ∑ i ∈ window x y I J k, f k i

def IntervalLimit (x y f : Vector n) (m : ℝ) (I J : Set ℝ) :=
  Tendsto (inside x y f I J) atTop (𝓝 (m * (normalMass I * normalMass J)))

def AllIntervals (x y f : Vector n) (m : ℝ) : Prop :=
  ∀ I J : Set ℝ, I.OrdConnected → J.OrdConnected → IntervalLimit x y f m I J

/-- Input for a finite row with the weights already absorbed in f. -/
structure OpenLaw (x y f : Vector n) (m : ℝ) : Prop where
  total : Tendsto (fun k => ∑ i, f k i) atTop (𝓝 m)
  boxes : ∀ I ξ, Valid I ξ → Tendsto (fun k => ∑ i ∈ region x y I ξ k, f k i)
    atTop (𝓝 (m * limitMass I ξ))

theorem mem_window {I J : Set ℝ} {k : ℕ} {i : Fin (n k)} :
    i ∈ window x y I J k ↔ x k i ∈ I ∧ y k i ∈ J := by simp [window]

theorem inside_mono (hf : ∀ k i, 0 ≤ f k i) {I J U V : Set ℝ} (hi : I ⊆ U) (hj : J ⊆ V)
    (k : ℕ) : inside x y f I J k ≤ inside x y f U V k := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hf k i)
  intro i h
  exact mem_window.mpr ⟨hi (mem_window.mp h).1,hj (mem_window.mp h).2⟩

theorem OpenLaw.open_pair (h : OpenLaw x y f m) {l u r t : ℝ}
    (hl : l ≤ u) (hr : r ≤ t) :
    Tendsto (inside x y f (Set.Ioo l u) (Set.Ioo r t)) atTop
      (𝓝 (m * ((Φ u - Φ l) * (Φ t - Φ r)))) := by
  rcases hl.eq_or_lt with he|he
  · subst u
    unfold inside; simp [window]
  rcases hr.eq_or_lt with ht|ht
  · subst t
    unfold inside; simp [window]
  have hb := h.boxes ⟨l,u,r,t⟩ 0 (by simpa [Valid] using And.intro he ht)
  unfold inside
  simpa only [inside,window,Set.mem_Ioo,region,limitMass,γ,sub_zero,add_zero] using hb

theorem OpenLaw.bounded (h : OpenLaw x y f m) (hf : ∀ k i, 0 ≤ f k i)
    {I J : Set ℝ} (hi : I.OrdConnected) (hj : J.OrdConnected)
    (il : BddBelow I) (iu : BddAbove I) (jl : BddBelow J) (ju : BddAbove J) :
    IntervalLimit x y f m I J := by
  rcases I.eq_empty_or_nonempty with he|he
  · subst I
    unfold IntervalLimit inside; simp [window,normal_empty]
  rcases J.eq_empty_or_nonempty with he'|he'
  · subst J
    unfold IntervalLimit inside; simp [window,normal_empty]
  obtain ⟨ha,hai,hau,hmi⟩ := bounded_interval hi he il iu
  obtain ⟨hb,hbi,hbu,hmj⟩ := bounded_interval hj he' jl ju
  rw [IntervalLimit,hmi,hmj,tendsto_order]
  constructor
  · intro b hlt
    filter_upwards [(h.open_pair ha hb).eventually_const_lt hlt] with k hk
    exact hk.trans_le (inside_mono hf hai hbi k)
  intro b hgt
  let e (i : ℕ) : ℝ := -(1 / ((i:ℝ)+1))
  have he0 : Tendsto e atTop (𝓝 0) := by
    simpa [e] using tendsto_one_div_add_atTop_nhds_zero_nat.neg
  have ht := ((normal_limit he0 (sInf I) (sSup I)).mul
    (normal_limit he0 (sInf J) (sSup J))).const_mul m
  obtain ⟨i,hi'⟩ := (ht.eventually_lt_const hgt).exists
  have hn : e i < 0 := neg_neg_of_pos (by positivity)
  have hv : Valid ⟨sInf I,sSup I,sInf J,sSup J⟩ (e i) := by
    unfold Valid; dsimp; constructor <;> linarith
  filter_upwards [(h.boxes _ _ hv).eventually_lt_const hi'] with k hk
  refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hf k i)) hk
  intro z hz
  obtain ⟨hx,hy⟩ := mem_window.mp hz
  obtain ⟨h1,h2⟩ := hau hx
  obtain ⟨h3,h4⟩ := hbu hy
  simp only [region,mem_inter,mem_filter,mem_univ,true_and]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem tail_bound (hf : ∀ k i, 0 ≤ f k i) (I J : Set ℝ) (r k : ℕ) :
    inside x y f I J k ≤ inside x y f (truncateSet I r) (truncateSet J r) k +
      ((∑ i, f k i) - inside x y f (truncateSet Set.univ r) (truncateSet Set.univ r) k) := by
  let S := window x y I J k
  let T := window x y (truncateSet Set.univ r) (truncateSet Set.univ r) k
  have he : S ∩ T = window x y (truncateSet I r) (truncateSet J r) k := by
    ext i
    simp only [S,T,mem_inter,mem_window,truncateSet,Set.mem_inter_iff,Set.mem_univ,true_and]
    tauto
  have hb : ∑ i ∈ S ∪ T, f k i ≤ ∑ i, f k i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf k i)
  have ht : (∑ i ∈ S ∪ T, f k i) + (∑ i ∈ S ∩ T, f k i) =
      (∑ i ∈ S, f k i) + ∑ i ∈ T, f k i := Finset.sum_union_inter
  unfold inside
  rw [← he]
  change (∑ i ∈ S, f k i) ≤ _ + (_ - ∑ i ∈ T, f k i)
  linarith only [hb,ht]

theorem OpenLaw.positive (h : OpenLaw x y f m) (hf : ∀ k i, 0 ≤ f k i) :
    AllIntervals x y f m := by
  intro I J hi hj
  have hb (U V : Set ℝ) (hu : U.OrdConnected) (hv : V.OrdConnected) (r : ℕ) :
      IntervalLimit x y f m (truncateSet U r) (truncateSet V r) :=
    h.bounded hf (hu.inter Set.ordConnected_Ioo) (hv.inter Set.ordConnected_Ioo)
      ⟨-(r:ℝ),fun _ hx => hx.2.1.le⟩ ⟨r,fun _ hx => hx.2.2.le⟩
      ⟨-(r:ℝ),fun _ hx => hx.2.1.le⟩ ⟨r,fun _ hx => hx.2.2.le⟩
  have hl := ((normal_truncate hi).mul (normal_truncate hj)).const_mul m
  have ht := normal_truncate (s := Set.univ) Set.ordConnected_univ
  have hu := hl.add ((tendsto_const_nhds (x := m)).sub ((ht.mul ht).const_mul m))
  rw [normal_univ,one_mul,mul_one,sub_self,add_zero] at hu
  rw [IntervalLimit,tendsto_order]
  constructor
  · intro b hlt
    obtain ⟨r,hr⟩ := (hl.eventually_const_lt hlt).exists
    have hh := hb I J hi hj r
    unfold IntervalLimit at hh
    filter_upwards [hh.eventually_const_lt hr] with k hk
    exact hk.trans_le (inside_mono hf Set.inter_subset_left Set.inter_subset_left k)
  intro b hgt
  obtain ⟨r,hr⟩ := (hu.eventually_lt_const hgt).exists
  have hh := hb I J hi hj r
  have hv := hb Set.univ Set.univ Set.ordConnected_univ Set.ordConnected_univ r
  unfold IntervalLimit at hh hv
  filter_upwards [(hh.add (h.total.sub hv)).eventually_lt_const hr] with k hk
  exact lt_of_le_of_lt (tail_bound hf I J r k) hk

theorem OpenLaw.add (h : OpenLaw x y f m) (h' : OpenLaw x y g s) :
    OpenLaw x y (plus f g) (m+s) := by
  constructor
  · simpa only [plus,sum_add_distrib] using h.total.add h'.total
  intro I ξ he
  simpa only [plus,sum_add_distrib,add_mul] using (h.boxes I ξ he).add (h'.boxes I ξ he)

/-- A signed row can be extended by adding a nonnegative majorant and then
subtracting its limit. The majorant may have zero limiting mass. -/
theorem OpenLaw.signed (h : OpenLaw x y f m) (h' : OpenLaw x y g s)
    (hg : ∀ k i, 0 ≤ g k i) (hs : ∀ k i, 0 ≤ f k i + g k i) :
    AllIntervals x y f m := by
  intro I J hi hj
  have ht := (h.add h').positive hs I J hi hj
  have hu := h'.positive hg I J hi hj
  unfold IntervalLimit inside at ht hu ⊢
  simpa only [plus,sum_add_distrib,add_mul,add_sub_cancel_right] using ht.sub hu

end QuadraticTwists.Gaussian
