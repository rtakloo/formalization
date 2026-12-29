import HilbertHarmonicCubeTransfer
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Function.Floor

/-! §30, lines 7019–7029 (statement at 5114–5123). From boxes back to
continuous tests. A weighted finite family on the cube whose masses on
all boxes of intervals converge to b times the masses of a finite
measure, and whose event masses on boxes are eventually above every
number below c times them, has the same property for every continuous
test, respectively every nonnegative continuous test. The cube is cut
into a grid of small boxes on which the test is nearly constant. No
polynomial tests are needed, so this applies to ordinary counts. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Filter Topology Finset MeasureTheory QuadraticTwists.Moments
open scoped Classical
set_option maxHeartbeats 1300000

/-- The index of the grid interval of length 4/N containing a point. -/
def harmonicCell (N : ℕ) (x : Set.Icc (-2:ℝ) 2) : ℕ := min (N-1) ⌊(x.val+2)*N/4⌋₊

theorem harmonic_cell_lt (N : ℕ) (hN : 0 < N) (x : Set.Icc (-2:ℝ) 2) : harmonicCell N x < N :=
  lt_of_le_of_lt (min_le_left _ _) (by omega)

theorem harmonic_cell_measurable (N : ℕ) : Measurable (harmonicCell N) := by
  unfold harmonicCell
  have h1 : Measurable (fun x : Set.Icc (-2:ℝ) 2 => ⌊(x.val+2)*N/4⌋₊) :=
    (((measurable_subtype_coe.add_const 2).mul_const (N:ℝ)).div_const 4).nat_floor
  exact (measurable_from_top (f:=fun m : ℕ => min (N-1) m)).comp h1

/-- Each grid cell is an interval with endpoints lo < hi = lo + 4/N in
[−2,2]. -/
theorem harmonic_cell_interval (N : ℕ) (hN : 0 < N) (j : ℕ) (hj : j < N) :
    (-2 + 4*(j:ℝ)/N < -2 + 4*(j:ℝ)/N + 4/N) ∧ (-2:ℝ) ≤ -2 + 4*(j:ℝ)/N ∧
    -2 + 4*(j:ℝ)/N + 4/N ≤ 2 ∧
    (∀ x : Set.Icc (-2:ℝ) 2, -2 + 4*(j:ℝ)/N < x.val → x.val < -2 + 4*(j:ℝ)/N + 4/N →
      harmonicCell N x = j) ∧
    (∀ x : Set.Icc (-2:ℝ) 2, harmonicCell N x = j →
      -2 + 4*(j:ℝ)/N ≤ x.val ∧ x.val ≤ -2 + 4*(j:ℝ)/N + 4/N) := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hjN : (j:ℝ) + 1 ≤ N := by exact_mod_cast hj
  have h4 : (0:ℝ) < 4/N := by positivity
  have hid (x : ℝ) : (x+2)*N/4 = (x - (-2 + 4*(j:ℝ)/N))*(N/4) + j := by
    field_simp
    ring
  have hinv : (4/(N:ℝ))*(N/4) = 1 := by field_simp
  have hq : (0:ℝ) < N/4 := by positivity
  refine ⟨by linarith,?_,?_,?_,?_⟩
  · have : 0 ≤ 4*(j:ℝ)/N := by positivity
    linarith
  · have h : 4*(j:ℝ)/N + 4/N = 4*((j:ℝ)+1)/N := by ring
    have h' : 4*((j:ℝ)+1)/N ≤ 4 := by
      rw [div_le_iff₀ hNr]
      linarith
    linarith
  · intro x h1 h2
    have ht0 : 0 ≤ (x.val+2)*N/4 := by
      have : 0 ≤ x.val+2 := by linarith [x.property.1]
      positivity
    have hf : ⌊(x.val+2)*N/4⌋₊ = j := by
      rw [Nat.floor_eq_iff ht0,hid]
      constructor
      · have := mul_pos (sub_pos.mpr h1) hq
        linarith
      · have := mul_lt_mul_of_pos_right (show x.val - (-2 + 4*(j:ℝ)/N) < 4/N by linarith) hq
        rw [hinv] at this
        linarith
    unfold harmonicCell
    rw [hf]
    exact min_eq_right (by omega)
  · intro x hx
    have ht0 : 0 ≤ (x.val+2)*N/4 := by
      have : 0 ≤ x.val+2 := by linarith [x.property.1]
      positivity
    have hfl := Nat.floor_le ht0
    have hfu := Nat.lt_floor_add_one ((x.val+2)*N/4)
    have ht := hid x.val
    unfold harmonicCell at hx
    by_cases hc : ⌊(x.val+2)*N/4⌋₊ ≤ N-1
    · rw [min_eq_right hc] at hx
      rw [hx] at hfl hfu
      have hnn : 0 ≤ (x.val - (-2 + 4*(j:ℝ)/N))*(N/4) := by linarith
      have hlt : (x.val - (-2 + 4*(j:ℝ)/N))*(N/4) < 1 := by linarith
      have h0 : 0 ≤ x.val - (-2 + 4*(j:ℝ)/N) := nonneg_of_mul_nonneg_left hnn hq
      have h1 : x.val - (-2 + 4*(j:ℝ)/N) < 4/N := by
        have := mul_lt_mul_of_pos_right hlt h4
        rw [mul_assoc,mul_comm ((N:ℝ)/4),hinv,mul_one,one_mul] at this
        exact this
      exact ⟨by linarith,by linarith⟩
    · push_neg at hc
      rw [min_eq_left hc.le] at hx
      have hjf : (j:ℝ) ≤ (⌊(x.val+2)*N/4⌋₊:ℝ) := by
        exact_mod_cast (hx ▸ hc.le)
      have hnn : 0 ≤ (x.val - (-2 + 4*(j:ℝ)/N))*(N/4) := by linarith
      have h0 : 0 ≤ x.val - (-2 + 4*(j:ℝ)/N) := nonneg_of_mul_nonneg_left hnn hq
      have hjv : (j:ℝ) = N - 1 := by
        rw [← hx,Nat.cast_sub hN,Nat.cast_one]
      have htop : -2 + 4*(j:ℝ)/N + 4/N = 2 := by
        rw [hjv]
        field_simp
        ring
      exact ⟨by linarith,by rw [htop]; exact x.property.2⟩

/-- A continuous test on the cube is within ε of a function of the grid
cell, for a sufficiently fine grid. -/
theorem harmonic_grid_step {ι : Type} [Fintype ι] (f : C((ι → Set.Icc (-2:ℝ) 2),ℝ))
    {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∃ c : (ι → ℕ) → ℝ,
      (∀ x, |f x - c (fun i => harmonicCell N (x i))| ≤ ε) ∧
      ((∀ x, 0 ≤ f x) → ∀ u, 0 ≤ c u) := by
  have huc := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp huc ε he
  obtain ⟨N,hN⟩ := exists_nat_gt (4/δ)
  have hNr : (0:ℝ) < N := lt_trans (by positivity) hN
  have hN0 : 0 < N := by exact_mod_cast hNr
  have h4 : 4/(N:ℝ) < δ := by
    rw [div_lt_iff₀ hNr]
    have := (div_lt_iff₀ hδ).mp hN
    linarith
  let c : (ι → ℕ) → ℝ := fun u =>
    if h : ∃ x : ι → Set.Icc (-2:ℝ) 2, (fun i => harmonicCell N (x i)) = u then f h.choose else 0
  refine ⟨N,hN0,c,?_,?_⟩
  · intro x
    have hex : ∃ x' : ι → Set.Icc (-2:ℝ) 2,
        (fun i => harmonicCell N (x' i)) = (fun i => harmonicCell N (x i)) := ⟨x,rfl⟩
    simp only [c,dif_pos hex]
    have hsame := hex.choose_spec
    have hd : dist x hex.choose < δ := by
      rw [dist_pi_lt_iff hδ]
      intro i
      have e := congrFun hsame i
      obtain ⟨-,-,-,-,hin⟩ := harmonic_cell_interval N hN0 (harmonicCell N (x i))
        (harmonic_cell_lt N hN0 _)
      have h1 := hin (x i) rfl
      have h2 := hin (hex.choose i) e
      rw [Subtype.dist_eq,Real.dist_eq]
      have h3 : |(x i).val - (hex.choose i).val| ≤ 4/N := abs_le.mpr ⟨by linarith,by linarith⟩
      exact h3.trans_lt h4
    have h5 := h hd
    rw [Real.dist_eq] at h5
    exact h5.le
  · intro hf u
    simp only [c]
    split
    · exact hf _
    · exact le_refl 0

/-- Summation of a function of the grid cell over the cells. -/
theorem harmonic_grid_sum {ι α : Type} [Fintype ι] (N : ℕ) (hN : 0 < N) (t : Finset α)
    (d : α → ℝ) (y : α → ι → Set.Icc (-2:ℝ) 2) (c : (ι → ℕ) → ℝ) :
    (∑ i ∈ t, d i * c (fun v => harmonicCell N (y i v))) =
      ∑ u ∈ Fintype.piFinset (fun _ : ι => range N), c u *
        ∑ i ∈ t.filter (fun i => y i ∈ Set.pi Set.univ
          (fun v => {x : Set.Icc (-2:ℝ) 2 | harmonicCell N x = u v})), d i := by
  have mem (i : α) (u : ι → ℕ) : y i ∈ Set.pi Set.univ
      (fun v => {x : Set.Icc (-2:ℝ) 2 | harmonicCell N x = u v}) ↔
      (fun v => harmonicCell N (y i v)) = u :=
    ⟨fun h => funext fun v => h v (Set.mem_univ v),fun h v _ => congrFun h v⟩
  symm
  calc
    _ = ∑ u ∈ Fintype.piFinset (fun _ : ι => range N), ∑ i ∈ t,
          (if (fun v => harmonicCell N (y i v)) = u then d i * c u else 0) := by
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum,sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : (fun v => harmonicCell N (y i v)) = u
      · rw [if_pos ((mem i u).mpr h),if_pos h]
        ring
      · rw [if_neg (fun h' => h ((mem i u).mp h')),if_neg h]
    _ = ∑ i ∈ t, ∑ u ∈ Fintype.piFinset (fun _ : ι => range N),
          (if (fun v => harmonicCell N (y i v)) = u then d i * c u else 0) := sum_comm
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_ite_eq,if_pos]
      exact Fintype.mem_piFinset.mpr fun v => mem_range.mpr (harmonic_cell_lt N hN _)

/-- The integral of a test that is within ε of a function of the grid
cell is within ε times the total mass of the Riemann sum. -/
theorem harmonic_grid_integral {ι : Type} [Fintype ι]
    (ν : Measure (ι → Set.Icc (-2:ℝ) 2)) [IsFiniteMeasure ν] (N : ℕ) (hN : 0 < N)
    (c : (ι → ℕ) → ℝ) (f : C((ι → Set.Icc (-2:ℝ) 2),ℝ)) (ε : ℝ)
    (hfc : ∀ x, |f x - c (fun i => harmonicCell N (x i))| ≤ ε) :
    |(∫ x, f x ∂ν) - ∑ u ∈ Fintype.piFinset (fun _ : ι => range N), c u *
      ν.real (Set.pi Set.univ (fun v => {x : Set.Icc (-2:ℝ) 2 | harmonicCell N x = u v}))| ≤
      ε * ν.real Set.univ := by
  let Bx : (ι → ℕ) → Set (ι → Set.Icc (-2:ℝ) 2) := fun u =>
    Set.pi Set.univ (fun v => {x : Set.Icc (-2:ℝ) 2 | harmonicCell N x = u v})
  let g : (ι → Set.Icc (-2:ℝ) 2) → ℝ := fun x => c (fun i => harmonicCell N (x i))
  have hBm (u : ι → ℕ) : MeasurableSet (Bx u) :=
    MeasurableSet.univ_pi fun v => harmonic_cell_measurable N (measurableSet_singleton (u v))
  have mem (x : ι → Set.Icc (-2:ℝ) 2) (u : ι → ℕ) : x ∈ Bx u ↔
      (fun v => harmonicCell N (x v)) = u :=
    ⟨fun h => funext fun v => h v (Set.mem_univ v),fun h v _ => congrFun h v⟩
  have hg : g = fun x => ∑ u ∈ Fintype.piFinset (fun _ : ι => range N),
      (Bx u).indicator (fun _ => c u) x := by
    funext x
    have e (u : ι → ℕ) : (Bx u).indicator (fun _ => c u) x =
        if (fun v => harmonicCell N (x v)) = u then c u else 0 := by
      by_cases h : (fun v => harmonicCell N (x v)) = u
      · rw [Set.indicator_of_mem ((mem x u).mpr h),if_pos h]
      · rw [Set.indicator_of_not_mem (fun h' => h ((mem x u).mp h')),if_neg h]
    simp_rw [e]
    rw [sum_ite_eq,if_pos]
    exact Fintype.mem_piFinset.mpr fun v => mem_range.mpr (harmonic_cell_lt N hN _)
  have hi (u : ι → ℕ) : Integrable ((Bx u).indicator (fun _ => c u)) ν :=
    (integrable_const (c u)).indicator (hBm u)
  have hgi : Integrable g ν := by
    rw [hg]
    exact integrable_finset_sum _ fun u _ => hi u
  have hgint : (∫ x, g x ∂ν) = ∑ u ∈ Fintype.piFinset (fun _ : ι => range N),
      c u * ν.real (Bx u) := by
    rw [hg,integral_finset_sum _ (fun u _ => hi u)]
    refine sum_congr rfl fun u _ => ?_
    rw [integral_indicator_const _ (hBm u),smul_eq_mul,mul_comm]
  have hfi : Integrable f ν :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change |(∫ x, f x ∂ν) - ∑ u ∈ Fintype.piFinset (fun _ : ι => range N), c u * ν.real (Bx u)| ≤ _
  rw [← hgint,← integral_sub hfi hgi,← Real.norm_eq_abs]
  have hb := norm_integral_le_of_norm_le_const (μ:=ν) (C:=ε) (f:=fun x => f x - g x)
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hfc x)
  simpa [Measure.real] using hb

/-- From boxes of intervals to continuous tests, for weighted finite
families on the cube. -/
theorem harmonic_box_to_continuous {ι α : Type} [Fintype ι] (s Ev : ℕ → Finset α)
    (hE : ∀ n, Ev n ⊆ s n) (d : ℕ → α → ℝ)
    (hd : ∀ᶠ n in atTop, ∀ i ∈ s n, 0 ≤ d n i)
    (y : ℕ → α → ι → Set.Icc (-2:ℝ) 2)
    (ν : Measure (ι → Set.Icc (-2:ℝ) 2)) [IsFiniteMeasure ν] (b c₀ : ℝ) (hc₀ : 0 ≤ c₀)
    (mean : ∀ (lo hi : ι → ℝ), (∀ v, lo v < hi v) → (∀ v, -2 ≤ lo v) → (∀ v, hi v ≤ 2) →
      ∀ J : ι → Set (Set.Icc (-2:ℝ) 2),
      (∀ v, ∀ x : Set.Icc (-2:ℝ) 2, lo v < x.val → x.val < hi v → x ∈ J v) →
      (∀ v, ∀ x ∈ J v, lo v ≤ x.val ∧ x.val ≤ hi v) →
      Tendsto (fun n => ∑ i ∈ (s n).filter (fun i => y n i ∈ Set.pi Set.univ J), d n i) atTop
        (𝓝 (b * ν.real (Set.pi Set.univ J))))
    (event : ∀ (lo hi : ι → ℝ), (∀ v, lo v < hi v) → (∀ v, -2 ≤ lo v) → (∀ v, hi v ≤ 2) →
      ∀ J : ι → Set (Set.Icc (-2:ℝ) 2),
      (∀ v, ∀ x : Set.Icc (-2:ℝ) 2, lo v < x.val → x.val < hi v → x ∈ J v) →
      (∀ v, ∀ x ∈ J v, lo v ≤ x.val ∧ x.val ≤ hi v) →
      Lower (fun n => ∑ i ∈ (Ev n).filter (fun i => y n i ∈ Set.pi Set.univ J), d n i)
        (c₀ * ν.real (Set.pi Set.univ J))) :
    (∀ f : C((ι → Set.Icc (-2:ℝ) 2),ℝ),
      Tendsto (fun n => ∑ i ∈ s n, d n i * f (y n i)) atTop (𝓝 (b * ∫ x, f x ∂ν))) ∧
    (∀ f : C((ι → Set.Icc (-2:ℝ) 2),ℝ), (∀ x, 0 ≤ f x) →
      Lower (fun n => ∑ i ∈ Ev n, d n i * f (y n i)) (c₀ * ∫ x, f x ∂ν)) := by
  let Bx : ℕ → (ι → ℕ) → Set (ι → Set.Icc (-2:ℝ) 2) := fun N u =>
    Set.pi Set.univ (fun v => {x : Set.Icc (-2:ℝ) 2 | harmonicCell N x = u v})
  have total : Tendsto (fun n => ∑ i ∈ s n, d n i) atTop (𝓝 (b * ν.real Set.univ)) := by
    have h := mean (fun _ => -2) (fun _ => 2) (fun _ => by norm_num) (fun _ => le_refl _)
      (fun _ => le_refl _) (fun _ => Set.univ) (fun _ _ _ _ => Set.mem_univ _)
      (fun v x _ => x.property)
    have e : Set.pi Set.univ (fun _ : ι => (Set.univ : Set (Set.Icc (-2:ℝ) 2))) = Set.univ :=
      Set.pi_univ _
    rw [e] at h
    simpa only [Set.mem_univ,filter_True] using h
  have massB : ∀ᶠ n in atTop, ∑ i ∈ s n, d n i ≤ |b * ν.real Set.univ| + 1 :=
    (total.eventually_lt_const (lt_add_one _)).mono fun n h =>
      h.le.trans (add_le_add_right (le_abs_self _) 1)
  have cellMean (N : ℕ) (hN : 0 < N) (u : ι → ℕ)
      (hu : u ∈ Fintype.piFinset (fun _ : ι => range N)) :
      Tendsto (fun n => ∑ i ∈ (s n).filter (fun i => y n i ∈ Bx N u), d n i) atTop
        (𝓝 (b * ν.real (Bx N u))) := by
    have hj (v : ι) := harmonic_cell_interval N hN (u v) (mem_range.mp (Fintype.mem_piFinset.mp hu v))
    exact mean _ _ (fun v => (hj v).1) (fun v => (hj v).2.1) (fun v => (hj v).2.2.1) _
      (fun v => (hj v).2.2.2.1) (fun v => (hj v).2.2.2.2)
  have cellEvent (N : ℕ) (hN : 0 < N) (u : ι → ℕ) :
      Lower (fun n => ∑ i ∈ (Ev n).filter (fun i => y n i ∈ Bx N u), d n i)
        (c₀ * ν.real (Bx N u)) := by
    by_cases hu : u ∈ Fintype.piFinset (fun _ : ι => range N)
    · have hj (v : ι) := harmonic_cell_interval N hN (u v)
        (mem_range.mp (Fintype.mem_piFinset.mp hu v))
      exact event _ _ (fun v => (hj v).1) (fun v => (hj v).2.1) (fun v => (hj v).2.2.1) _
        (fun v => (hj v).2.2.2.1) (fun v => (hj v).2.2.2.2)
    · have he : Bx N u = ∅ := by
        refine Set.eq_empty_of_forall_not_mem fun x hx => hu ?_
        refine Fintype.mem_piFinset.mpr fun v => mem_range.mpr ?_
        have h1 : harmonicCell N (x v) = u v := hx v (Set.mem_univ v)
        rw [← h1]
        exact harmonic_cell_lt N hN _
      rw [he]
      intro p hp
      simp only [Set.mem_empty_iff_false,filter_False,sum_empty,measureReal_empty,mul_zero] at hp ⊢
      exact Eventually.of_forall fun _ => hp
  have approx (f : C((ι → Set.Icc (-2:ℝ) 2),ℝ)) (N : ℕ) (c : (ι → ℕ) → ℝ) (ε : ℝ)
      (hfc : ∀ x, |f x - c (fun i => harmonicCell N (x i))| ≤ ε) (n : ℕ) (t : Finset α)
      (ht : ∀ i ∈ t, 0 ≤ d n i) :
      |(∑ i ∈ t, d n i * f (y n i)) -
        ∑ i ∈ t, d n i * c (fun v => harmonicCell N (y n i v))| ≤ ε * ∑ i ∈ t, d n i := by
    rw [← sum_sub_distrib,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [← mul_sub,abs_mul,abs_of_nonneg (ht i hi),mul_comm]
    exact mul_le_mul_of_nonneg_right (hfc _) (ht i hi)
  constructor
  · intro f
    refine Metric.tendsto_nhds.mpr fun η hη => ?_
    let Kc := |b * ν.real Set.univ| + 2 + |b| * ν.real Set.univ
    have hK : 0 < Kc := by positivity
    let ε := η / Kc
    have hε : 0 < ε := div_pos hη hK
    obtain ⟨N,hN,c,hfc,-⟩ := harmonic_grid_step f hε
    have hS : Tendsto (fun n => ∑ u ∈ Fintype.piFinset (fun _ : ι => range N), c u *
        ∑ i ∈ (s n).filter (fun i => y n i ∈ Bx N u), d n i) atTop
        (𝓝 (∑ u ∈ Fintype.piFinset (fun _ : ι => range N), c u * (b * ν.real (Bx N u)))) :=
      tendsto_finset_sum _ fun u hu => (cellMean N hN u hu).const_mul (c u)
    have hSν : (∑ u ∈ Fintype.piFinset (fun _ : ι => range N), c u * (b * ν.real (Bx N u))) =
        b * ∑ u ∈ Fintype.piFinset (fun _ : ι => range N), c u * ν.real (Bx N u) := by
      rw [mul_sum]
      exact sum_congr rfl fun u _ => by ring
    have hint := harmonic_grid_integral ν N hN c f ε hfc
    filter_upwards [hd,massB,Metric.tendsto_nhds.mp hS ε hε] with n hn hm hs
    have h1 := approx f N c ε hfc n (s n) hn
    rw [harmonic_grid_sum N hN (s n) (d n) (y n) c] at h1
    rw [hSν,Real.dist_eq] at hs
    rw [Real.dist_eq]
    have h2 : |b * (∑ u ∈ Fintype.piFinset (fun _ : ι => range N), c u * ν.real (Bx N u)) -
        b * ∫ x, f x ∂ν| ≤ |b| * (ε * ν.real Set.univ) := by
      rw [← mul_sub,abs_mul,abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hint (abs_nonneg b)
    have h3 : ε * ∑ i ∈ s n, d n i ≤ ε * (|b * ν.real Set.univ| + 1) :=
      mul_le_mul_of_nonneg_left hm hε.le
    have key : ε * Kc = η := div_mul_cancel₀ η hK.ne'
    have tri := abs_sub_le (∑ i ∈ s n, d n i * f (y n i))
      (∑ u ∈ Fintype.piFinset (fun _ : ι => range N), c u *
        ∑ i ∈ (s n).filter (fun i => y n i ∈ Bx N u), d n i) (b * ∫ x, f x ∂ν)
    have tri2 := abs_sub_le (∑ u ∈ Fintype.piFinset (fun _ : ι => range N), c u *
        ∑ i ∈ (s n).filter (fun i => y n i ∈ Bx N u), d n i)
      (b * ∑ u ∈ Fintype.piFinset (fun _ : ι => range N), c u * ν.real (Bx N u))
      (b * ∫ x, f x ∂ν)
    have expand : ε * Kc = ε * (|b * ν.real Set.univ| + 1) + ε + |b| * (ε * ν.real Set.univ) := by
      simp only [Kc]
      ring
    linarith
  · intro f hf
    intro t ht
    let Kc := |b * ν.real Set.univ| + 1 + c₀ * ν.real Set.univ
    have hK : 0 < Kc := by positivity
    let ε := ((c₀ * ∫ x, f x ∂ν) - t) / (2 * Kc)
    have hε : 0 < ε := div_pos (sub_pos.mpr ht) (by positivity)
    obtain ⟨N,hN,c,hfc,hc⟩ := harmonic_grid_step f hε
    have hcn := hc hf
    have hL := harmonic_lower_sum (Fintype.piFinset (fun _ : ι => range N)) c
      (fun u => c₀ * ν.real (Bx N u))
      (fun u n => ∑ i ∈ (Ev n).filter (fun i => y n i ∈ Bx N u), d n i) hcn
      (fun u => cellEvent N hN u)
    have hint := harmonic_grid_integral ν N hN c f ε hfc
    have hSν : (∑ u ∈ Fintype.piFinset (fun _ : ι => range N), c u * (c₀ * ν.real (Bx N u))) =
        c₀ * ∑ u ∈ Fintype.piFinset (fun _ : ι => range N), c u * ν.real (Bx N u) := by
      rw [mul_sum]
      exact sum_congr rfl fun u _ => by ring
    have h2 : c₀ * ((∫ x, f x ∂ν) - ε * ν.real Set.univ) ≤
        c₀ * ∑ u ∈ Fintype.piFinset (fun _ : ι => range N), c u * ν.real (Bx N u) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hint).2]) hc₀
    have key : ε * (2 * Kc) = (c₀ * ∫ x, f x ∂ν) - t :=
      div_mul_cancel₀ _ (by positivity : (2 * Kc) ≠ 0)
    have expand : ε * (2 * Kc) = 2 * (ε * (|b * ν.real Set.univ| + 1)) +
        2 * (c₀ * (ε * ν.real Set.univ)) := by
      simp only [Kc]
      ring
    have hpos1 : 0 ≤ ε * (|b * ν.real Set.univ| + 1) := by positivity
    have hpos2 : 0 ≤ c₀ * (ε * ν.real Set.univ) := by positivity
    filter_upwards [hd,massB,hL (t + ε * (|b * ν.real Set.univ| + 1))
      (by rw [hSν]; linarith)] with n hn hm hl
    have hnE : ∀ i ∈ Ev n, 0 ≤ d n i := fun i hi => hn i (hE n hi)
    have h1 := approx f N c ε hfc n (Ev n) hnE
    rw [harmonic_grid_sum N hN (Ev n) (d n) (y n) c] at h1
    have hmE : ∑ i ∈ Ev n, d n i ≤ ∑ i ∈ s n, d n i :=
      sum_le_sum_of_subset_of_nonneg (hE n) fun i hi _ => hn i hi
    have h3 : ε * ∑ i ∈ Ev n, d n i ≤ ε * (|b * ν.real Set.univ| + 1) :=
      mul_le_mul_of_nonneg_left (hmE.trans hm) hε.le
    linarith [(abs_le.mp h1).1]

end QuadraticTwists.Hilbert.Hecke
