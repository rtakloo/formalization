import HilbertCurvature

/-! §27. Local estimates for the denominator in integration by parts. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Phase
open Real Set

theorem scaled_second {x s h j V : ℝ} (k : ℝ)
    (hx : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, 0 < x+t*h+u*j)
    (hy : ∀ t ∈ Icc (0:ℝ) 1, 0 < V*s-t*h) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∃ u ∈ Ioo (0:ℝ) 1,
    HasDerivAt (fun v => k*V * diff dy h j x (V*v))
      (-(3*k*V^2*h*j)/(16*(√(x+t*h+u*j))^3*(√(V*s-t*h))^5)) s := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨t,ht,u,hu,e⟩ := diff_mean2 hx hy
  have hd := diff_deriv2 (x := x) (y := V*s) (h := h) (j := j)
    (by simpa using hx 0 h₀ 0 h₀) (by simpa using hx 1 h₁ 0 h₀)
    (by simpa using hx 0 h₀ 1 h₁) (by simpa using hx 1 h₁ 1 h₁)
    (by simpa using hy 0 h₀) (by simpa using hy 1 h₁)
  refine ⟨t,ht,u,hu,?_⟩
  apply ((hd.comp s ((hasDerivAt_id' s).const_mul V)).const_mul (k*V)).congr_deriv
  rw [e]
  ring

theorem curvature_bound {x s h j U V : ℝ} (k : ℝ) (hu : 0 < U) (hv : 0 < V)
    (hx : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, x+t*h+u*j ∈ Icc (U/4) (4*U))
    (hy : ∀ t ∈ Icc (0:ℝ) 1, V*s-t*h ∈ Icc (V/4) (4*V)) :
    |deriv (fun v => k*V * diff dy h j x (V*v)) s| ≤ 48 * scale k h j U V := by
  obtain ⟨t,ht,u,hu',hd⟩ := scaled_second (x := x) (h := h) (j := j) (V := V) (s := s) k
    (fun t a u b => by linarith [(hx t a u b).1]) (fun t a => by linarith [(hy t a).1])
  have bx := hx t (Ioo_subset_Icc_self ht) u (Ioo_subset_Icc_self hu')
  have by' := hy t (Ioo_subset_Icc_self ht)
  have px : 0 < x+t*h+u*j := by linarith [bx.1]
  have py : 0 < V*s-t*h := by linarith [by'.1]
  have ax := cube_bounds hu bx
  have ay := cube_bounds hv by'
  have h1 := mul_le_mul ax.1 ay.1 (by positivity) (by positivity)
  have h2 := mul_le_mul h1 by'.1 (by positivity) (by positivity)
  rw [hd.deriv,abs_div,abs_neg,show 3*k*V^2*h*j = 3*V*(k*V*h*j) by ring,
    abs_mul,abs_of_pos (by positivity : 0 < 3*V),
    abs_of_pos (by positivity : 0 < 16*(√(x+t*h+u*j))^3*(√(V*s-t*h))^5)]
  unfold scale
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
    show (√(V*s-t*h))^5 = (√(V*s-t*h))^3*(V*s-t*h) by
      rw [show 5 = 3+2 from rfl,pow_add,sq_sqrt py.le]]
  nlinarith only [mul_le_mul_of_nonneg_left h2 (abs_nonneg (k*V*h*j))]

theorem reciprocal_bounds {d e L : ℝ} (hl : 0 < L)
    (hd : L/512 ≤ |d|) (he : |e| ≤ 48*L) :
    d ≠ 0 ∧ 1/|d| ≤ 12582912/L ∧ |e|/|d|^2 ≤ 12582912/L := by
  have hp : 0 < |d| := by linarith
  refine ⟨abs_pos.mp hp, (div_le_div_iff₀ hp hl).mpr (by linarith), ?_⟩
  rw [div_le_div_iff₀ (by positivity) hl]
  nlinarith only [mul_le_mul_of_nonneg_right he hl.le, pow_le_pow_left₀ (by positivity) hd 2]

/-- The two quotient hypotheses at each point of the positive box.
Only the active case requires division by the scale. -/
theorem local_denominator {x s h j U V k : ℝ} (hu : 0 < U) (hv : 0 < V)
    (hx : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, x+t*h+u*j ∈ Icc (U/4) (4*U))
    (hy : ∀ t ∈ Icc (0:ℝ) 1, V*s-t*h ∈ Icc (V/4) (4*V))
    (hl : 0 < scale k h j U V) :
    let d := fun v => k*V * diff dy h j x (V*v)
    let L := scale k h j U V
    HasDerivAt (fun v => k * diff phase h j x (V*v)) (d s) s ∧
    DifferentiableAt ℝ d s ∧ d s ≠ 0 ∧ 1/|d s| ≤ 12582912/L ∧
    |deriv d s|/|d s|^2 ≤ 12582912/L := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hpos (t) (a : t ∈ Icc (0:ℝ) 1) (u) (b : u ∈ Icc (0:ℝ) 1) :
      0 < x+t*h+u*j := by linarith [(hx t a u b).1]
  have vpos (t) (a : t ∈ Icc (0:ℝ) 1) : 0 < V*s-t*h := by linarith [(hy t a).1]
  have hd := diff_deriv (x := x) (y := V*s) (h := h) (j := j)
    (by simpa using hpos 0 h₀ 0 h₀) (by simpa using hpos 1 h₁ 0 h₀)
    (by simpa using hpos 0 h₀ 1 h₁) (by simpa using hpos 1 h₁ 1 h₁)
    (by simpa using vpos 0 h₀) (by simpa using vpos 1 h₁)
  obtain ⟨_,_,_,_,he⟩ := scaled_second k hpos vpos
  intro d L
  have hd' : HasDerivAt (fun v => k * diff phase h j x (V*v)) (d s) s := by
    apply ((hd.comp s ((hasDerivAt_id' s).const_mul V)).const_mul k).congr_deriv
    unfold d
    ring
  refine ⟨hd',he.differentiableAt,reciprocal_bounds hl ?_ (curvature_bound k hu hv hx hy)⟩
  rw [← hd'.deriv]
  exact (derivative_bounds k hu hv hx hy).1

end QuadraticTwists.Hilbert.Phase
