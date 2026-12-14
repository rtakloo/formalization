import QuadraticTwists.AllIntervals

/-! # Conditioning the harmonic sums in §16 and transferring signed insertions -/
noncomputable section
namespace QuadraticTwists.Gaussian
open Finset Filter Topology
open scoped Classical

variable {n : ℕ → ℕ} {x y ρ f g v w : Vector n} {m b s : ℝ}

def restrictLaw (p : Laws n) (ρ : Vector n) (hn : ∀ k i, 0 ≤ ρ k i)
    (D : Event n) (k : ℕ) : Law (n k) :=
  if h : 0 < ∑ i ∈ D k, ρ k i then
    { w := fun i => if i ∈ D k then ρ k i / (∑ j ∈ D k, ρ k j) else 0
      nonneg := fun i => by split; exact div_nonneg (hn k i) h.le; exact le_rfl
      total := by rw [← sum_filter,filter_mem_eq_inter,univ_inter,← sum_div,div_self h.ne'] }
  else p k

theorem restrict_avg (p : Laws n) (hn : ∀ k i, 0 ≤ ρ k i) (D : Event n)
    (k : ℕ) (h : 0 < ∑ i ∈ D k, ρ k i) (u : Fin (n k) → ℝ) :
    (restrictLaw p ρ hn D k).avg u = (∑ i ∈ D k, ρ k i * u i) / (∑ i ∈ D k, ρ k i) := by
  simp only [Law.avg,restrictLaw,dif_pos h,ite_mul,zero_mul,div_mul_eq_mul_div]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_div]

/-- Raw Wick moments, including the zeroth moment. -/
def WickRows (x y f : Vector n) (m : ℝ) : Prop :=
  ∀ a b, Tendsto (fun k => ∑ i, f k i * mon x y a b k i) atTop (𝓝 (m * (wick a * wick b)))

theorem LawLimit.rows (h : LawLimit x y f m) : WickRows x y f m := by
  intro a b
  simpa using h.polynomial {(a,b)} (fun _ => 1)

theorem WickRows.add (h : WickRows x y f m) (hg : WickRows x y g b) :
    WickRows x y (plus f g) (m+b) := by
  intro a d
  simpa only [plus,add_mul,sum_add_distrib] using (h a d).add (hg a d)

theorem WickRows.positive (h : WickRows x y f m) (p : Laws n) (M : MethodOfMoments)
    (hn : ∀ k i, 0 ≤ f k i) : AllIntervals x y f m := by
  have ht : Tendsto (fun k => ∑ i, f k i) atTop (𝓝 m) := by
    simpa [mon,wick] using h 0 0
  have hm := ge_of_tendsto' ht (fun k => sum_nonneg fun i _ => hn k i)
  refine OpenLaw.positive ⟨ht,?_⟩ hn
  intro I ξ hi
  rcases hm.eq_or_lt with he|he
  · rw [← he,zero_mul]
    rw [← he] at ht
    exact squeeze_zero (fun k => sum_nonneg fun i _ => hn k i)
      (fun k => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hn k i) ht
  let q := restrictLaw p f hn (fun _ => univ)
  have hv (a b : ℕ) : Tendsto (fun k => (q k).avg (mon x y a b k)) atTop
      (𝓝 (wick a * wick b)) := by
    have hh := (h a b).div ht he.ne'
    rw [mul_div_cancel_left₀ _ he.ne'] at hh
    exact hh.congr' ((ht.eventually_const_lt he).mono fun k hk =>
      (restrict_avg p hn (fun _ => univ) k hk _).symm)
  apply (ht.mul (M q x y hv I ξ hi)).congr'
  filter_upwards [ht.eventually_const_lt he] with k hk
  simp only [q,Law.mass,restrictLaw,dif_pos hk,mem_univ,ite_true,← sum_div]
  exact mul_div_cancel₀ _ hk.ne'

theorem WickRows.signed (h : WickRows x y f m) (p : Laws n) (M : MethodOfMoments)
    (hg : WickRows x y g b) (hn : ∀ k i, 0 ≤ g k i)
    (hs : ∀ k i, 0 ≤ f k i + g k i) : AllIntervals x y f m := by
  intro I J hi hj
  have ha := (h.add hg).positive p M hs I J hi hj
  have hb := hg.positive p M hn I J hi hj
  unfold IntervalLimit at ha hb ⊢
  have hc := ha.sub hb
  rw [add_mul,add_sub_cancel_right] at hc
  exact hc.congr fun k => by simp [inside,plus,sum_add_distrib]

structure WindowData (x y ρ : Vector n) (m : ℝ) where
  fallback : Laws n
  nonneg : ∀ k i, 0 ≤ ρ k i
  I : Set ℝ
  J : Set ℝ
  hi : I.OrdConnected
  hj : J.OrdConnected
  pos : 0 < m * (normalMass I * normalMass J)
  plain : AllIntervals x y ρ m

namespace WindowData
variable (r : WindowData x y ρ m)

def law : Laws n := restrictLaw r.fallback ρ r.nonneg (window x y r.I r.J)

theorem mass_pos : ∀ᶠ k in atTop, 0 < inside x y ρ r.I r.J k :=
  (show Tendsto _ _ _ from r.plain r.I r.J r.hi r.hj).eventually_const_lt r.pos

def Limit (f : Vector n) (b : ℝ) := Tendsto (fun k => (r.law k).avg (f k)) atTop (𝓝 b)

theorem normalize (h : AllIntervals x y (prod ρ f) (b*m)) : r.Limit f b := by
  have ht := h r.I r.J r.hi r.hj
  have hu := r.plain r.I r.J r.hi r.hj
  unfold IntervalLimit at ht hu
  have hv := ht.div hu r.pos.ne'
  rw [mul_assoc b,mul_div_cancel_right₀ _ r.pos.ne'] at hv
  exact hv.congr' (r.mass_pos.mono fun k hk =>
    (restrict_avg r.fallback r.nonneg (window x y r.I r.J) k hk (f k)).symm)

theorem moments (h : SixLimits x y ρ v w m (b*m)) :
    r.Limit v 1 ∧ r.Limit w 1 ∧ r.Limit (square v) b ∧ r.Limit (square w) b ∧
    r.Limit (prod v w) 1 := by
  exact ⟨r.normalize (by rw [one_mul]; exact h.first.intervals),
    r.normalize (by rw [one_mul]; exact h.second.intervals),
    r.normalize h.firstSquare.intervals,r.normalize h.secondSquare.intervals,
    r.normalize (by rw [one_mul]; exact h.mixed.intervals)⟩

end WindowData
end QuadraticTwists.Gaussian
