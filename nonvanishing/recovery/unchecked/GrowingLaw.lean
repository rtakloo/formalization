import QuadraticTwists.BothMeasures
import QuadraticTwists.Lists

/-! Upper bounds and density one for arbitrary events via all clipped laws. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Transfer
open Filter Topology Finset

variable {X : ℕ → Population} (T : Inputs X) (S : ∀ n, Finset (Fin (X n).d))

theorem transfer_upper {b : ℝ}
    (h : ∀ j : ℕ, 0 < j → limsup (fun n => (tilted (X n) j (T.pos n)).mass (S n)) atTop ≤ b) :
    limsup (fun n => (uniform (X n)).mass (S n)) atTop ≤ b := by
  have hu (μ : ∀ n, Law (X n).d) :=
    limsup_le_iff (f := atTop) (u := fun n => (μ n).mass (S n)) (isCoboundedUnder_le_of_eventually_le _
      (Eventually.of_forall fun n => (μ n).mass_nonneg (S n)))
      (isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (μ n).mass_le_one (S n)))
      (x := b)
  apply (hu (fun n => uniform (X n))).mpr
  intro p hp
  obtain ⟨j,hj,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (error_limit.eventually_lt_const (sub_pos.mpr hp))).exists
  have hlim := (hu (fun n => tilted (X n) j (T.pos n))).mp (h j hj) (p-error j) (by linarith)
  filter_upwards [hlim,transfer T j] with k hk hv
  rw [uniform_mass]
  linarith only [hk,(abs_le.mp (hv (S k))).1]

theorem transfer_one
    (h : ∀ j : ℕ, 0 < j →
      Tendsto (fun n => (tilted (X n) j (T.pos n)).mass (S n)) atTop (𝓝 1)) :
    Tendsto (fun n => (uniform (X n)).mass (S n)) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_,fun p hp => Eventually.of_forall fun k =>
    lt_of_le_of_lt ((uniform (X k)).mass_le_one _) hp⟩
  intro p hp
  obtain ⟨j,hj,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (error_limit.eventually_lt_const (sub_pos.mpr hp))).exists
  filter_upwards [(h j hj).eventually_const_lt (show p+error j < 1 by linarith),transfer T j]
    with k hk hv
  rw [uniform_mass]
  linarith only [hk,(abs_le.mp (hv (S k))).2]

end QuadraticTwists.Arithmetic.Transfer
