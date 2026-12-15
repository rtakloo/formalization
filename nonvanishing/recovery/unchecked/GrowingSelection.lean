import QuadraticTwists.Lists

/-! Passing from arbitrary moving columns to the uniform estimates of §20.4. -/
noncomputable section
namespace QuadraticTwists.Lists
open Filter Topology Finset
open scoped Classical

theorem select_max {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (z : ∀ n, ι n)
    (f : ∀ n, ι n → ℝ) : ∃ i : ∀ n, ι n, ∀ n j, f n j ≤ f n (i n) := by
  have hm (n : ℕ) : ∃ i, ∀ j, f n j ≤ f n i := by
    obtain ⟨i,_,hi⟩ := exists_max_image univ (f n) ⟨z n,mem_univ _⟩
    exact ⟨i,fun j => hi j (mem_univ _)⟩
  exact Classical.axiomOfChoice hm

variable (r : ℕ → Row) (v : ∀ n, (r n).Values)
def failedEntry (n : ℕ) (i : Fin (r n).t) (x : Fin (r n).n) : ℝ :=
  if i ∈ (r n).success x then 0 else |v n x i|

theorem averaged_failure
    (hm : ∀ i : ∀ n, Fin (r n).t,
      Tendsto (fun n => (r n).μ.avg (failedEntry r v n (i n))) atTop (𝓝 0)) :
    Tendsto (fun n => (r n).error (v n)) atTop (𝓝 0) := by
  obtain ⟨i,hi⟩ := select_max (fun n => (⟨0,(r n).pos⟩ : Fin (r n).t))
    (fun n j => (r n).μ.avg (failedEntry r v n j))
  refine squeeze_zero (fun n => ?_) (fun n => ?_) (hm i)
  · unfold Row.error Law.avg failed
    exact sum_nonneg fun x _ => mul_nonneg ((r n).μ.nonneg x)
      (div_nonneg (sum_nonneg fun _ _ => by split <;> simp) (by positivity))
  · have he : (r n).error (v n) =
        (∑ j, (r n).μ.avg (failedEntry r v n j)) / (r n).t := by
      simp only [Row.error, Law.avg, failed, failedEntry, ← mul_div_assoc, mul_sum]
      simp only [div_eq_mul_inv,← sum_mul]
      rw [sum_comm]
    rw [he,div_le_iff₀ (by exact_mod_cast (r n).pos : 0 < ((r n).t:ℝ))]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm ((r n).t:ℝ)] using
      sum_le_sum (s := univ) (fun j _ => hi n j)

def masked (bad : ∀ n, Fin (r n).t → Finset (Fin (r n).t))
    (n : ℕ) (i j : Fin (r n).t) (x : Fin (r n).n) :=
  if j ∉ bad n i then v n x i * v n x j - 1 else 0

theorem uniform_columns (bad : ∀ n, Fin (r n).t → Finset (Fin (r n).t)) {d : ℝ}
    (h1 : ∀ i : ∀ n, Fin (r n).t,
      Tendsto (fun n => (r n).μ.avg (fun x => v n x (i n))) atTop (𝓝 1))
    (h2 : ∀ i : ∀ n, Fin (r n).t, ∃ Q : ℕ → ℝ, Tendsto Q atTop (𝓝 d) ∧
      ∀ᶠ n in atTop, (r n).μ.avg (fun x => v n x (i n)^2) ≤ Q n)
    (hc : ∀ i j : ∀ n, Fin (r n).t, Tendsto
      (fun n => (r n).μ.avg (masked r v bad n (i n) (j n))) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, ∀ i, 1-ε n ≤ (r n).μ.avg (fun x => v n x i)) ∧
      (∀ᶠ n in atTop, ∀ i, (r n).μ.avg (fun x => v n x i^2) ≤ d+ε n) ∧
      (∀ᶠ n in atTop, ∀ i j, j ∉ bad n i →
        (r n).μ.avg (fun x => v n x i * v n x j) ≤ 1+ε n) := by
  let z := fun n => (⟨0,(r n).pos⟩ : Fin (r n).t)
  let A := fun n i => (r n).μ.avg (fun x => v n x i)
  let B := fun n i => (r n).μ.avg (fun x => v n x i^2)
  let C := fun n i j => (r n).μ.avg (masked r v bad n i j)
  obtain ⟨i,hi⟩ := select_max z (fun n j => 1-A n j)
  obtain ⟨j,hj⟩ := select_max z B
  obtain ⟨p,hp⟩ := select_max (fun n => (z n,z n)) (fun n q => C n q.1 q.2)
  obtain ⟨Q,hQ,hb⟩ := h2 j
  have hl := (((h1 i).const_sub 1).max (hQ.sub_const d)).max
    (hc (fun n => (p n).1) (fun n => (p n).2))
  simp only [sub_self,max_self] at hl
  let ε := fun n => max (max (1-A n (i n)) (Q n-d)) (C n (p n).1 (p n).2)
  refine ⟨ε,hl,Eventually.of_forall fun n k => ?_,?_,Eventually.of_forall fun n u w hw => ?_⟩
  · exact sub_le_comm.mp ((hi n k).trans ((le_max_left _ _).trans (le_max_left _ _)))
  · filter_upwards [hb] with n hn
    intro k
    have h : Q n-d ≤ ε n := (le_max_right _ _).trans (le_max_left _ _)
    exact (hj n k).trans (hn.trans (by linarith))
  · have h := (hp n (u,w)).trans (show C n (p n).1 (p n).2 ≤ ε n from le_max_right _ _)
    have e : C n u w = (r n).μ.avg (fun x => v n x u * v n x w) - 1 := by
      simp only [C,Law.avg,masked,if_pos hw,mul_sub,mul_one,sum_sub_distrib,(r n).μ.total]
    change C n u w ≤ ε n at h
    rw [e] at h
    linarith

end QuadraticTwists.Lists
