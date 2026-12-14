import QuadraticTwists.UnionRows

/-! # Both probabilities in Theorem 19.1 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.FixedList
open Sieve Transfer TraceError Instance Finset Filter Topology Real Moments
open scoped Classical

variable {X : ℕ → Population}

def probability (μ : ∀ k, Law (X k).d) (A : ∀ k, Set (Fin (X k).d)) :=
  (weights X μ).mass A

theorem probability_eq (μ : ∀ k, Law (X k).d) (A : ∀ k, Set (Fin (X k).d)) (k : ℕ) :
    probability (X := X) μ A k = (μ k).mass (univ.filter (· ∈ A k)) := by
  simp only [probability,weights,Family.mass,Family.mean,Law.mass,sum_filter,mul_ite,mul_one,mul_zero]

theorem transfer_lower (T : Inputs X) (A : ∀ k, Set (Fin (X k).d)) (b : ℝ)
    (h : ∀ j : ℕ, 0 < j → Lower (probability (X := X) (clipped T j) A) b) :
    Lower (probability (X := X) (fun k => uniform (X k)) A) b := by
  intro p hp
  obtain ⟨j,hj,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (error_limit.eventually_lt_const (sub_pos.mpr hp))).exists
  filter_upwards [h j hj (p+error j) (by linarith),transfer T j] with k hk hv
  rw [probability_eq,uniform_mass]
  rw [probability_eq,clipped] at hk
  exact lt_of_add_lt_add_right (hk.trans_le (sub_le_iff_le_add'.mp
    (abs_le.mp (hv (univ.filter (· ∈ A k)))).2))

theorem lower_liminf (μ : ∀ k, Law (X k).d) (A : ∀ k, Set (Fin (X k).d)) {b : ℝ}
    (h : Lower (probability (X := X) μ A) b) :
    b ≤ liminf (probability (X := X) μ A) atTop :=
  (weights X μ).liminf_of_lower A h (C := 1)
    (Eventually.of_forall fun k => (unit_mass (X := X) μ k).le)

variable (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (d : MixedInput.AdditiveDavenport) (T : Inputs X) (D : Ramanujan)
    (hw : Tendsto (length X) atTop atTop) (h : ℕ → ℝ) (hh : Tendsto h atTop atTop)
include E H F d T D hw hh

theorem list_lower {n : ℕ} (U : Series X (Fin n)) :
    Lower (probability (X := X) (clipped T 1) (hit U h)) ((n:ℝ)/(n+3)) ∧
    Lower (probability (X := X) (fun k => uniform (X k)) (hit U h)) ((n:ℝ)/(n+3)) :=
  ⟨clipped_list U E H F d T D hw h hh one_pos,
    transfer_lower T _ _ fun _ hj => clipped_list U E H F d T D hw h hh hj⟩

theorem finite_union {n : ℕ} (U : Series X (Fin n)) :
    (n:ℝ)/(n+3) ≤ liminf (probability (X := X) (clipped T 1) (hit U h)) atTop ∧
    (n:ℝ)/(n+3) ≤ liminf (probability (X := X) (fun k => uniform (X k)) (hit U h)) atTop := by
  obtain ⟨ha,hb⟩ := list_lower E H F d T D hw h hh U
  exact ⟨lower_liminf (X := X) _ _ ha,lower_liminf (X := X) _ _ hb⟩

omit E H F d T D hw hh in
def block (U : Series X ℕ) (m i : ℕ) : Series X (Fin m) where
  D j := U.D (i*m+j.val)
  distinct := fun _ _ e => Fin.ext (Nat.add_left_cancel (U.distinct e))
  admissible j := U.admissible (i*m+j.val)
  values j := U.values (i*m+j.val)

def many (U : Series X ℕ) (h : ℕ → ℝ) (t : ℕ → ℕ) (s k : ℕ) : Set (Fin (X k).d) :=
  {x | s ≤ ((range (t k)).filter fun i => U.success h i k x).card}

omit E H F d T D hw hh in
theorem blocks (U : Series X ℕ) (t : ℕ → ℕ) (ht : Tendsto t atTop atTop)
    (s m : ℕ) :
    ∀ᶠ k in atTop, ∀ x, (∀ i : Fin s, x ∈ hit (block U m i.val) h k) →
      x ∈ many U h t s k := by
  filter_upwards [ht.eventually (eventually_ge_atTop (s*m))] with k hk
  intro x hx
  choose j hj using (show ∀ i : Fin s, ∃ j : Fin m,
    U.success h (i.val*m+j.val) k x from hx)
  let f := fun i : Fin s => i.val*m+(j i).val
  have hlt (i l : Fin s) (hi : i < l) : f i < f l := by
    have e := Nat.mul_le_mul_right m (show i.val + 1 ≤ l.val from hi)
    rw [Nat.add_mul,one_mul] at e
    unfold f
    omega
  have hf : StrictMono f := fun i l hi => hlt i l hi
  have hs : univ.image f ⊆ (range (t k)).filter (fun i => U.success h i k x) := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    refine mem_filter.mpr ⟨mem_range.mpr ?_,hj i⟩
    have e := Nat.mul_le_mul_right m (show i.val + 1 ≤ s from i.isLt)
    rw [Nat.add_mul,one_mul] at e
    unfold f
    omega
  simpa only [card_image_of_injective _ hf.injective,card_univ,Fintype.card_fin] using
    card_le_card hs

theorem growing (U : Series X ℕ) (t : ℕ → ℕ) (ht : Tendsto t atTop atTop) (s : ℕ) :
    Tendsto (probability (X := X) (clipped T 1) (many U h t s)) atTop (𝓝 1) ∧
    Tendsto (probability (X := X) (fun k => uniform (X k)) (many U h t s)) atTop (𝓝 1) := by
  constructor
  · apply (weights X (clipped T 1)).growing_prefix _ s (unit_mass (X := X) _)
    exact fun m _ => ⟨fun i => hit (block U m i.val) h,
      fun i => (list_lower E H F d T D hw h hh (block U m i.val)).1,blocks h U t ht s m⟩
  · apply (weights X (fun k => uniform (X k))).growing_prefix _ s (unit_mass (X := X) _)
    exact fun m _ => ⟨fun i => hit (block U m i.val) h,
      fun i => (list_lower E H F d T D hw h hh (block U m i.val)).2,blocks h U t ht s m⟩

end QuadraticTwists.Arithmetic.FixedList
