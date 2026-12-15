import QuadraticTwists.SmallProductBoundary

/-! # Theorem 20.3. Uniformly shifting the two outside cutoffs

Only the unmarked coordinates occur in the signed Cauchy estimate.
We retain the density ratio over the entire set of primes. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.SmallProduct
open Finset Real Squarefree MixedSeries
open scoped Classical

def density (R : Pair) (S : Finset ℕ) :=
  ∏ p ∈ S, (((p:ℝ)-MixedDiagonal.ψ R p)/((p:ℝ)-1))

def plain (R : Pair) (L G : Finset ℕ) (p : ℕ) : Block :=
  fun m n => mask L p m * mask G p n * MixedSeries.entry p (MixedDiagonal.ψ R p) m n

def unitPlane (x y : ℝ) := (if 1 ≤ x then (1:ℝ) else 0) * (if 1 ≤ y then (1:ℝ) else 0)

def off (R : Pair) (L G U : Finset ℕ) :=
  runBlocks (plain R L G) U unitPlane

variable (R : Pair) (L G : Finset ℕ) {S U : Finset ℕ}

theorem off_eq (hp : ∀ p ∈ U, Nat.Prime p) (x y : ℝ) :
    off R L G U x y =
      form (fun i : ↥U => MixedSeries.entry i.val (MixedDiagonal.ψ R i.val))
        (restricted L U x) (restricted G U y) := by
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  have eq (z : ℝ) (a : Divisor ↥U) : 1 ≤ z / vol U a ↔ index (pr U) a ≤ z :=
    one_le_div (zero_lt_one.trans_le (vol_ge_one hp a))
  simp only [unitPlane,eq,restricted,plain,prod_mul_distrib,Squarefree.cut,tensor]
  ring

theorem density_ge (hp : ∀ p ∈ U, Nat.Prime p) : 1 ≤ density R U := by
  rw [← Finset.prod_const_one (s:=U)]
  refine prod_le_prod (fun _ _ => zero_le_one) fun p h => ?_
  have hh : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
  exact (one_le_div (sub_pos.mpr hh)).mpr
    (sub_le_sub_left ((le_abs_self _).trans (MixedCharacter.point_bound R p)) _)

theorem density_mono (hu : U ⊆ S) (hp : ∀ p ∈ S, Nat.Prime p) :
    density R U ≤ density R S := by
  have hd := density_ge R (U:=S \ U) (fun p h => hp p (mem_sdiff.mp h).1)
  have h₀ := zero_le_one.trans (density_ge R (U:=U) (fun p h => hp p (hu h)))
  unfold density at *
  rw [← prod_sdiff hu]
  exact le_mul_of_one_le_left h₀ hd

theorem energy_nonneg (hp : ∀ p ∈ U, Nat.Prime p) (w : Divisor ↥U → ℝ) :
    0 ≤ energy (pr U) w := sum_nonneg fun m _ => mul_nonneg (mass_pos hp m) (sq_nonneg _)

theorem off_bound (hu : U ⊆ S) (hp : ∀ p ∈ S, Nat.Prime p)
    (u v : Divisor ↥U → ℝ) {D H : ℝ} (hd : energy (pr U) u ≤ D) (hh : energy (pr U) v ≤ H) :
    |form (fun i : ↥U => MixedSeries.entry i.val (MixedDiagonal.ψ R i.val)) u v| ≤
      density R S * √(D*H) := by
  have hU (p) (h : p ∈ U) := hp p (hu h)
  have h := signed_cauchy (pr U) (fun i => MixedDiagonal.ψ R i.val)
    (fun i => by unfold pr; exact_mod_cast (hU _ i.property).one_lt)
    (fun i => MixedCharacter.point_bound R i.val) u v
  have eq : (∏ i : ↥U, (pr U i - MixedDiagonal.ψ R i.val)/(pr U i-1)) = density R U :=
    Finset.prod_coe_sort U (fun p => (((p:ℝ)-MixedDiagonal.ψ R p)/((p:ℝ)-1)))
  rw [eq] at h
  exact h.trans (mul_le_mul (density_mono R hu hp)
    (Real.sqrt_le_sqrt (mul_le_mul hd hh (energy_nonneg hU _) ((energy_nonneg hU _).trans hd)))
    (sqrt_nonneg _) (zero_le_one.trans (density_ge R hp)))

def expense (R : Pair) (S : Finset ℕ) (X Z : ℝ) :=
  2 * (density R S * √(layer S X Z * prefixMass S X))

theorem off_shift (hu : U ⊆ S) (hp : ∀ p ∈ S, Nat.Prime p)
    {X Z x y : ℝ} (hx : 0 ≤ X) (h₁ : Z ≤ x) (h₂ : x ≤ X) (h₃ : Z ≤ y) (h₄ : y ≤ X) :
    |off R L G U x y - off R L G U X X| ≤ expense R S X Z := by
  have hU (p) (h : p ∈ U) := hp p (hu h)
  let F := form (fun i : ↥U => MixedSeries.entry i.val (MixedDiagonal.ψ R i.val))
  let u := restricted L U
  let v := restricted G U
  have e : F (u X) (v X) - F (u x) (v y) =
      F (u X - u x) (v X) + F (u x) (v X - v y) := by
    simp only [F,form,Pi.sub_apply,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [abs_sub_comm,off_eq R L G hU,off_eq R L G hU]
  change |F (u X) (v X) - F (u x) (v y)| ≤ _
  rw [e,expense,two_mul]
  have hb := layer_mono hu hp (h₁.trans h₂)
  have ht := prefix_mono hu hp hx
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact off_bound R hu hp _ _ ((energy_diff L hU h₁ h₂).trans hb)
      ((energy_le G hU le_rfl).trans ht)
  rw [mul_comm (layer S X Z)]
  exact off_bound R hu hp _ _ ((energy_le L hU h₂).trans ht)
    ((energy_diff G hU h₃ h₄).trans hb)

theorem marked_error {T : Finset ℕ} (ht : T ⊆ S) (hp : ∀ p ∈ S, Nat.Prime p)
    (M : ℕ → Block) {X Y : ℝ} {d : ℕ} (hx : 0 ≤ X) (hy : 1 ≤ Y)
    (hty : ∀ p ∈ T, (p:ℝ) ≤ Y) (hd : T.card ≤ d)
    (hM : ∀ p ∈ S, p ∉ T → M p = plain R L G p) :
    |sharpBlocks S M X - (∏ p ∈ T, Joint.Offset.total (M p)) * off R L G (S \ T) X X| ≤
      (∏ p ∈ T, Joint.Offset.total (Joint.Offset.absolute (M p))) * expense R S X (X/Y^d) := by
  have hS : sharpBlocks S M X = runBlocks M S unitPlane X X := by
    refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    have eq (z : ℝ) (a : Divisor ↥S) : 1 ≤ z / vol S a ↔ index (pr S) a ≤ z :=
      one_le_div (zero_lt_one.trans_le (vol_ge_one hp a))
    simp only [unitPlane,eq,Squarefree.cut,tensor,pr]
    exact mul_comm _ _
  have he : runBlocks M S unitPlane = runBlocks M T (off R L G (S \ T)) := by
    have hsub : runBlocks M (S \ T) unitPlane = off R L G (S \ T) := by
      funext x y
      refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
      congr 1
      exact prod_congr rfl fun i _ => by
        rw [hM i.val (mem_sdiff.mp i.property).1 (mem_sdiff.mp i.property).2]
    rw [← hsub,← run_union M T (S \ T)
      (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h),union_sdiff_of_subset ht]
  rw [hS,he,runBlocks,← run_total,← run_total,sum_mul,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
  rw [sum_mul,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  rw [← mul_sub,abs_mul,Finset.abs_prod]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => abs_nonneg _)
  have hr (b : Divisor ↥T) : X/Y^d ≤ X/vol T b ∧ X/vol T b ≤ X := by
    have hg := vol_ge_one (S:=T) (fun p h => hp p (ht h)) b
    exact ⟨div_le_div_of_nonneg_left hx (zero_lt_one.trans_le hg)
      ((vol_bound T hy hty b).trans (pow_le_pow_right₀ hy hd)),div_le_self hx hg⟩
  exact off_shift R L G sdiff_subset hp hx (hr m).1 (hr m).2 (hr n).1 (hr n).2

end QuadraticTwists.Arithmetic.Sieve.SmallProduct
