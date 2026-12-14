import QuadraticTwists.LocalProduct

/-! # Rectangular prime-power truncations for Lemma 11.1 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Transfer
open Sieve Finset Filter Topology

/-- Transfer.index uses the square of m+1 at slot m. -/
def eulerSlot (P : Finset ℕ) (e : ↥P → ℕ) := HarmonicBox.encode P e - 1

def eulerTrunc (P : Finset ℕ) (j : ℕ) :=
  (Fintype.piFinset (fun _ : ↥P => range j)).image (eulerSlot P)

variable {P : Finset ℕ}

theorem eulerSlot_succ (hp : ∀ p ∈ P, Nat.Prime p) (e : ↥P → ℕ) :
    eulerSlot P e + 1 = HarmonicBox.encode P e :=
  Nat.sub_add_cancel (HarmonicBox.positive hp e)

theorem eulerSlot_injective (hp : ∀ p ∈ P, Nat.Prime p) :
    Function.Injective (eulerSlot P) := by
  intro e f h
  have he : HarmonicBox.encode P e = HarmonicBox.encode P f := by
    rw [← eulerSlot_succ hp,← eulerSlot_succ hp,h]
  funext p
  exact (HarmonicBox.inside hp e p).symm.trans (by rw [he,HarmonicBox.inside hp f p])

/-- The same finite expansion handles both the Hecke test and the
sum of squared reciprocal coefficients, including the empty prime set. -/
theorem euler_sum (hp : ∀ p ∈ P, Nat.Prime p) (j : ℕ) (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ)
    (hs : ∀ e, f (eulerSlot P e) = ∏ p : ↥P, g p.val (e p)) :
    ∑ m ∈ eulerTrunc P j, f m = ∏ p ∈ P, ∑ m ∈ range j, g p m := by
  rw [eulerTrunc,sum_image (eulerSlot_injective hp).injOn,
    ← prod_coe_sort P (fun p => ∑ m ∈ range j, g p m),prod_univ_sum]
  exact sum_congr rfl fun e _ => hs e

theorem euler_eigen (H : SecondStart.Hecke) (hp : ∀ p ∈ P, Nat.Prime p)
    (F : Population) (i : Fin F.d) (e : ↥P → ℕ) (S : Finset ↥P) :
    eigen F i ((∏ p ∈ S, p.val ^ e p)^2) =
      ∏ p ∈ S, eigen F i ((p.val ^ e p)^2) := by
  induction S using Finset.induction_on with
  | empty => simp [eigen_one]
  | @insert p S h ih =>
    have h₁ : 0 < p.val := (hp _ p.property).pos
    have h₂ : 0 < ∏ q ∈ S, q.val ^ e q :=
      prod_pos fun q _ => pow_pos (hp _ q.property).pos _
    have hc : p.val.Coprime (∏ q ∈ S, q.val ^ e q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_primes (hp _ p.property) (hp _ q.property)).mpr fun hval =>
        h ((Subtype.ext hval : p = q).symm ▸ hq)
    rw [prod_insert h,prod_insert h,mul_pow,
      eigen_coprime H _ _ (by positivity) (by positivity)
        (((hc.pow_left (e p)).pow_left 2).pow_right 2),ih]

theorem euler_u (hp : ∀ p ∈ P, Nat.Prime p) (e : ↥P → ℕ) :
    u (eulerSlot P e) = ∏ p : ↥P, 1 / ((p.val:ℝ)^e p) := by
  rw [u,← Nat.cast_one,← Nat.cast_add,eulerSlot_succ hp,HarmonicBox.encode,
    Nat.cast_prod,prod_div_distrib]
  simp only [Nat.cast_pow,Nat.cast_one,prod_const_one]

theorem euler_squared (hp : ∀ p ∈ P, Nat.Prime p) (j : ℕ) :
    ∑ m ∈ eulerTrunc P j, u m ^ 2 = ∏ p ∈ P, ∑ m ∈ range j, 1/((p:ℝ)^m)^2 := by
  refine euler_sum hp j (fun m => u m ^ 2) (fun p m => 1/((p:ℝ)^m)^2) ?_
  intro e
  simp only [euler_u hp,← prod_pow,div_pow,one_pow]

theorem euler_part (H : SecondStart.Hecke) (hp : ∀ p ∈ P, Nat.Prime p)
    (F : Population) (i : Fin F.d) (j : ℕ) :
    part F (eulerTrunc P j) i =
      ∏ p ∈ P, ∑ m ∈ range j, localTerm F i p m := by
  refine euler_sum hp j (fun n => u n * index F n i)
    (fun p m => eigen F i (p^(2*m)) / (p:ℝ)^m) ?_
  intro e
  dsimp only
  rw [euler_u hp,index,eulerSlot_succ hp,HarmonicBox.encode,
    euler_eigen H hp,← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  rw [Nat.mul_comm 2 (e p),pow_mul]
  ring

/-- The witness uses rectangular exponent ranges independent of the
population sequence. Only the common constant and error majorant are
selected from the uniform local product estimate. -/
def eulerExpansion (X : ℕ → Population) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (H : SecondStart.Hecke) (D : Ramanujan) : EulerExpansion X P := by
  let h := local_product H D P hp (fun p h => local_series H D (hp p h))
  let he := h.choose_spec.choose_spec
  exact {
    trunc := eulerTrunc P
    C := h.choose
    nonneg := he.1
    bounded := fun k i => he.2.2.2.1 (X k) i
    boundedTrunc := fun j k i => by
      rw [euler_part H hp]
      exact he.2.2.2.2.1 j (X k) i
    err := h.choose_spec.choose
    pos := he.2.1
    limit := he.2.2.1
    approx := fun j k i => by
      rw [euler_part H hp]
      exact he.2.2.2.2.2 j (X k) i
    geometric := (local_geometric P hp).congr fun j => (euler_squared hp j).symm
  }

theorem eulerExpansion_trunc (X : ℕ → Population) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (H : SecondStart.Hecke) (D : Ramanujan) :
    (eulerExpansion X P hp H D).trunc = eulerTrunc P := rfl

/-- For every fixed finite set of primes the mean squared difference
between the local product and the harmonic-to-natural density tends
to the omitted geometric mass. -/
theorem lemma_11_1 {X : ℕ → Population} (h : Inputs X) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (H : SecondStart.Hecke) (D : Ramanujan) :
    Tendsto (fun k => ms (X k) (localW (X k) P)) atTop (𝓝 (Z-localZ P)) :=
  lemma11_1 h P (eulerExpansion X P hp H D)

end QuadraticTwists.Arithmetic.Transfer
