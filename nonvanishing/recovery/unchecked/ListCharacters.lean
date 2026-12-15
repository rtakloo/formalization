import QuadraticTwists.CrossCharacter
import QuadraticTwists.ProductEstimate

/-! Realizing the zero-density indexing by primitive Dirichlet characters. -/
noncomputable section
namespace QuadraticTwists.Exceptions.ListCharacters
open DirichletCharacter Finset Arithmetic Arithmetic.Sieve
open scoped Classical

abbrev Primitive := Σ n : ℕ, {χ : DirichletCharacter ℂ n // n ≠ 0 ∧ χ.IsPrimitive}

-- The finite roots-of-unity argument of Mathlib's MulChar.finite (M. Stoll),
-- specialized to complex characters and applied directly to their evaluations.
local instance characterFinite (n : ℕ) : Finite (DirichletCharacter ℂ n) := by
  letI := Fintype.ofFinite (ZMod n)ˣ
  let f : DirichletCharacter ℂ n → (ZMod n)ˣ → rootsOfUnity (Fintype.card (ZMod n)ˣ) ℂ :=
    fun χ x => ⟨χ.toUnitHom x, by rw [mem_rootsOfUnity,← map_pow,pow_card_eq_one,map_one]⟩
  refine Finite.of_injective f ?_
  intro χ ψ he
  apply (toUnitHom_inj χ ψ).mp
  exact MonoidHom.ext fun x => congrArg Subtype.val (congrFun he x)

local instance indexedFinite (n : ℕ) : Fintype {χ : DirichletCharacter ℂ n // n ≠ 0 ∧ χ.IsPrimitive} := Fintype.ofFinite _

def zeros : Zeros Primitive where
  cond := Sigma.fst
  family Q := (range (⌊Q⌋₊ + 1)).sigma fun _ => univ
  cover := by
    intro Q χ h
    exact mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h)),mem_univ _⟩
  zero χ s := letI : NeZero χ.1 := ⟨χ.2.property.1⟩
              LFunction χ.2.val s = 0
  N χ σ := by
    letI : NeZero χ.1 := ⟨χ.2.property.1⟩
    exact if ∃ s : ℂ, LFunction χ.2.val s = 0 ∧ σ < s.re ∧ |s.im| ≤ 1 then 1 else 0
  lower := by
    intro χ σ z hz hr hi
    rw [if_pos ⟨z,hz,hr,hi⟩]

def primitive {n : ℕ} (χ : DirichletCharacter ℂ n) (h : n ≠ 0) : Primitive :=
  ⟨χ.conductor,χ.primitiveCharacter,conductor_ne_zero χ h,primitiveCharacter_isPrimitive χ⟩

theorem recover {n : ℕ} (χ : DirichletCharacter ℂ n) :
    changeLevel (conductor_dvd_level χ) χ.primitiveCharacter = χ :=
  (Classical.choose_spec (factorsThrough_conductor χ).choose_spec).symm

abbrev Ambient := ∀ n : ℕ, DirichletCharacter ℂ n

def inflate (Q : ℕ) {n : ℕ} (χ : DirichletCharacter ℂ n) : Ambient :=
  fun m => if h : Q ∣ m ∧ n ∣ m then changeLevel h.2 χ else 1

theorem inflate_primitive {n Q : ℕ} (χ : DirichletCharacter ℂ n) (hn : n ≠ 0) (hd : n ∣ Q) :
    inflate Q (primitive χ hn).2.val = inflate Q χ := by
  funext m
  change inflate Q χ.primitiveCharacter m = _
  by_cases h : Q ∣ m
  · have hm := hd.trans h
    rw [inflate,inflate,dif_pos ⟨h,(conductor_dvd_level χ).trans hm⟩,dif_pos ⟨h,hm⟩,
      changeLevel_trans _ (conductor_dvd_level χ) hm,recover]
  · simp [inflate,h]

theorem inflate_pair {Q : ℕ} (X Y : Twist) (hd : X.q*Y.q ∣ Q) :
    inflate Q (pairChar X.χ Y.χ) = inflate Q X.χ * inflate Q Y.χ := by
  funext m
  by_cases h : Q ∣ m
  · have hm := hd.trans h
    simp only [Pi.mul_apply,inflate,dif_pos (show Q ∣ m ∧ X.q*Y.q ∣ m from ⟨h,hm⟩),
      dif_pos (show Q ∣ m ∧ X.q ∣ m from ⟨h,(dvd_mul_right _ _).trans hm⟩),
      dif_pos (show Q ∣ m ∧ Y.q ∣ m from ⟨h,(dvd_mul_left _ _).trans hm⟩),pairChar,map_mul]
    rw [← changeLevel_trans,← changeLevel_trans]
  · simp [inflate,h]

theorem inflate_injective {Q : ℕ} (hq : Q ≠ 0) (X Y : Twist) (hx : X.q ∣ Q) (hy : Y.q ∣ Q)
    (he : inflate Q X.χ = inflate Q Y.χ) : X.value = Y.value := by
  letI : NeZero Q := ⟨hq⟩
  have h := congrFun he Q
  rw [inflate,inflate,dif_pos ⟨dvd_refl _,hx⟩,dif_pos ⟨dvd_refl _,hy⟩] at h
  have hd := Nat.lcm_dvd hx hy
  have hl : changeLevel (Nat.dvd_lcm_left X.q Y.q) X.χ =
      changeLevel (Nat.dvd_lcm_right X.q Y.q) Y.χ := by
    apply changeLevel_injective hd
    rw [← changeLevel_trans,← changeLevel_trans]
    exact h
  apply MixedCharacter.primitive_unique
  intro z h₁ h₂
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (MixedCharacter.lcm_coprime h₁ h₂)
  unfold Twist.value
  rw [← MixedCharacter.unit_cast X.χ (Nat.dvd_lcm_left _ _) hu,hl,
    MixedCharacter.unit_cast Y.χ (Nat.dvd_lcm_right _ _) hu]

variable {t : ℕ} (D : Fin t → Twist)
def common := (∏ i, (D i).q)^2
theorem common_pos : 0 < common D := pow_pos (prod_pos fun i _ => (D i).positive) _
theorem pair_dvd (i j : Fin t) : (D i).q * (D j).q ∣ common D := by
  rw [common,sq]
  exact mul_dvd_mul (dvd_prod_of_mem _ (mem_univ i)) (dvd_prod_of_mem _ (mem_univ j))

def products (hi : Function.Injective (fun i => (D i).value))
    (hs : ∀ i j, (D i).χ (-1) = (D j).χ (-1)) : Products zeros Ambient t where
  q i := (D i).q
  inj := fun i j e => hi (classification (D i) (D j) e (hs i j))
  pos i := (D i).positive
  original i := inflate (common D) (D i).χ
  distinct := by
    intro i j e
    have h := pair_dvd D i j
    exact hi (inflate_injective (common_pos D).ne' (D i) (D j)
      ((dvd_mul_right _ _).trans h) ((dvd_mul_left _ _).trans h) e)
  product i j := primitive (pairChar (D i).χ (D j).χ) (Nat.mul_pos (D i).positive (D j).positive).ne'
  lift χ := inflate (common D) χ.2.val
  induce i j := (inflate_primitive _ _ (pair_dvd D i j)).trans (inflate_pair _ _ (pair_dvd D i j))
  conductor i j := Nat.le_of_dvd (Nat.mul_pos (D i).positive (D j).positive)
    (conductor_dvd_level (pairChar (D i).χ (D j).χ))

structure Batch where
  F : Population
  count : ℕ
  pos : 0 < count
  twist : Fin count → Twist
  distinct : Function.Injective (fun i => (twist i).value)
  admissible : ∀ i, sign F (twist i) = 1
  continuation : ∀ i, Continued F (twist i)

namespace Batch
variable (b : Batch)
def single (i : Fin b.count) : Instance := ⟨b.F,b.twist i,b.continuation i⟩
def base := b.single ⟨0,b.pos⟩
def k := K b.base
def pair (i j : Fin b.count) (h : i ≠ j) : Pair :=
  ⟨b.F,b.twist i,b.twist j,fun e => h (b.distinct e),b.admissible i,b.admissible j,
    b.continuation i,b.continuation j⟩

def row : Products zeros Ambient b.count :=
  products b.twist b.distinct fun i j =>
    mul_left_cancel₀ (pow_ne_zero b.F.halfWeight (by norm_num : (-1:ℂ) ≠ 0))
      ((b.admissible i).trans (b.admissible j).symm)

theorem disk_free (i j : Fin b.count) (h : i ≠ j) {u : ℝ}
    (he : ¬ disk zeros u (b.row.product i j)) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    ∀ s : ℂ, ‖s-1‖ ≤ u →
      LFunction (analyticPair (b.pair i j h) P hp).ψ.primitiveCharacter s ≠ 0 :=
  fun s hs hz => he ⟨s,hz,hs⟩

open Filter Topology

theorem exceptional (b : ℕ → Batch) (tz : Density zeros)
    (hk : Tendsto (fun n => (b n).k) atTop atTop)
    (ht : Tendsto (fun n => ((b n).count : ℝ)) atTop atTop)
    {δ M θ : ℝ} (hd : δ < 1/2) (hθ : 0 < θ)
    (hq : ∀ᶠ n in atTop, ∀ i, (((b n).twist i).q:ℝ) ≤ M*(b n).k^δ) :
    Tendsto (fun n => (∑ i, (((b n).row.bad (radius θ (b n).k (b n).count) i).card : ℝ)) /
      ((b n).count : ℝ)^2) atTop (𝓝 0) :=
  exceptional_pairs (fun n => (b n).row) tz hk ht hd hθ hq

end Batch
end QuadraticTwists.Exceptions.ListCharacters
