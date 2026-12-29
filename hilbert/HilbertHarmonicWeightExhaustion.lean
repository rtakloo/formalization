import HilbertHarmonicPowerDensity
import Mathlib.Data.Pi.Interval
import Mathlib.Logic.Denumerable

/-! §22, lines 5057–5071. Exhaust all tuples of half-weights. Uniform
product cutoffs make the order of enumeration irrelevant, even for
sequences with repetitions or several bounded coordinates. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Filter QuadraticTwists.Moments
open scoped Classical
set_option maxHeartbeats 1800000

variable {V ι : Type} [Fintype V]
local notation "K" => (fun h : V → ℕ => ∏ j, 2*(h j:ℝ))

/-- A single coordinate is controlled by the product, without any
comparison of the different weights. -/
theorem harmonic_weight_coordinate (h : V → ℕ) (hh : ∀ j, 2 ≤ h j) (v : V) :
    2*(h v:ℝ) ≤ K h := by
  let f := fun j => 2*(h j:ℝ)
  have big (j : V) : 1 ≤ f j := by
    have hj : (2:ℝ) ≤ h j := by exact_mod_cast hh j
    dsimp [f]
    linarith
  have rem : 1 ≤ ∏ j ∈ univ.erase v, f j := by
    simpa only [prod_const_one] using prod_le_prod (s:=univ.erase v)
      (f:=fun _ => (1:ℝ)) (g:=f) (fun _ _ => zero_le_one) (fun j _ => big j)
  exact (le_mul_of_one_le_left (zero_le_one.trans (big v)) rem).trans_eq
    (prod_erase_mul univ f (mem_univ v))

theorem harmonic_weight_bounded (H : ℕ → V → ℕ) (hh : ∀ n j, 2 ≤ H n j)
    (inj : Function.Injective H) (B : ℝ) : {n | K (H n) ≤ B}.Finite := by
  obtain ⟨a,ha⟩ := exists_nat_gt B
  have small : (H ⁻¹' Set.Iic (fun _ : V => a)).Finite :=
    (Set.finite_Iic (fun _ : V => a)).preimage inj.injOn
  refine small.subset ?_
  intro n hn
  change K (H n) ≤ B at hn
  change H n ≤ fun _ : V => a
  intro j
  have bound := (harmonic_weight_coordinate (H n) (hh n) j).trans hn
  have lt : (H n j:ℝ) < a := by linarith [Nat.cast_nonneg (α:=ℝ) (H n j)]
  exact_mod_cast lt.le

/-- A bijective listing of the admissible tuples, in the input format
of the main packet estimates. -/
theorem harmonic_weight_exhaustion (V : Type) [Fintype V] [Nonempty V] :
    ∃ H : ℕ → V → ℕ, (∀ n j, 2 ≤ H n j) ∧
      Tendsto (fun n => ∏ j, 2*(H n j:ℝ)) atTop atTop ∧
      Function.Injective H ∧ ∀ h : V → ℕ, (∀ j, 2 ≤ h j) → ∃ n, H n = h := by
  obtain ⟨e⟩ := (nonempty_equiv_of_countable : Nonempty (ℕ ≃ (V → ℕ)))
  let H := fun n j => e n j + 2
  have hh : ∀ n j, 2 ≤ H n j := by intro n j; dsimp [H]; omega
  have inj : Function.Injective H := by
    intro n m eq
    apply e.injective
    funext j
    exact Nat.add_right_cancel (show e n j + 2 = e m j + 2 from congrFun eq j)
  refine ⟨H,hh,?_,inj,?_⟩
  · apply tendsto_atTop.2
    intro B
    obtain ⟨a,ha⟩ := (harmonic_weight_bounded H hh inj B).bddAbove
    filter_upwards [eventually_gt_atTop a] with n hn
    exact le_of_not_gt fun h =>
      not_le_of_gt hn (ha (show n ∈ {m | (∏ j, 2*(H m j:ℝ)) ≤ B} from h.le))
  intro h hmin
  refine ⟨e.symm (fun j => h j - 2),?_⟩
  funext j
  simp only [H,Equiv.apply_symm_apply,Nat.sub_add_cancel (hmin j)]

omit [Fintype V] in
theorem harmonic_weight_family (H : ℕ → V → ℕ) (inj : Function.Injective H)
    (ρ : ℕ → Finset ι) :
    ∃ ρ' : (V → ℕ) → Finset ι, ∀ n, ρ' (H n) = ρ n :=
  ⟨fun h => ρ (Function.invFun H h),fun n => congrArg ρ (Function.leftInverse_invFun inj n)⟩

/-- The finitely many exceptions to an eventual bound have bounded product. -/
theorem harmonic_weight_eventual (H : ℕ → V → ℕ) (P : ℕ → Prop)
    (he : ∀ᶠ n in atTop, P n) : ∃ B : ℝ, ∀ n, B ≤ K (H n) → P n := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp he
  obtain ⟨a,ha⟩ := ((Set.finite_Iio m).image (fun n => K (H n))).bddAbove
  refine ⟨a+1,fun n hn => hm n ?_⟩
  by_contra! lt
  have small : K (H n) ≤ a := ha ⟨n,lt,rfl⟩
  linarith

theorem harmonic_weight_threshold (H : ℕ → V → ℕ)
    (covers : ∀ h : V → ℕ, (∀ j, 2 ≤ h j) → ∃ n, H n = h)
    (P : (V → ℕ) → Prop) (he : ∀ᶠ n in atTop, P (H n)) :
    ∃ B : ℝ, ∀ h : V → ℕ, (∀ j, 2 ≤ h j) → B ≤ K h → P h := by
  obtain ⟨B,hB⟩ := harmonic_weight_eventual H (fun n => P (H n)) he
  refine ⟨B,?_⟩
  intro h hh
  obtain ⟨n,rfl⟩ := covers h hh
  exact hB n

/-- Every prescribed global phase occurs arbitrarily far out. Vary only
one half-weight and leave every other half-weight equal to two. -/
theorem harmonic_weight_phases [Nonempty V] {W : Type} (E : Finset W) (γ : W → Bool)
    (H : ℕ → V → ℕ) (covers : ∀ h : V → ℕ, (∀ j, 2 ≤ h j) → ∃ n, H n = h)
    (δ : ℝ) (hd : δ^2 = 1) :
    ∃ᶠ n in atTop, (∏ j, (-1:ℝ)^(H n j)) * (∏ w ∈ E, labelSign (γ w)) = δ := by
  let ε := ∏ w ∈ E, labelSign (γ w)
  have sq : ε ^ 2 = 1 := by
    unfold ε
    rw [← prod_pow]
    exact prod_eq_one fun _ _ => label_sign_square _
  obtain ⟨r,hr⟩ : ∃ r : ℕ, (-1:ℝ)^r = δ * ε := by
    rcases sq_eq_one_iff.mp (show (δ*ε)^2 = 1 by rw [mul_pow,hd,sq,one_mul]) with e|e
    · exact ⟨0,by rw [pow_zero,e]⟩
    exact ⟨1,by rw [pow_one,e]⟩
  by_contra bad
  obtain ⟨B,hB⟩ := harmonic_weight_eventual H _ (not_frequently.mp bad)
  obtain ⟨a,ha⟩ := exists_nat_gt B
  let v := Classical.arbitrary V
  let h := fun j => if j = v then 2*(a+1)+r else 2
  have hh (j) : 2 ≤ h j := by unfold h; split <;> omega
  have hv : h v = 2*(a+1)+r := if_pos rfl
  have large : B ≤ K h := by
    refine le_trans ?_ (harmonic_weight_coordinate h hh v)
    rw [hv]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) r]
  obtain ⟨n,hn⟩ := covers h hh
  apply hB n (by rwa [hn])
  rw [hn,prod_eq_single_of_mem (f:=fun j => (-1:ℝ)^(h j)) v (mem_univ v) (by
    intro j _ hj
    norm_num [h,hj]),hv,pow_add,pow_mul,show (-1:ℝ)^2 = 1 by norm_num,one_pow,one_mul,hr]
  change δ * ε * ε = δ
  rw [mul_assoc,← pow_two,sq,mul_one]

/-- Both a uniform product cutoff and a lower limit along every eligible
sequence escaping in product, with no monotonicity or distinctness condition. -/
def harmonicWeightDensity (P : (V → ℕ) → Prop) (q : ℝ)
    (s t : (V → ℕ) → Finset ι) : Prop :=
  (∀ r : ℝ, r < q → ∃ B : ℝ, ∀ h : V → ℕ, (∀ j, 2 ≤ h j) → B ≤ K h → P h →
    r < ((t h).card:ℝ)/(s h).card) ∧
  ∀ G : ℕ → V → ℕ, (∀ n j, 2 ≤ G n j) → Tendsto (fun n => K (G n)) atTop atTop →
    (∀ᶠ n in atTop, P (G n)) → q ≤ liminf (fun n => ((t (G n)).card:ℝ)/(s (G n)).card) atTop

theorem harmonic_weight_density (H : ℕ → V → ℕ)
    (covers : ∀ h : V → ℕ, (∀ j, 2 ≤ h j) → ∃ n, H n = h)
    (P : (V → ℕ) → Prop) (q : ℝ) (s t : (V → ℕ) → Finset ι)
    (sub : ∀ h, t h ⊆ s h)
    (density : harmonicEligibleDensity (P ∘ H) q (s ∘ H) (t ∘ H)) :
    harmonicWeightDensity P q s t := by
  have uniform (r : ℝ) (hr : r < q) :
      ∃ B : ℝ, ∀ h : V → ℕ, (∀ j, 2 ≤ h j) → B ≤ K h → P h →
        r < ((t h).card:ℝ)/(s h).card := by
    have ev := density.2 (q-r) (sub_pos.mpr hr)
    rw [sub_sub_cancel] at ev
    exact harmonic_weight_threshold H covers
      (fun h => P h → r < ((t h).card:ℝ)/(s h).card) ev
  refine ⟨uniform,?_⟩
  intro G hg hk hp
  refine le_of_not_gt fun bad => ?_
  obtain ⟨r,lo,hi⟩ := exists_between bad
  obtain ⟨B,hB⟩ := uniform r hi
  have upper : IsBoundedUnder (· ≤ ·) atTop
      (fun n => ((t (G n)).card:ℝ)/(s (G n)).card) :=
    isBoundedUnder_of ⟨1,fun n => div_le_one_of_le₀
      (by exact_mod_cast card_le_card (sub (G n))) (Nat.cast_nonneg _)⟩
  apply not_le_of_gt lo
  refine le_liminf_of_le upper.isCoboundedUnder_ge ?_
  filter_upwards [hk.eventually (eventually_ge_atTop B),hp] with n hn eligible
  exact (hB _ (hg n) hn eligible).le

/-- Transfer the size and three density conclusions of the main estimates
to a fixed family indexed by individual admissible weights. -/
theorem harmonic_weight_quarter (H : ℕ → V → ℕ)
    (covers : ∀ h : V → ℕ, (∀ j, 2 ≤ h j) → ∃ n, H n = h)
    (P : (V → ℕ) → Prop) (ρ : (V → ℕ) → Finset ι) (Z : ι → ℂ) (a b : ℝ) :
    let S := ρ ∘ H
    let L := fun n => K (H n)
    let Y := fun (_ : ℕ) => Z
    (∀ᶠ n in atTop, (S n).Nonempty ∧ a * L n ≤ (S n).card ∧ ((S n).card:ℝ) ≤ b * L n) →
    (∀ f : ℝ → ℝ, Tendsto f atTop atTop →
      harmonicEligibleDensity (P ∘ H) (1/4) S (harmonicFullEvent L (f ∘ L) S Y)) →
    (∀ e : ℝ, 0 < e → harmonicLogDensity (P ∘ H) (1/4) S Y L e) →
    (∃ B : ℝ, ∀ h : V → ℕ, (∀ j, 2 ≤ h j) → B ≤ K h →
      (ρ h).Nonempty ∧ a * K h ≤ (ρ h).card ∧ ((ρ h).card:ℝ) ≤ b * K h) ∧
    (∀ f : ℝ → ℝ, Tendsto f atTop atTop →
      harmonicWeightDensity P (1/4) ρ
        (fun h => (ρ h).filter fun i => centralThreshold (K h) (f (K h)) < ‖Z i‖)) ∧
    (∀ e : ℝ, 0 < e → harmonicWeightDensity P (1/4) ρ
      (fun h => (ρ h).filter fun i => Real.log (K h) ^ (-1/2-e) < ‖Z i‖)) ∧
    harmonicWeightDensity P (1/4) ρ (fun h => (ρ h).filter fun i => Z i ≠ 0) := by
  intro S L Y size full power
  refine ⟨harmonic_weight_threshold H covers
    (fun h => (ρ h).Nonempty ∧ a * K h ≤ (ρ h).card ∧ ((ρ h).card:ℝ) ≤ b * K h) size,
    fun f hf => ?_,fun e he => ?_,?_⟩
  · exact harmonic_weight_density H covers P _ ρ _ (fun _ => filter_subset _ _) (full f hf)
  · exact harmonic_weight_density H covers P _ ρ _ (fun _ => filter_subset _ _) (power e he).1
  exact harmonic_weight_density H covers P _ ρ _ (fun _ => filter_subset _ _) (power 1 one_pos).2

end QuadraticTwists.Hilbert.Hecke
