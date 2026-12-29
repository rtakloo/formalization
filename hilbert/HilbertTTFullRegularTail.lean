import HilbertTTRegularTail
import HilbertTTExceptionalGrowth
import HilbertTTShiftProduct

/-! §27, v1 lines 6196–6206. Insert the exceptional orbital factors
before absolute summation. Keep all pairs in the shell straddling K^6.
The same dual coefficient applies to every retained and discarded box. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation FractionalIdeal MeasureTheory Boxes
open scoped Classical nonZeroDivisors ENNReal
attribute [local instance] localMeas localBorel localProper
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "d" => Fintype.card (InfinitePlace F)
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
local notation "D" => (Ideal (𝓞 F))⁰
local notation "Sh" => ttShape V
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000

theorem tt_retained_pairs (T K : ℝ) (P : F × F → Prop)
    (s : ℕ → Finset (Sh × Sh)) (p : ℕ → Sh × Sh → Finset (F × F))
    (hp : ∀ n i x, x ∈ p n i ↔ P x ∧ ttPartitionKey T x = (n,i))
    (hs : ∀ x, P x → (ttPartitionKey T x).2 ∈ s (ttPartitionKey T x).1) :
    ∃ r : Finset (F × F), ∀ x, x ∈ r ↔ P x ∧ 2^(ttPartitionKey T x).1 ≤ K^6 := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (K^6) (by norm_num : (1:ℝ) < 2)
  refine ⟨((range N).filter (fun n => (2:ℝ)^n ≤ K^6)).biUnion
    (fun n => (s n).biUnion (p n)),?_⟩
  intro x
  simp only [mem_biUnion,mem_filter,mem_range,hp]
  constructor
  · rintro ⟨n,⟨_,hn⟩,i,_,hx,hk⟩
    exact ⟨hx,by rw [hk]; exact hn⟩
  rintro ⟨hx,hk⟩
  refine ⟨_,⟨?_,hk⟩,_,hs x hx,hx,rfl⟩
  by_contra! hn
  exact (not_lt_of_ge (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn)) (hk.trans_lt hN)

theorem tt_retained_error (K T M : ℝ) (P : F × F → Prop) (g : F × F → ℂ)
    (r : Finset (F × F)) (hr : ∀ x, x ∈ r ↔ P x ∧ 2^(ttPartitionKey T x).1 ≤ K^6)
    (hg : Summable g) (hz : ∀ x, ¬P x → g x = 0)
    (ht : (∑' x, if K^6 < 2^(ttPartitionKey T x).1 then ‖g x‖ else 0) ≤ M/K) :
    ‖(∑' x, g x) - ∑ x ∈ r, g x‖ ≤ M/K := by
  let q := (↑r : Set (F × F)).indicator g
  have hq : (∑' x, q x) = ∑ x ∈ r, g x := by
    have hzq (x) (hx : x ∉ r) : q x = 0 := Set.indicator_of_not_mem (show x ∉ (↑r : Set (F × F)) from hx) g
    rw [tsum_eq_sum (s:=r) hzq]
    exact sum_congr rfl fun x hx => Set.indicator_of_mem hx _
  have hi : Summable q := hg.indicator _
  rw [← hq,← hg.tsum_sub hi]
  refine (norm_tsum_le_tsum_norm (hg.sub hi).norm).trans (le_trans (le_of_eq ?_) ht)
  apply tsum_congr
  intro x
  simp only [Pi.sub_apply,q,Set.indicator,Finset.mem_coe,hr]
  by_cases hx : P x
  · by_cases hk : 2^(ttPartitionKey T x).1 ≤ K^6
    · simp [hx,hk,not_lt.mpr hk]
    simp [hx,hk,lt_of_not_ge hk]
  simp [hx,hz x hx]

variable (μ : Measure ℝˣ) [μ.IsHaarMeasure]
    (hm : μ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (E : Finset (FinitePlace F)) (f : LocalTests F) (ν : ∀ w : E, Measure (fieldAt w.val)ˣ)
    [∀ w : E, (ν w).IsHaarMeasure] (mass : ∀ w : E, ν w (Units.val ⁻¹' unitShell w.val) = 1)
include hm mass

theorem tt_full_regular_tail (S : Set (Ideal (𝓞 F))) (C L : Ideal (𝓞 F))
    (hc : C ≠ 0) (hl : L ≠ 0) (H : ℝ) (hH : 1 ≤ H) :
    let I := (1:J)/(L:J)
    ∃ M : ℝ, 0 < M ∧ ∀ (T : ℝ) (h : V → ℕ), 1 ≤ T → (∀ v, 2 ≤ h v) →
    let Y := T^(1/(d:ℝ))
    let K := ∏ v, 2*(h v:ℝ)
    T ≤ K^(2/3:ℝ) →
    ∀ P : F × F → Prop, (∀ x, P x →
      x.1 ∈ groupOf I ∧ x.2 ∈ groupOf I ∧ x.1 ≠ 0 ∧ x.2 ≠ 0 ∧
      ∀ v, Y/H ≤ a₀ (x.1+x.2) v ∧ a₀ (x.1+x.2) v ≤ H*Y) →
    ∃ r : Finset (F × F), (∀ x, x ∈ r ↔ P x ∧ 2^(ttPartitionKey T x).1 ≤ K^6) ∧
    ∀ A : F → ℂ, (∀ x, ‖A x‖ ≤ 1) →
      let u := fun x : F × F => A (x.1+x.2) * ttStrataValue E f ν x.1 x.2
      let g := (setOf P).indicator (ttRegularWeighted S C μ h T u)
      Summable (fun x => ‖g x‖) ∧ Summable g ∧ (∑' x, ‖g x‖) ≤ M*K ∧
      (∑' x, if K^6 < 2^(ttPartitionKey T x).1 then ‖g x‖ else 0) ≤ M/K ∧
      ‖(∑' x, g x) - ∑ x ∈ r, g x‖ ≤ M/K := by
  intro I
  obtain ⟨B,hB,hg⟩ := tt_exceptional_growth I E f ν mass (1/128) (by norm_num)
  obtain ⟨M,hM,htail⟩ := tt_regular_tail μ hm S C L hc hl H B hH hB
  refine ⟨M,hM,?_⟩
  intro T h ht hh Y K htk P hP
  obtain ⟨s,p,hp,hs,hu⟩ := htail T h ht hh htk P hP
  obtain ⟨r,hr⟩ := tt_retained_pairs T K P s p hp hs
  refine ⟨r,hr,?_⟩
  intro A hA u g
  have hb (x) (hx : P x) :
      ‖u x‖ ≤ B*(T*ttShapeStretch T (ttPartitionKey T x).2)^(1/128:ℝ) := by
    obtain ⟨hz,hw,hz0,hw0,_⟩ := hP x hx
    unfold u
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hA _)).trans ?_
    exact hg T (fun v => side ((ttSignedIndex x.1).1 v)) (fun v => side ((ttSignedIndex x.2).1 v))
      _ _ ht hz hw hz0 hw0 (fun v => (((tt_signed_index_iff _ hz0 _).mp rfl v).1).2)
        (fun v => (((tt_signed_index_iff _ hw0 _).mp rfl v).1).2)
  obtain ⟨ha,hb',_,hc',hd⟩ := hu u hb
  exact ⟨ha,hb',hc',hd,tt_retained_error K T M P g r hr hb'
    (fun _ hx => Set.indicator_of_not_mem hx _) hd⟩

theorem tt_dual_regular_tail (S : Set (Ideal (𝓞 F))) (c L : Ideal (𝓞 F))
    (hc : c ≠ 0) (hl : L ≠ 0) (H : ℝ) (hH : 1 ≤ H) :
    let I := (1:J)/(L:J)
    ∃ M : ℝ, 0 < M ∧ ∀ (T X : ℝ) (h : V → ℕ), 1 ≤ T → (∀ v, 2 ≤ h v) →
    let Y := T^(1/(d:ℝ))
    let K := ∏ v, 2*(h v:ℝ)
    T ≤ K^(2/3:ℝ) →
    ∀ (C : D → Ideal (𝓞 F)) (α : D → F),
      (∀ m, spanSingleton (𝓞 F)⁰ (α m) = (↑(C m * m.val):J)) →
      (∀ m, ttInBlock C c E T X m → ∀ v, Y/H ≤ a₀ (α m) v ∧ a₀ (α m) v ≤ H*Y) →
    let P := fun x : F × F => x.1 ∈ groupOf I ∧ x.2 ∈ groupOf I ∧ x.1 ≠ 0 ∧ x.2 ≠ 0 ∧
      ∃ m, ttInBlock C c E T X m ∧ α m = x.1+x.2
    ∃ r : Finset (F × F), (∀ x, x ∈ r ↔ P x ∧ 2^(ttPartitionKey T x).1 ≤ K^6) ∧
    ∀ U : D → ℂ, ∃ A : F → ℂ, (∀ x, ‖A x‖ ≤ 1) ∧
      (∀ x, A x ≠ 0 → ∃ m, ttInBlock C c E T X m ∧ α m = x) ∧
      (∀ m, ttInBlock C c E T X m → A (α m) = ttDualWeight T m (U m)) ∧
      (∀ s : Finset D, (∀ m ∈ s, ttInBlock C c E T X m) →
        (∑ m ∈ s, A (α m) * U m) = ((T * ∑ m ∈ s, ‖U m‖ / (Ideal.absNorm m.val:ℝ) : ℝ) : ℂ)) ∧
      let u := fun x : F × F => A (x.1+x.2) * ttStrataValue E f ν x.1 x.2
      let g := (setOf P).indicator (ttRegularWeighted S c μ h T u)
      Summable (fun x => ‖g x‖) ∧ Summable g ∧ (∑' x, ‖g x‖) ≤ M*K ∧
      (∑' x, if K^6 < 2^(ttPartitionKey T x).1 then ‖g x‖ else 0) ≤ M/K ∧
      ‖(∑' x, g x) - ∑ x ∈ r, g x‖ ≤ M/K := by
  intro I
  obtain ⟨M,hM,hfull⟩ := tt_full_regular_tail μ hm E f ν mass S c L hc hl H hH
  refine ⟨M,hM,?_⟩
  intro T X h ht hh Y K htk C α hg ha P
  obtain ⟨r,hr,hA⟩ := hfull T h ht hh htk P (by
    rintro x ⟨hz,hy,hz0,hy0,m,hb,he⟩
    refine ⟨hz,hy,hz0,hy0,?_⟩
    rw [← he]
    exact ha m hb)
  refine ⟨r,hr,?_⟩
  intro U
  obtain ⟨A,h1,h2,h3,h4⟩ := tt_shift_product C α c E T X hc ht hg U
  exact ⟨A,h1,fun x hx => (h2 x hx).1,h3,h4,hA A h1⟩

end QuadraticTwists.Hilbert.Hecke
