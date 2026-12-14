import QuadraticTwists.SpanTrace
import QuadraticTwists.CountingWindows

/-! # Theorem 19.2 with bounded codimension throughout 0 < α < 1/2 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.PrimeSpan
open Finset Filter Topology Sieve TraceError Gaussian Real Span
open Transfer hiding c
open LogTilt Intervals MeasureTheory
open scoped Classical

/-- Weak dyadic prime number theorem, independent of the twists and the weight. -/
def DyadicPrimes : Prop :=
  ∀ b : ℝ, b < 1 → ∀ᶠ x : ℝ in atTop, x^b ≤ ((band x).card:ℝ)

def selected (R : Pair) (h : ℝ) :=
  univ.filter fun t => Instance.scale (first R) h ≤ min (central (first R) t) (central (second R) t)

variable (U : ℕ → Pair) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (d : MixedInput.AdditiveDavenport)
    (hw : Tendsto (fun k => K (first (U k))) atTop atTop)
    (h₁ : ∀ k, (U k).D₁ = (U 0).D₁) (h₂ : ∀ k, (U k).D₂ = (U 0).D₂)
    (hω : ∀ k t, 0 < weight (U k).F t) (D : Ramanujan) (M : MethodOfMoments)
    (h : ℕ → ℝ) (hh : Tendsto h atTop atTop)
    (hn₁ : CentralNonnegative (Joint.left U)) (hn₂ : CentralNonnegative (Joint.right U))

def rows (α : ℝ) (k : ℕ) :=
  row (U k) (h k) (K (first (U k))^α) D (hω k)

include H hn₁ hn₂ in
theorem selected_eq (α : ℝ) :
    ∀ᶠ k in atTop, (rows U hω D h α k).good = selected (U k) (h k) := by
  filter_upwards [hn₁,hn₂] with k hk hk'
  ext t
  have hx : ‖(U k).X.central t‖ = central (first (U k)) t := by
    change ‖(first (U k)).X.central t‖ = _
    rw [← FirstMoment.center_real H.first (first (U k)) (U k).admissible₁ t,
      Complex.norm_real,Real.norm_eq_abs]
    exact abs_of_nonneg (hk t)
  have hy : ‖(U k).Y.central t‖ = central (second (U k)) t := by
    change ‖(second (U k)).X.central t‖ = _
    rw [← FirstMoment.center_real H.first (second (U k)) (U k).admissible₂ t,
      Complex.norm_real,Real.norm_eq_abs]
    exact abs_of_nonneg (hk' t)
  simp only [rows,Span.Row.good,row,selected,mem_filter,hx,hy]

include E H F d hw h₁ h₂ M hh

theorem bounded_loss {α : ℝ} (ha : α < 1/2) :
    ∀ᶠ k in atTop, ((band (K (first (U k))^α)).card:ℝ) -
      (rows U hω D h α k).dimension ≤ 32*10^16 := by
  filter_upwards [ray_mass U E H F d hw h₁ h₂ hω D M h hh (fun k => K (first (U k))^α),
    short_trace (Joint.left U) H.first.petersson hw ha] with k hm ht
  obtain ⟨e,he,hs,hg⟩ := ht
  let X := K (first (U k))^α
  have hp : (0:ℝ) < 1/(8*10^16:ℝ) := by norm_num
  refine ((rows U hω D h α k).mass_codimension (primeAt X)
    (fun i => (primeAt_spec X i).1) (primeAt_injective X) (eigen (U k).F)
    (hp.trans_le hm) (fun t => prime_identity H.hecke (U k).F t X) he hs hg).trans ?_
  exact (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) hp hm).trans (by norm_num)

include hn₁ hn₂
theorem theorem_19_2 (P : DyadicPrimes) {α : ℝ} (ha : 0 < α) (ha' : α < 1/2)
    {β : ℝ} (hb : β < 1) :
    ∀ᶠ k in atTop, (rows U hω D h α k).good = selected (U k) (h k) ∧
      β * ((band (K (first (U k))^α)).card:ℝ) ≤ (rows U hω D h α k).dimension := by
  have hx := (tendsto_rpow_atTop ha).comp hw
  have hy := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp hx
  filter_upwards [bounded_loss U E H F d hw h₁ h₂ hω D M h hh ha',
    selected_eq U H hω D h hn₁ hn₂ α,hx.eventually (P (1/2) (by norm_num)),
    hy.eventually (eventually_ge_atTop (32*10^16/(1-β)))] with k hl he hp ht
  simp only [Function.comp_apply] at hp ht
  exact ⟨he,by linarith only [hl,(div_le_iff₀ (sub_pos.mpr hb)).mp (ht.trans hp)]⟩

include hω D
theorem span_count (P : DyadicPrimes) {γ : ℝ} (hg : γ < 1/2) :
    ∀ᶠ k in atTop, K (first (U k))^γ ≤ ((selected (U k) (h k)).card:ℝ) := by
  obtain ⟨α,ha,ha'⟩ := exists_between (max_lt hg (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨ha₁,ha₀⟩ := max_lt_iff.mp ha
  obtain ⟨b,hb,hb'⟩ := exists_between ((div_lt_one ha₀).mpr ha₁)
  have hx := (tendsto_rpow_atTop ha₀).comp hw
  have hy := (tendsto_rpow_atTop (sub_pos.mpr ((div_lt_iff₀ ha₀).mp hb))).comp hw
  filter_upwards [theorem_19_2 U E H F d hw h₁ h₂ hω D M h hh hn₁ hn₂ P ha₀ ha'
    (by norm_num : (1:ℝ)/2 < 1),hx.eventually (P b hb'),hy.eventually (eventually_ge_atTop 2)]
    with k hs hp ht
  simp only [Function.comp_apply] at hp ht
  let w := K (first (U k))
  have hw0 : 0 < w := one_pos.trans (weight_gt _)
  change 2 ≤ w^(b*α-γ) at ht
  rw [rpow_sub hw0,mul_comm b,le_div_iff₀ (by positivity),rpow_mul hw0.le] at ht
  rw [← hs.1]
  refine le_trans ?_ (hs.2.trans (Nat.cast_le.mpr (rows U hω D h α k).dimension_le_count))
  linarith only [ht.trans hp]

/-- The final count in Theorem 19.2 uses the joint law independently of the span. -/
theorem linear_count {L : ∀ k, Fin (U k).F.d → ℝ} {A : ℤ → ℝ}
    (heich : EichlerSelberg (fun k => (U k).F) A)
    (hsym : SymmetricSquare (fun k => (U k).F) L) :
    ∀ᶠ k in atTop, K (first (U k))/(384*10^16) ≤ ((selected (U k) (h k)).card:ℝ) := by
  letI := satoTate_probability
  have ht := theorem_1_2 U E H F d hw h₁ h₂ D M hn₁ hn₂ (Set.Ioi 0) (Set.Ioi 0)
    (by infer_instance) (by infer_instance) isOpen_Ioi isOpen_Ioi hω heich hsym
    ∅ (by simp) (fun _ => 1) continuous_const (fun _ => zero_le_one)
  have hden : ∀ z, cubeDensity ∅ z = 1 := by simp [cubeDensity]
  simp [hden,normal_half] at ht
  let T := fun k => centralWindow (U k) (Set.Ioi 0) (Set.Ioi 0)
  let g := fun k => ∑ _i ∈ T k, 1 / ((U k).F.d:ℝ)
  have ht' : 1/2 * (1/2) / 10^16 ≤ liminf g atTop := by simpa [g,T] using ht
  have hu : ∀ᶠ k in atTop, g k ≤ 1 := by
    refine Eventually.of_forall fun k => ?_
    have hd : 0 < ((U k).F.d:ℝ) := by exact_mod_cast (U k).F.positive
    simp only [g,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    exact (div_le_one hd).mpr (Nat.cast_le.mpr (card_le_univ _ |>.trans (by simp)))
  have hl : ∀ᶠ k in atTop, 1/(8*10^16:ℝ) < g k :=
    (le_liminf_iff (isBoundedUnder_of_eventually_le hu).isCoboundedUnder_ge
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall (show ∀ k, 0 ≤ g k from
        fun k => sum_nonneg fun i _ => by positivity)))).mp ht' _ (by norm_num)
  have hd := dimension (from_formulas (Joint.left U) H.first.petersson hw hω heich hsym)
  filter_upwards [hl,hd.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1),
    selected_eq U H hω D h hn₁ hn₂ 0,hh.eventually (eventually_ge_atTop 0),
    hw.eventually (eventually_ge_atTop 2)] with k hk hd' he hh' hw'
  have hsub : T k ⊆ selected (U k) (h k) := by
    rw [← he]
    intro t ht
    obtain ⟨_,hn,hx,hn',hy⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_univ _,le_min (above (first (U k)) t hh' hn hx)
      (above (second (U k)) t hh' hn' hy)⟩
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card hsub))
  have hd0 : 0 < ((U k).F.d:ℝ) := by exact_mod_cast (U k).F.positive
  simp only [g,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at hk
  change 1/2 < 12/(K (first (U k))-1)*((U k).F.d:ℝ) at hd'
  rw [div_mul_eq_mul_div] at hd'
  linarith only [hw',(lt_div_iff₀ hd0).mp hk,(lt_div_iff₀ (by linarith only [hw'] :
    0 < K (first (U k))-1)).mp hd']

end QuadraticTwists.Arithmetic.Joint.PrimeSpan
