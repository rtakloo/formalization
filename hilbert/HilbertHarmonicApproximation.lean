import Mathlib.NumberTheory.NumberField.FinitePlaces
import HilbertHarmonic
import HilbertIdealTrace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! §28, lines 6687–6710. Use the unit ideal in WW separately
for each approximant and the fixed conductor majorant. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter Topology QuadraticTwists.Moments QuadraticTwists.Hilbert.Density
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F]
set_option maxHeartbeats 1300000

theorem harmonic_product_error {α : Type} (E : Finset α) (A J U : α → ℝ)
    {δ : ℝ} (ha : ∀ v ∈ E, |A v| ≤ 1)
    (hj : ∀ v ∈ E, |J v| ≤ 1) (hu : ∀ v ∈ E, U v = 0 ∨ U v = 1)
    (hs : ∀ v ∈ E, U v = 0 → A v = 0 ∧ J v = 0)
    (hd : ∀ v ∈ E, |A v - J v| ≤ δ) :
    |(∏ v ∈ E, A v) - ∏ v ∈ E, J v| ≤ (E.card:ℝ) * δ * ∏ v ∈ E, U v := by
  by_cases hz : ∃ v ∈ E, U v = 0
  · obtain ⟨v,hv,h0⟩ := hz
    rw [prod_eq_zero hv h0,prod_eq_zero hv (hs v hv h0).1,prod_eq_zero hv (hs v hv h0).2]
    simp
  rw [prod_eq_one (fun v hv => (hu v hv).resolve_left (fun h => hz ⟨v,hv,h⟩)),mul_one]
  clear hu hs hz
  induction E using Finset.induction_on with
  | empty => simp
  | @insert v E hv ih =>
    have sub : E ⊆ insert v E := subset_insert _ _
    have ih' := ih (fun w h => ha w (sub h)) (fun w h => hj w (sub h))
      (fun w h => hd w (sub h))
    have hJ : |∏ w ∈ E, J w| ≤ 1 := by
      rw [Finset.abs_prod]
      simpa using prod_le_prod (s:=E) (f:=fun w => |J w|) (g:=fun _ => (1:ℝ))
        (fun _ _ => abs_nonneg _) (fun w h => hj w (sub h))
    rw [prod_insert hv,prod_insert hv,card_insert_of_not_mem hv,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul]
    refine (abs_sub_le _ (A v * ∏ w ∈ E, J w) _).trans ?_
    rw [← mul_sub,← sub_mul,abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (ha v (mem_insert_self _ _))).trans ih')
      ((mul_le_of_le_one_right (abs_nonneg _) hJ).trans (hd v (mem_insert_self _ _)))

variable {S : Set (Ideal (𝓞 F))} {K : ℕ → ℝ} {s : ℕ → Finset ι}

theorem harmonic_ww_mass (hs : ∀ p ∈ S, p ≠ ⊤) (hk : Tendsto K atTop atTop)
    {v : ℕ → ι → ℝ} {B : ℝ}
    (tr : ∃ D : ℝ, ∀ᶠ k in atTop, ∃ a : ι → Ideal (𝓞 F) → ℝ,
      (∀ i ∈ s k, a i 1 = 1) ∧ WW S (K k) B D (s k) (v k) a) :
    Tendsto (fun k => ∑ i ∈ s k, v k i) atTop (𝓝 B) := by
  obtain ⟨D,hD⟩ := tr
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 11/4)).comp hk).const_mul D
  rw [mul_zero] at ht
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hD,hk.eventually (eventually_ge_atTop 1),ht.eventually_lt_const he] with k h hu hε
  obtain ⟨a,ha,ww⟩ := h
  have hw := ww 1 (by simp) (by simpa using hu) (fun p h hp => hs p h
    (top_unique (Ideal.dvd_iff_le.mp (by rwa [← Ideal.one_eq_top]))))
  rw [sum_congr rfl (g:=v k) (fun i hi => by rw [ha i hi,mul_one]),if_pos Ideal.one_eq_top,
    mul_one,map_one,Nat.cast_one,Real.one_rpow,mul_one,show (-3+1/4:ℝ) = -(11/4) by norm_num] at hw
  rw [Real.dist_eq]
  exact hw.trans_lt hε

theorem harmonic_approximation (hs : ∀ p ∈ S, p ≠ ⊤) (hk : Tendsto K atTop atTop)
    (E : Finset (FinitePlace F)) (d : ℕ → ι → ℝ) (hd : ∀ k, ∀ i ∈ s k, 0 ≤ d k i)
    (Ω : ℕ → Finset ι) (sub : ∀ k, Ω k ⊆ s k)
    (J U : ℕ → ι → FinitePlace F → ℝ) (A : ℕ → ℕ → ι → FinitePlace F → ℝ)
    (sel : ∀ k, ∀ i ∈ s k, (∏ v ∈ E, J k i v) = if i ∈ Ω k then 1 else 0)
    (δ : ℕ → ℝ) (he : ∀ n, 0 ≤ δ n) (ht : Tendsto δ atTop (𝓝 0))
    (localTests : ∀ n k, ∀ i ∈ s k, ∀ v ∈ E,
      (0 ≤ A n k i v ∧ A n k i v ≤ 1) ∧ |J k i v| ≤ 1 ∧
      (U k i v = 0 ∨ U k i v = 1) ∧
      (U k i v = 0 → A n k i v = 0 ∧ J k i v = 0) ∧ |A n k i v - J k i v| ≤ δ n)
    (b : FinitePlace F → ℝ) (m : ℕ → FinitePlace F → ℝ)
    (hm : ∀ v ∈ E, Tendsto (fun n => m n v) atTop (𝓝 (b v)))
    (hit : ℕ → ι → Prop) [∀ k, DecidablePred (hit k)] :
    let B := ∏ v ∈ E, b v
    let w := fun n k i => d k i * ∏ v ∈ E, A n k i v
    let major := fun k i => d k i * ∏ v ∈ E, U k i v
    (∃ B₀ D : ℝ, ∀ᶠ k in atTop, ∃ a : ι → Ideal (𝓞 F) → ℝ,
      (∀ i ∈ s k, a i 1 = 1) ∧ WW S (K k) B₀ D (s k) (major k) a) →
    (∀ n, ∃ D : ℝ, ∀ᶠ k in atTop, ∃ a : ι → Ideal (𝓞 F) → ℝ,
      (∀ i ∈ s k, a i 1 = 1) ∧ WW S (K k) (∏ v ∈ E, m n v) D (s k) (w n k) a) →
    Tendsto (fun k => ∑ i ∈ Ω k, d k i) atTop (𝓝 B) ∧
    ∀ (ε : ℝ) (σ : FinitePlace F → ℝ) (z : ℕ → FinitePlace F → ℝ),
    ε * (∏ v ∈ E, σ v) = 1 →
    (∀ v ∈ E, Tendsto (fun n => z n v) atTop (𝓝 (σ v * b v))) →
    let plus := fun n => (∏ v ∈ E, m n v) + ε * (∏ v ∈ E, z n v)
    (∀ θ : ℝ, 0 < θ → θ < 1/3 → ∀ n, ∃ x : ℕ → ι → ℝ,
      Tendsto (fun k => ∑ i ∈ s k, w n k i * x k i) atTop (𝓝 (plus n)) ∧
      Tendsto (fun k => ∑ i ∈ s k, w n k i * x k i ^ 2) atTop (𝓝 (2*plus n*(1+θ)/θ)) ∧
      Tendsto (fun k => ∑ i ∈ s k, w n k i * (if hit k i then 0 else |x k i|)) atTop (𝓝 0)) →
    Lower (fun k => ∑ i ∈ (Ω k).filter (hit k), d k i) (B/4) := by
  intro B w major hmajor hww
  obtain ⟨B₀,htr⟩ := hmajor
  have bound := (harmonic_ww_mass hs hk htr).eventually_lt_const (show B₀ < B₀+1 by linarith)
  let I := fun k i => if i ∈ Ω k then (1:ℝ) else 0
  have cut : Nonempty (Cutoff s d I (fun n k i => ∏ v ∈ E, A n k i v)) := by
    refine ⟨⟨fun k i => ∏ v ∈ E, U k i v,fun n => (E.card:ℝ)*δ n,B₀+1,hd,?_,
      fun n => mul_nonneg (by positivity) (he n),?_,bound.mono (fun _ h => h.le)⟩⟩
    · intro n k i hi
      have h := localTests n k i hi
      unfold I
      rw [← sel k i hi]
      exact harmonic_product_error E (A n k i) (J k i) (U k i)
        (fun v hv => by rw [abs_of_nonneg (h v hv).1.1]; exact (h v hv).1.2)
        (fun v hv => (h v hv).2.1) (fun v hv => (h v hv).2.2.1)
        (fun v hv => (h v hv).2.2.2.1) (fun v hv => (h v hv).2.2.2.2)
    · simpa only [mul_zero] using ht.const_mul (E.card:ℝ)
  have H := cut.some
  have lim : Tendsto (fun n => ∏ v ∈ E, m n v) atTop (𝓝 B) :=
    tendsto_finset_prod E hm
  have selected (k : ℕ) : (s k).filter (fun i => i ∈ Ω k) = Ω k := by
    ext i
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨sub k h,h⟩⟩
  constructor
  · have h := H.mass lim (fun n => harmonic_ww_mass hs hk (hww n))
    simpa only [I,mul_ite,mul_one,mul_zero,← sum_filter,selected] using h
  intro ε σ z sign hz plus fixed
  have hp : Tendsto plus atTop (𝓝 (2*B)) := by
    have h := lim.add ((tendsto_finset_prod E hz).const_mul ε)
    rw [prod_mul_distrib,← mul_assoc,sign,one_mul] at h
    simpa only [plus,B,two_mul] using h
  have Hhit := H.event hit (by norm_num : (0:ℝ) < 1/3) hp (by
    intro θ hθ hu n
    obtain ⟨x,h1,h2,h0⟩ := fixed θ hθ hu n
    exact fixed_test s (w n) x hit hθ
      (fun k i hi => mul_nonneg (hd k i hi)
        (prod_nonneg fun v hv => (localTests n k i hi v hv).1.1)) h1 h2 h0)
  rw [show B*(1/3)/(1+1/3) = B/4 by ring] at Hhit
  intro p h
  filter_upwards [Hhit p h] with k hk'
  rw [← selected k]
  refine hk'.trans_eq ?_
  rw [sum_filter,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ Ω k <;> simp [I,hi]

end QuadraticTwists.Hilbert.Hecke
