import HilbertTTRegularBoxCost
import HilbertTTPartitionTail

/-! §27, v1 lines 6196–6206. Absolute summation of the calibrated
projector products with the two divisor functions. Reserve 1/128
of the stretch exponent for the exceptional multiplier. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation FractionalIdeal MeasureTheory Boxes
open scoped Classical nonZeroDivisors ENNReal
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "d" => Fintype.card (InfinitePlace F)
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
local notation "Sh" => ttShape V
set_option maxHeartbeats 1700000

theorem tt_growth_identity (q N X : ℝ) (hn : 0 ≤ N) (hx : 0 < X) :
    X^(1/128:ℝ) * (q*(N*X)^(3/256:ℝ) * (q*(N*X)^(3/256:ℝ))) =
      (q*N^(3/256:ℝ)*X^(1/64:ℝ)) * (q*N^(3/256:ℝ)*X^(1/64:ℝ)) := by
  rw [Real.mul_rpow hn hx.le]
  have he : X^(1/128:ℝ) * (X^(3/256:ℝ) * X^(3/256:ℝ)) =
      X^(1/64:ℝ) * X^(1/64:ℝ) := by
    rw [← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_add hx]
    norm_num
  linear_combination (q*N^(3/256:ℝ))^2 * he

variable (μ : Measure ℝˣ) [μ.IsHaarMeasure]
    (hm : μ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
include hm

theorem tt_regular_growth_cost (S : Set (Ideal (𝓞 F))) (C L : Ideal (𝓞 F))
    (hc : C ≠ 0) (hl : L ≠ 0) (H E : ℝ) (hH : 1 ≤ H) (he : 0 < E) :
    let I := (1:J)/(L:J)
    ∃ M : ℝ, 0 < M ∧
    ∀ (T : ℝ) (n : ℕ) (h : V → ℕ) (i : Sh × Sh) (s : Finset (F × F)) (u : F × F → ℂ),
    1 ≤ T → (∀ v, 2 ≤ h v) →
    let Y := T^(1/(d:ℝ))
    let K := ∏ v, 2*(h v:ℝ)
    (∀ p ∈ s, ttPartitionKey T p = (n,i) ∧
      p.1 ∈ groupOf I ∧ p.2 ∈ groupOf I ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
      (∀ v, Y/H ≤ a₀ (p.1+p.2) v ∧ a₀ (p.1+p.2) v ≤ H*Y) ∧
      ‖u p‖ ≤ E*(T*ttShapeStretch T (ttPartitionKey T p).2)^(1/128:ℝ)) →
    (∑ p ∈ s, ‖ttRegularWeighted S C μ h T u p‖)^4*K^2*((2:ℝ)^n)^2 ≤ M^4*T^6*(T*2^n)^(1/8:ℝ) := by
  intro I
  obtain ⟨B,c,hB,hc',hb⟩ := tt_regular_box_cost μ hm S C L hc hl H hH
  let N := 2^d * (Ideal.absNorm L:ℝ)
  let q := divisorCost F (3/256)
  let A := ((2*H^2)^2*(2*H)^6*(32*Real.pi^2)^2)^d
  have hn : 0 ≤ N := by unfold N; positivity
  have hq : 0 ≤ q := by unfold q divisorCost lossBase; positivity
  obtain ⟨M,hM,hR⟩ := tt_regular_round (E*B) c A (q*N^(3/256:ℝ)) 1 hc'
    (by unfold A; positivity) (by positivity) zero_le_one
  refine ⟨M,hM,?_⟩
  intro T n h i s u ht hh Y K hs
  rcases s.eq_empty_or_nonempty with rfl|hne
  · simp only [sum_empty,zero_pow (by decide : 4 ≠ 0),zero_mul]
    positivity
  let D := ttShapeStretch T i
  obtain ⟨p,hp⟩ := hne
  obtain ⟨_,hd,hu⟩ := (tt_partition_key_iff T p n i).mp (hs p hp).1
  have ht0 := zero_lt_one.trans_le ht
  have hd0 : 0 < D := lt_of_lt_of_le (by positivity) hd
  let X := T*D
  have hx : 0 < X := mul_pos ht0 hd0
  let Z := E*X^(1/128:ℝ)
  have hz : 0 < Z := by unfold Z; positivity
  let g := fun p => u p / (Z:ℂ)
  have hcost := hb T (3/256) h (fun v => side (i.1.1 v)) (fun v => side (i.2.1 v))
    s g ht (by norm_num) hh
  let Q := q*(N*X)^(3/256:ℝ)
  let R := fun u => ∑ p ∈ s, ‖ttRegularWeighted S C μ h T u p‖
  have h0 : R g ^4*K^2*D^2*c^2 ≤ B^4*(Q*Q)^4*A*T^6 := by
    apply hcost
    intro x hxs
    obtain ⟨hk,ha,hw,ha0,hw0,hα,hU⟩ := hs x hxs
    have hi := ((tt_partition_key_iff T x n i).mp hk).1
    refine ⟨ha,hw,ha0,hw0,hα,fun v =>
      ((tt_signed_index_iff _ ha0 _).mp (congrArg Prod.fst hi) v).1,fun v =>
      ((tt_signed_index_iff _ hw0 _).mp (congrArg Prod.snd hi) v).1,?_⟩
    rw [hk] at hU
    unfold g
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz]
    exact (div_le_one hz).mpr hU
  have h1 : R u = Z * R g := by
    unfold R
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    have h2 : ttRegularWeighted S C μ h T g x = ttRegularWeighted S C μ h T u x / Z := by
      unfold ttRegularWeighted g
      dsimp only
      ring
    rw [h2,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz,mul_div_cancel₀ _ hz.ne']
  apply hR (R u^4*K^2) T D (2^n) (by positivity) ht0 (by positivity) hd hu.le
  rw [one_mul,h1]
  calc
    _ = Z^4 * (R g^4*K^2*D^2*c^2) := by ring
    _ ≤ Z^4 * (B^4*(Q*Q)^4*A*T^6) := mul_le_mul_of_nonneg_left h0 (by positivity)
    _ = (E*B)^4 * (X^(1/128:ℝ)*(Q*Q))^4 * A * T^6 := by unfold Z; ring
    _ = _ := by unfold Q; rw [tt_growth_identity q N X hn hx]

theorem tt_regular_tail (S : Set (Ideal (𝓞 F))) (C L : Ideal (𝓞 F))
    (hc : C ≠ 0) (hl : L ≠ 0) (H E : ℝ) (hH : 1 ≤ H) (he : 0 < E) :
    let I := (1:J)/(L:J)
    ∃ M : ℝ, 0 < M ∧ ∀ (T : ℝ) (h : V → ℕ), 1 ≤ T → (∀ v, 2 ≤ h v) →
    let Y := T^(1/(d:ℝ))
    let K := ∏ v, 2*(h v:ℝ)
    T ≤ K^(2/3:ℝ) →
    ∀ P : F × F → Prop, (∀ x, P x →
      x.1 ∈ groupOf I ∧ x.2 ∈ groupOf I ∧ x.1 ≠ 0 ∧ x.2 ≠ 0 ∧
      ∀ v, Y/H ≤ a₀ (x.1+x.2) v ∧ a₀ (x.1+x.2) v ≤ H*Y) →
    ∃ (s : ℕ → Finset (Sh × Sh)) (p : ℕ → Sh × Sh → Finset (F × F)),
      (∀ n i x, x ∈ p n i ↔ P x ∧ ttPartitionKey T x = (n,i)) ∧
      (∀ x, P x → (ttPartitionKey T x).2 ∈ s (ttPartitionKey T x).1) ∧
      ∀ u : F × F → ℂ, (∀ x, P x →
        ‖u x‖ ≤ E*(T*ttShapeStretch T (ttPartitionKey T x).2)^(1/128:ℝ)) →
      let f := (setOf P).indicator (ttRegularWeighted S C μ h T u)
      Summable (fun x => ‖f x‖) ∧ Summable f ∧
      HasSum (fun n => ∑ i ∈ s n, ∑ x ∈ p n i, f x) (∑' x, f x) ∧
      (∑' x, ‖f x‖) ≤ M*K ∧
      (∑' x, if K^6 < 2^(ttPartitionKey T x).1 then ‖f x‖ else 0) ≤ M/K := by
  intro I
  obtain ⟨B,hB,hcost⟩ := tt_regular_growth_cost μ hm S C L hc hl H E hH he
  obtain ⟨M,hM,hpart⟩ := tt_partition_tail I B hB
  refine ⟨M,hM,?_⟩
  intro T h ht hh Y K htk P hP
  have hk : 1 ≤ K := by
    unfold K
    simpa only [prod_const_one] using prod_le_prod (s:=univ) (f:=fun _ : V => (1:ℝ))
      (g:=fun v => 2*(h v:ℝ)) (fun _ _ => zero_le_one) (fun v _ => by
        have hv : 2 ≤ (h v:ℝ) := by exact_mod_cast hh v
        change (1:ℝ) ≤ 2 * (h v:ℝ)
        linarith)
  obtain ⟨s,p,hp,hs,hf⟩ := hpart K T hk ht htk P (by
    intro x hx
    obtain ⟨a,b,c,e,_⟩ := hP x hx
    exact ⟨a,b,c,e⟩)
  refine ⟨s,p,hp,hs,?_⟩
  intro u hu f
  refine hf f (fun x hx => Set.mem_of_indicator_ne_zero hx) ?_
  intro n i _
  have heq : ∑ x ∈ p n i, ‖f x‖ = ∑ x ∈ p n i, ‖ttRegularWeighted S C μ h T u x‖ := by
    refine sum_congr rfl fun x hx => ?_
    exact congrArg norm (Set.indicator_of_mem
      (show x ∈ setOf P from ((hp n i x).mp hx).1) _)
  rw [heq]
  refine hcost T n h i (p n i) u ht hh ?_
  intro x hx
  obtain ⟨hpx,hk'⟩ := (hp n i x).mp hx
  obtain ⟨a,b,c,e,ha⟩ := hP x hpx
  exact ⟨hk',a,b,c,e,ha,hu x hpx⟩

end QuadraticTwists.Hilbert.Hecke
