import HilbertTTLocalSeparation
import HilbertTTSeparatedProduct
import HilbertTTRegularBoxCost

/-! §27, v1 lines 6220–6267. Sum over the allowed active signs.
The denominator T remains fixed in the box. The weight w can retain
the sum coefficient and all other unseparated factors. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real Finset NumberField Oscillation MeasureTheory
open scoped Classical ENNReal
set_option maxHeartbeats 2100000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "d" => Fintype.card (InfinitePlace F)

def ttGlobalBranches {ι : Type} [Fintype ι] (sz sw : ι → Bool) :=
  Fintype.piFinset (fun v => ttLocalBranches (sz v && sw v))

def ttGlobalPhase (h : V → ℕ) (sz sw b : V → Bool) (x : F × F) : ℂ :=
  Complex.exp ((↑(∑ v, ttLocalAngle (h v) (sz v && sw v) (b v)
    (|a₀ x.1 v| / |a₀ x.2 v|)) : ℂ) * Complex.I)

def ttGlobalScale {ι : Type} [Fintype ι] (h : ι → ℕ) (U W : ι → ℝ) (P H : ℝ) :=
  ∏ v, ttLocalScale (h v) (U v) (W v) P H

theorem tt_global_branch_count {ι : Type} [Fintype ι] (sz sw : ι → Bool) :
    (ttGlobalBranches sz sw).card ≤ 2^Fintype.card ι := by
  simpa only [Fintype.card_fun,Fintype.card_bool] using card_le_univ (ttGlobalBranches sz sw)

theorem tt_global_scale_fourth {ι : Type} [Fintype ι] (h : ι → ℕ) (U W : ι → ℝ)
    (P H : ℝ) (hh : ∀ i, 2 ≤ h i) (hu : ∀ i, 0 < U i) (hw : ∀ i, 0 < W i) :
    let K := ∏ i, 2*(h i:ℝ)
    let D := ∏ i, max 1 (max (U i) (W i)/P)
    let ρ := ∏ i, min (U i) (W i)/max (U i) (W i)
    (ttGlobalScale h U W P H)^4 * K^2 * ρ * D^8 =
      (16*((2*H^2)^2*(2*H)^6*(32*π^2)^2))^Fintype.card ι := by
  have he := prod_congr (s₁:=univ) (s₂:=univ) rfl
    (fun i _ => tt_local_scale_fourth (P:=P) (H:=H) (hh i) (hu i) (hw i))
  intro K D ρ
  unfold K D ρ ttGlobalScale
  rw [← card_univ,← prod_const,← prod_pow,← prod_pow,← prod_pow,← prod_mul_distrib,← prod_mul_distrib,← prod_mul_distrib]
  exact he

theorem tt_global_separation (μ : Measure ℝˣ) [μ.IsHaarMeasure]
    (hm : μ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (m : ℕ) {C ε : ℝ} (hc : 1 ≤ C) (he : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ (p : Finset (F × F)) (h : V → ℕ) (U W : V → ℝ)
      (P H T : ℝ) (sz sw : V → Bool) (u v : F → ℂ) (w : F × F → ℂ) (M : ℝ),
      let K := ∏ i, 2*(h i:ℝ)
      p.Nonempty → (∀ i, 2 ≤ h i) → 0 < P → 1 ≤ H → 0 < T →
      (p.card:ℝ) ≤ C*K^m → (∀ i, 0 < U i) → (∀ i, 0 < W i) →
      (∀ x ∈ p, ∀ i, P/H ≤ a₀ (x.1+x.2) i ∧ a₀ (x.1+x.2) i ≤ H*P) →
      (∀ x ∈ p, ∀ i, U i ≤ |a₀ x.1 i| ∧ |a₀ x.1 i| < 2*U i) →
      (∀ x ∈ p, ∀ i, W i ≤ |a₀ x.2 i| ∧ |a₀ x.2 i| < 2*W i) →
      (∀ x ∈ p, ∀ i, decide (0 < a₀ x.1 i) = sz i ∧ decide (0 < a₀ x.2 i) = sw i) →
      (∀ x, ‖u x‖ ≤ 1) → (∀ y, ‖v y‖ ≤ 1) → 0 ≤ M →
      (∀ b ∈ ttGlobalBranches sz sw, ∀ (l r : F → ℂ),
        (∀ x, ‖l x‖ ≤ 1) → (∀ y, ‖r y‖ ≤ 1) →
        ‖∑ x ∈ p, l x.1 * r x.2 * (w x * ttGlobalPhase h sz sw b x)‖ ≤ M) →
      ‖∑ x ∈ p, u x.1 * v x.2 * w x * ttRegularReal μ h (-x.1/x.2) / (T:ℂ)‖ ≤
        2^d * (ttGlobalScale h U W P H * (L * K^ε) * M) / T := by
  obtain ⟨L,hL,hsum⟩ := @tt_separated_weighted_sum F F V inferInstance m C ε hc he
  refine ⟨L,hL,?_⟩
  intro p h U W P H T sz sw u v w M K hne hh hp hH ht hn hu hw ha hz hy hs h1 h2 hM hphase
  have hk : 1 ≤ K := by
    unfold K
    simpa only [prod_const_one] using prod_le_prod (s:=univ) (f:=fun _ : V => (1:ℝ))
      (g:=fun i => 2*(h i:ℝ)) (fun _ _ => zero_le_one) (fun i _ => by
        have hi : 2 ≤ (h i:ℝ) := by exact_mod_cast hh i
        change (1:ℝ) ≤ 2 * (h i:ℝ)
        linarith)
  let a := fun (b : V → Bool) (i : V) (x : F × F) =>
    ttLocalAmp (h i) (sz i && sw i) (b i) (|a₀ x.1 i| / |a₀ x.2 i|)
  let D := fun i => ttLocalScale (h i) (U i) (W i) P H
  have hloc (i : V) := tt_local_separation p hne (fun z => a₀ z i) (fun y => a₀ y i)
    (hh i) hp hH (hu i) (hw i) (fun x hx => by simpa [arch] using ha x hx i)
    (fun x hx => hz x hx i) (fun x hx => hy x hx i) (sz i) (sw i) (fun x hx => hs x hx i)
  let B := ttGlobalBranches sz sw
  have hexp (x : F × F) (hx : x ∈ p) :
      ttRegularReal μ h (-x.1/x.2) = ∑ b ∈ B, (∏ i, a b i x) * ttGlobalPhase h sz sw b x := by
    let i := Classical.arbitrary V
    have hz0 : x.1 ≠ 0 := by
      have hh' := (hu i).trans_le (hz x hx i).1
      intro e
      simp [e,arch] at hh'
    have hw0 : x.2 ≠ 0 := by
      have hh' := (hw i).trans_le (hy x hx i).1
      intro e
      simp [e,arch] at hh'
    have ha0 : x.1+x.2 ≠ 0 := by
      have hh' := (div_pos hp (zero_lt_one.trans_le hH)).trans_le (ha x hx i).1
      intro e
      simp [e,arch] at hh'
    rw [tt_regular_real_line μ hm h hh _ _ hz0 hw0 ha0]
    let f := fun (j : V) (b : Bool) =>
      Complex.exp (↑(ttLocalAngle (h j) (sz j && sw j) b (|a₀ x.1 j|/|a₀ x.2 j|)) * Complex.I) *
        ttLocalAmp (h j) (sz j && sw j) b (|a₀ x.1 j|/|a₀ x.2 j|)
    refine Eq.trans (prod_congr rfl (g:=fun j => ∑ b ∈ ttLocalBranches (sz j && sw j), f j b) ?_) ?_
    · intro j _
      rw [show a₀ (-x.1/x.2) j = -a₀ x.1 j/a₀ x.2 j by simp [arch]]
      exact (hloc j).1 x hx
    rw [prod_univ_sum]
    refine sum_congr rfl fun b _ => ?_
    unfold f a ttGlobalPhase
    rw [prod_mul_distrib,Complex.ofReal_sum,sum_mul,Complex.exp_sum,mul_comm]
  let G := fun (b : V → Bool) (x : F × F) =>
    (∏ i, a b i x) * (u x.1 * v x.2 * (w x * ttGlobalPhase h sz sw b x))
  have eq : ∑ x ∈ p, u x.1 * v x.2 * w x * ttRegularReal μ h (-x.1/x.2) =
      ∑ b ∈ B, ∑ x ∈ p, G b x := by
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [hexp x hx,mul_sum]
    exact sum_congr rfl fun b _ => by unfold G; ring
  rw [← sum_div,eq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  apply div_le_div_of_nonneg_right _ ht.le
  let Z := ttGlobalScale h U W P H * (L * K^ε) * M
  have hZ : 0 ≤ Z := by
    have hD : 0 ≤ ttGlobalScale h U W P H := by
      exact prod_nonneg fun i _ => by unfold ttLocalScale ttInactiveScale; positivity
    have hk0 := zero_lt_one.trans_le hk
    unfold Z
    positivity
  refine (norm_sum_le _ _).trans (le_trans (sum_le_card_nsmul _ _ Z ?_) ?_)
  · intro b hb
    exact hsum K p (a b) D u v (fun x => w x * ttGlobalPhase h sz sw b x) M hk hn
      (fun i => (hloc i).2 (b i)) h1 h2 hM (hphase b hb)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast tt_global_branch_count sz sw) hZ

end QuadraticTwists.Hilbert.Hecke
