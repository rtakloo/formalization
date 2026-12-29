import HilbertAdjointInfiniteProduct
import HilbertAdjointWeightCutoff
import HilbertAdjointZetaStrip
import HilbertWWDivision

/-! §29, lines 6716–6760. Normalize the full and deleted finite zeta
values at two by their convergent Euler products. The common field
constant is computed before choosing weights, exceptional primes or forms.
The incoming global norm is in the uncollapsed Michel–Venkatesh convention
of adjoint_global_event, with the change of Haar measures absorbed in c. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Filter Topology
open scoped Classical
attribute [local instance] localMeas localBorel localProper
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
set_option maxHeartbeats 1400000

def adjointDeletedTwo (S : Finset P) : ℝ := (adjointZetaDen S 0).re

theorem adjoint_two_local (w : P) :
    1 ≤ adjointZetaTwo w ∧
    (1 - adjointPrimePower w 2)⁻¹ = (adjointZetaTwo w : ℂ) := by
  let q := (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
  have hq : 1 < q := by
    unfold q
    exact_mod_cast RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have h : q⁻¹ ^ 2 < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq) (by decide)
  constructor
  · exact (one_le_inv₀ (sub_pos.mpr h)).mpr (sub_le_self _ (sq_nonneg _))
  simp only [adjointPrimePower,Complex.cpow_neg,Complex.cpow_two,adjointZetaTwo,
    Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow,
    Complex.ofReal_natCast,inv_pow]

theorem adjoint_real_product {ι : Type*} (a : ι → ℝ) (z : ℂ)
    (hp : HasProd (fun i => (a i : ℂ)) z) :
    HasProd a z.re ∧ (z.re : ℂ) = z := by
  have h : Tendsto (fun s : Finset ι => (↑(∏ i ∈ s, a i) : ℂ)) atTop (𝓝 z) := by
    simp only [Complex.ofReal_prod]
    exact hp
  have hr : HasProd a z.re := by
    simpa only [HasProd,Function.comp_def,Complex.ofReal_re] using
      (Complex.continuous_re.tendsto z).comp h
  have ht : Tendsto (fun s : Finset ι => (↑(∏ i ∈ s, a i) : ℂ)) atTop (𝓝 (z.re : ℂ)) :=
    (Complex.continuous_ofReal.tendsto z.re).comp hr
  exact ⟨hr,tendsto_nhds_unique ht h⟩

theorem adjoint_deleted_two_product (S : Finset P) :
    HasProd (fun w : {w : P // w ∉ S} => adjointZetaTwo w.val) (adjointDeletedTwo S) ∧
    1 ≤ adjointDeletedTwo S ∧ (adjointDeletedTwo S : ℂ) = adjointZetaDen S 0 := by
  obtain ⟨z,_,hp,_⟩ := adjoint_zeta_product S 2 (by norm_num)
  have he : adjointZetaDen S 0 = z := by
    rw [adjointZetaDen,add_zero,mul_one]
    exact hp.tprod_eq
  have hl (w : P) := (adjoint_two_local w).2
  simp only [hl] at hp
  obtain ⟨hr,hz⟩ := adjoint_real_product
    (fun w : {w : P // w ∉ S} => adjointZetaTwo w.val) z hp
  rw [adjointDeletedTwo,he]
  refine ⟨hr,?_,hz⟩
  apply ge_of_tendsto' hr
  intro t
  exact (show (1:ℝ) ≤ ∏ _ ∈ t, (1:ℝ) by simp).trans
    (prod_le_prod (fun _ _ => zero_le_one) (fun w _ => (adjoint_two_local w.val).1))

theorem adjoint_two_factorization (S : Finset P) :
    adjointDeletedTwo (F:=F) ∅ = adjointDeletedTwo S * ∏ w ∈ S, adjointZetaTwo w := by
  have h (T : Finset P) : HasProd adjointZetaTwo
      (adjointDeletedTwo T * ∏ w ∈ T, adjointZetaTwo w) :=
    HasProd.compl_mul (s := (T : Set P)) (f := adjointZetaTwo)
      (adjoint_deleted_two_product T).1 (T.hasProd adjointZetaTwo)
  simpa only [prod_empty,mul_one] using (h ∅).unique (h S)

theorem adjoint_two_insert (S : Finset P) (w : P) (hw : w ∉ S) :
    adjointDeletedTwo S = adjointDeletedTwo (insert w S) * adjointZetaTwo w := by
  apply mul_right_cancel₀ (show (∏ v ∈ S, adjointZetaTwo v) ≠ 0 from
    (prod_pos fun v _ => zero_lt_one.trans_le (adjoint_two_local v).1).ne')
  rw [← adjoint_two_factorization,adjoint_two_factorization (insert w S),prod_insert hw,mul_assoc]

def adjointFieldConstant (c : ℝ) (R : V → ℝ) : ℝ :=
  (4 * Real.pi) ^ Fintype.card V /
    ((c * ∏ v, (R v)⁻¹) * Real.sqrt (absDiscWW F) * adjointDeletedTwo (F:=F) ∅)

theorem adjoint_field_constant_pos (c : ℝ) (R : V → ℝ) (hc : 0 < c)
    (hr : ∀ v, 0 < R v) : 0 < adjointFieldConstant c R := by
  have h := zero_lt_one.trans_le (disc_bound F)
  have hz := zero_lt_one.trans_le (adjoint_deleted_two_product (F:=F) ∅).2.1
  have hp : 0 < ∏ v, (R v)⁻¹ := prod_pos fun v _ => inv_pos.mpr (hr v)
  unfold adjointFieldConstant
  positivity

theorem adjoint_normalized_event {ι : Type*} (c : ℝ) (R : V → ℝ)
    (hc : 0 < c) (hr : ∀ v, 0 < R v)
    (s : Finset ι) (S : Finset P) (n : V → ℕ) (he : ∀ v, Even (n v + 1))
    (τ : ∀ w : P, fieldAt w → ℂ) (d : P → ℕ)
    (L : ∀ w : S, TracePlace w.val (τ w.val) (d w.val))
    (σ : ι → ∀ w : S, (L w).D.Ω) (A : ι → P → ℝ)
    (g : ι → ∀ w : P, w ∉ S → AdjointGoodData w)
    (B : ι → V → ℝ) (ρ : ι → Finset P → ℂ) (J : ι → ℝ)
    (hn : ∀ i ∈ s, 1 = c * ‖ρ i S‖^2 * (J i * (∏ w ∈ S, A i w) * (∏ v, B i v)) *
      (∏ v, (∫ y : ℝˣ, ‖lowestWhittaker ((n v+1)/2) y.val‖^2 ∂mixedRealUnitsMeasure) /
        (R v * B i v)) *
      (∏' w, adjointFiniteRatio S τ d L (σ i) (A i) adjointZetaOne adjointZetaTwo (g i) w).re) :
    let D := Real.sqrt (absDiscWW F) * ∏ v, projMass (n v)
    let W := fun i => J i / adjointDeletedTwo S
    ∀ i ∈ s, (∀ w ∈ S, A i w ≠ 0) ∧ (∀ v, B i v ≠ 0) ∧
      0 < D ∧ 0 < adjointMass (fun T => ‖ρ i T‖^2) D S ∧ 0 < W i ∧ 0 < J i ∧
      (W i : ℂ) * adjointZetaDen S 0 = (J i : ℂ) ∧
      adjointMass (fun T => ‖ρ i T‖^2) D S * W i =
        adjointFieldConstant c R / ∏ v, (n v : ℝ) := by
  intro D W
  have ha (i) (hi : i ∈ s) (w) (hw : w ∈ S) : A i w ≠ 0 := by
    intro h
    have hz := prod_eq_zero hw h
    simpa only [hz,mul_zero,zero_mul,one_ne_zero] using hn i hi
  have hb (i) (hi : i ∈ s) (v) : B i v ≠ 0 := by
    intro h
    have hz := prod_eq_zero (mem_univ v) h
    simpa only [hz,mul_zero,zero_mul,one_ne_zero] using hn i hi
  have hΔ := Real.sqrt_pos.mpr (zero_lt_one.trans_le (disc_bound F))
  have hz (T : Finset P) := zero_lt_one.trans_le (adjoint_deleted_two_product T).2.1
  have h := adjoint_global_event s S τ d L σ A g (fun v => n v + 1)
    (fun v => Nat.succ_pos _) he B R adjointZetaOne adjointZetaTwo
    (fun i => ‖ρ i S‖^2) J c _ _ _ hc hΔ (hz ∅) (adjoint_two_factorization S) hr ha hb hn
  intro i hi
  have hp (v : V) : 0 < (n v : ℝ) := by
    obtain ⟨a,ha'⟩ := he v
    exact_mod_cast (show 0 < n v by omega)
  have hD : 0 < D := by
    refine mul_pos hΔ (prod_pos fun v _ => ?_)
    unfold projMass
    have hv := hp v
    positivity
  have hS : 0 < ∏ w ∈ S, adjointZetaOne w := zero_lt_one.trans_le (zeta_bound S)
  have hm : 0 ≤ adjointMass (fun T => ‖ρ i T‖^2) D S :=
    div_nonneg (sq_nonneg _) (mul_pos hD hS).le
  have eq : adjointMass (fun T => ‖ρ i T‖^2) D S * W i =
      adjointFieldConstant c R / ∏ v, (n v : ℝ) := by
    unfold adjointMass D W adjointFieldConstant
    rw [mul_right_comm (Real.sqrt _)]
    simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Real.Gamma_nat_eq_factorial,projMass]
      using h i hi
  have hpos := (div_pos (adjoint_field_constant_pos c R hc hr)
    (prod_pos (s:=univ) (fun v _ => hp v))).trans_eq eq.symm
  have hw := pos_of_mul_pos_right hpos hm
  have hj : 0 < J i := by
    rw [← div_mul_cancel₀ (J i) (hz S).ne']
    exact mul_pos hw (hz S)
  refine ⟨ha i hi,hb i hi,hD,pos_of_mul_pos_left hpos hw.le,hw,hj,?_,eq⟩
  rw [← (adjoint_deleted_two_product S).2.2,← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (div_mul_cancel₀ (J i) (hz S).ne')

end QuadraticTwists.Hilbert.Hecke
