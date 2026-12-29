import HilbertMixedLatticeSum
import HilbertTTPairedTruncation

/-!
# §26, TeX lines 5919–5946. Uniform power tails on the fractional lattice

Following Takloo-Bighash, we use the scale at each real place and
the large-coordinate argument. The product separation and dyadic
summation of §25 (mixed_lattice_sum) are used instead of
translated unit cubes. A single place extracts two powers of the dilation
even for the endpoint k = 4. At infinity use any sufficiently high order
of polynomial decay of the Fourier transform. The expansion of the
radial average at infinity and its Poisson expansion near zero are inputs.
For the profiles of (HT), the final theorem derives the local majorants
from bounded coefficients and a positive lower bound on the real scales.
-/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Oscillation Finset Filter Asymptotics MeasureTheory Set
open scoped Classical nonZeroDivisors Topology

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "L" => FractionalIdeal (𝓞 F)⁰ F
local notation "d" => Fintype.card (InfinitePlace F)

theorem tt_radial_coordinate {ι : Type} [Fintype ι] [Nonempty ι] (a : ι → ℝ)
    (ha : ∀ j, 0 ≤ a j) {B R : ℝ} (hb : 1 ≤ B) (hr : 1 ≤ R)
    (hn : 1 / B ≤ ∏ j, a j) :
    R * (∏ j, max 1 (a j)) ≤ B * ∏ j, (1 + R * a j) := by
  have hb0 := zero_lt_one.trans_le hb
  have hex : ∃ j, 1 / B ≤ a j := by
    by_contra! h
    let i := Classical.arbitrary ι
    have he : (∏ j ∈ univ.erase i, a j) ≤ 1 := prod_le_one (fun j _ => ha j)
      (fun j _ => (h j).le.trans (one_div_le_one_div_of_le zero_lt_one hb |>.trans (by simp)))
    rw [← prod_erase_mul _ _ (mem_univ i)] at hn
    exact not_le.mpr (h i) (hn.trans ((mul_le_mul_of_nonneg_right he (ha i)).trans_eq (one_mul _)))
  obtain ⟨i,hi⟩ := hex
  have h : R * max 1 (a i) ≤ B * (1 + R * a i) := by
    have h1 := (div_le_iff₀ hb0).mp hi
    rcases le_total (a i) 1 with hl | hl
    · rw [max_eq_left hl, mul_one]
      nlinarith [mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hr)]
    · rw [max_eq_right hl]
      exact (le_add_of_nonneg_left zero_le_one).trans
        (le_mul_of_one_le_left (by have := ha i; positivity) hb)
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => 1 + R * a j)
    (mem_univ i), ← mul_assoc, ← mul_assoc]
  refine mul_le_mul h (prod_le_prod (fun j _ => le_max_of_le_left zero_le_one)
    (fun j _ => ?_)) (by positivity) (by have := ha i; positivity)
  exact max_le (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hr) (ha _)))
    ((le_mul_of_one_le_left (ha _) hr).trans (le_add_of_nonneg_left zero_le_one))

def ttRadialHeight (R : ℝ) (x : Fˣ) : ℝ :=
  ∏ j, (1 + R * |arch IsTotallyReal.isReal (x : F) j|)

def ttRadialCost (I : Ideal (𝓞 F)) (C : ℝ) (N : ℕ) :=
  mixedCellsCost d (C * (Ideal.absNorm I : ℝ)^N) (Ideal.absNorm I) 0 1

theorem tt_radial_lattice_sum (I : Ideal (𝓞 F)) (hI : I ≠ 0) {C R : ℝ}
    (hc : 0 ≤ C) (hr : 1 ≤ R) {N : ℕ} (hn : 2 ≤ N)
    (f : Fˣ → ℂ) (hs : ∀ x, f x ≠ 0 → (x : F) ∈ (1:L)/(I:L))
    (hf : ∀ x, ‖f x‖ * ttRadialHeight R x ^ N ≤ C) :
    Summable (fun x => ‖f x‖) ∧
      ‖∑' x, f x‖ ≤ ttRadialCost I C N / R ^ N := by
  let B := (Ideal.absNorm I : ℝ)
  have hb : 1 ≤ B := by unfold B; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hI)
  have hb0 := zero_lt_one.trans_le hb
  have hr0 := zero_lt_one.trans_le hr
  let g := fun x => ‖f x‖ * R ^ N
  have hg (x) (hx : g x ≠ 0) : f x ≠ 0 := fun e => hx (by simp [g,e])
  have hbound (x) (hx : g x ≠ 0) :
      g x ≤ C * B^N * ∏ j, (max 1 |mixedCoords (fun _ => 1) x j|) ^ ((0:ℝ)-2) := by
    let a := fun j => |arch IsTotallyReal.isReal (x:F) j|
    let M := ∏ j, max 1 (a j)
    have hm : 1 ≤ M := by
      simpa [M] using (Finset.prod_le_prod (s := univ) (f := fun _ : V => (1 : ℝ))
        (g := fun j => max 1 (a j)) (fun _ _ => zero_le_one) (fun _ _ => le_max_left _ _))
    have ht : R * M ≤ B * ttRadialHeight R x :=
      tt_radial_coordinate a (fun _ => abs_nonneg _) hb hr
        (inverse_min IsTotallyReal.isReal I hb0 x.ne_zero (hs x (hg x hx)))
    have hmx : 0 < M := zero_lt_one.trans_le hm
    simp only [mixedCoords,one_mul,zero_sub,Real.rpow_neg (by positivity : (0:ℝ) ≤ max 1 |(_ : ℝ)|),
      Real.rpow_two,prod_inv_distrib,Finset.prod_pow]
    change g x ≤ C * B ^ N * (M ^ 2)⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      _ ≤ g x * M^N := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm hn)
        (by unfold g; positivity)
      _ = ‖f x‖ * (R * M)^N := by rw [mul_pow,← mul_assoc]
      _ ≤ ‖f x‖ * (B * ttRadialHeight R x)^N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht N) (norm_nonneg _)
      _ = ‖f x‖ * ttRadialHeight R x ^ N * B^N := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hf x) (by positivity)
  obtain ⟨hm,ht⟩ := mixed_lattice_sum (Classical.arbitrary V) (fun _ => 1)
    (fun _ => zero_lt_one) I hb0 g (e:=0) (p:=1) (C:=C*B^N)
    (by positivity) le_rfl le_rfl (by norm_num) (fun x => by unfold g; positivity)
    (fun x hx => hs x (hg x hx)) hbound
  have hsum : Summable (fun x => ‖f x‖) := by
    simpa only [g,mul_div_cancel_right₀ _ (pow_ne_zero N hr0.ne')] using hm.div_const (R ^ N)
  refine ⟨hsum, (norm_tsum_le_tsum_norm hsum).trans ?_⟩
  rw [le_div_iff₀ (by positivity), ← tsum_mul_right]
  simpa only [ttRadialCost,prod_const_one,div_one] using ht

def ttRadialExp (c R : ℝ) (x : Fˣ) : ℝ :=
  ∏ j, Real.exp (c * (R * |arch IsTotallyReal.isReal (x : F) j|))

theorem tt_radial_exp_height {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ R : ℝ, 1 ≤ R → ∀ x : Fˣ,
      ttRadialHeight R x ^ N ≤ A * ttRadialExp c R x := by
  let D := Real.exp c * (N.factorial : ℝ) / c^N
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨D^d, by positivity, ?_⟩
  intro R hR x
  have h (u : ℝ) (hu : 0 ≤ u) : (1 + u)^N ≤ D * Real.exp (c * u) := by
    have he := Real.pow_div_factorial_le_exp (c * (1+u)) (by positivity) N
    rw [mul_pow,div_le_iff₀ (by positivity),mul_add,mul_one,Real.exp_add] at he
    unfold D
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    calc
      _ = c^N * (1+u)^N := mul_comm _ _
      _ ≤ _ := he.trans_eq (by ring)
  unfold ttRadialHeight ttRadialExp
  rw [← Finset.prod_pow,← card_univ,← prod_const,← prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ => by positivity)
    (fun _ _ => h _ (mul_nonneg (zero_le_one.trans hR) (abs_nonneg _)))

/-- Direct sampling for small radius, after Poisson and removal of the rational zero. -/
theorem tt_radial_small (I : Ideal (𝓞 F)) (hI : I ≠ 0) {C : ℝ} (hc : 0 ≤ C)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (f : Fˣ → ℂ) (hs : ∀ x, f x ≠ 0 → (x : F) ∈ (1:L)/(I:L))
    (hf : ∀ x, ‖f x‖ * ttRadialHeight (r ^ (1/(d:ℝ)))⁻¹ x ^ 2 ≤ C) :
    Summable (fun x => ‖f x‖) ∧
      ‖∑' x, f x‖ ≤ |ttRadialCost I C 2| * r ^ (2 / (d:ℝ)) := by
  have hR : 1 ≤ (r ^ (1/(d:ℝ)))⁻¹ :=
    one_le_inv₀ (by positivity) |>.mpr (Real.rpow_le_one hr.le hr1 (by positivity))
  obtain ⟨h,ht⟩ := tt_radial_lattice_sum I hI hc hR le_rfl f hs hf
  refine ⟨h,ht.trans ?_⟩
  rw [inv_pow,div_inv_eq_mul,← Real.rpow_mul_natCast hr.le,
    show 1/(d:ℝ)*(↑(2:ℕ):ℝ) = 2 / (d:ℝ) by push_cast; ring]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

/-- At infinity the Fourier series carries an extra factor r.
Dilation by r^(1/d) and exponential decay give every power of r. -/
theorem tt_radial_large (I : Ideal (𝓞 F)) (hI : I ≠ 0) {C c : ℝ} (hC : 0 ≤ C)
    (hc : 0 < c) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 1 ≤ r → ∀ f : Fˣ → ℂ,
    (∀ x, f x ≠ 0 → (x : F) ∈ (1:L)/(I:L)) →
    (∀ x, ‖f x‖ * ttRadialExp c (r ^ (1/(d:ℝ))) x ≤ C) →
    Summable (fun x => ‖f x‖) ∧
      ‖(r : ℂ) * (∑' x, f x)‖ ≤ K * r ^ (-((n:ℝ)+1)) := by
  let N := d * (n+2)
  have hd : 1 ≤ d := Fintype.card_pos
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hd
  have hn : 2 ≤ N := (show 2 ≤ n + 2 by omega).trans
    (by simpa [N] using Nat.mul_le_mul_right (n+2) hd)
  obtain ⟨A,ha,he⟩ := tt_radial_exp_height (F:=F) hc N
  refine ⟨|ttRadialCost I (A*C) N|,abs_nonneg _,?_⟩
  intro r hr f hs hf
  have hr0 := zero_lt_one.trans_le hr
  let R := r ^ (1/(d:ℝ))
  have hR : 1 ≤ R := Real.one_le_rpow hr (by positivity)
  have hb (x : Fˣ) : ‖f x‖ * ttRadialHeight R x ^ N ≤ A*C := by
    refine (mul_le_mul_of_nonneg_left (he R hR x) (norm_nonneg (f x))).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hf x) ha
  obtain ⟨h,ht⟩ := tt_radial_lattice_sum I hI (mul_nonneg ha hC) hR hn f hs hb
  refine ⟨h,?_⟩
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0]
  refine (mul_le_mul_of_nonneg_left (ht.trans
    (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))) hr0.le).trans_eq ?_
  have heq : R^N = r ^ ((n:ℝ)+2) := by
    unfold R N
    rw [← Real.rpow_mul_natCast hr0.le]
    push_cast
    rw [← mul_assoc,one_div_mul_cancel hd',one_mul]
  rw [heq,div_eq_mul_inv,← Real.rpow_neg hr0.le,mul_left_comm]
  congr 1
  nth_rw 1 [← Real.rpow_one r]
  rw [← Real.rpow_add hr0]
  ring_nf

set_option maxHeartbeats 700000 in
/-- The variable ω runs over the norm-one classes with their disintegrated
measure. The two ideals for the original and transformed samples need
not agree. The constant z is the rational zero term J(0), before taking
the volume of the norm-one classes. The Fourier expansion at infinity
already omits the zero coefficient. -/
theorem tt_radial_average_tails {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (G : ℝ × Ω → ℂ) (hg : Measurable G) (z : ℂ)
    (I D : Ideal (𝓞 F)) (hi : I ≠ 0) (hd : D ≠ 0)
    {C B c : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hsmall : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ᵐ ω ∂μ, ∃ f : Fˣ → ℂ,
      (∀ x, f x ≠ 0 → (x : F) ∈ (1:L)/(I:L)) ∧
      (∀ x, ‖f x‖ * ttRadialHeight (r ^ (1/(d:ℝ)))⁻¹ x ^ 2 ≤ C) ∧
      G (r,ω) = z + ∑' x, f x)
    (hlarge : ∀ r : ℝ, 1 ≤ r → ∀ᵐ ω ∂μ, ∃ f : Fˣ → ℂ,
      (∀ x, f x ≠ 0 → (x : F) ∈ (1:L)/(D:L)) ∧
      (∀ x, ‖f x‖ * ttRadialExp c (r ^ (1/(d:ℝ))) x ≤ B) ∧
      G (r,ω) = (r : ℂ) * ∑' x, f x)
    (n : ℕ) :
    ttRadialTails (fun r => ∫ ω, G (r,ω) ∂μ) (μ.real Set.univ • z)
      ((n:ℝ)+1) (2/(d:ℝ)) := by
  let J := fun r => ∫ ω, G (r,ω) ∂μ
  let Z := μ.real Set.univ • z
  let A := |ttRadialCost I C 2| * μ.real Set.univ
  have ha : 0 ≤ A := by unfold A; positivity
  have lo (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
      ‖J r - Z‖ ≤ A * r ^ (2 / (d:ℝ)) := by
    let U := |ttRadialCost I C 2| * r ^ (2 / (d:ℝ))
    have h : ∀ᵐ ω ∂μ, ‖G (r,ω) - z‖ ≤ U := by
      filter_upwards [hsmall r hr hr1] with ω hw
      obtain ⟨f,hs,hf,he⟩ := hw
      rw [he,add_sub_cancel_left]
      exact (tt_radial_small I hi hC hr hr1 f hs hf).2
    have hm : Measurable (fun ω => G (r,ω) - z) :=
      (hg.comp (measurable_const.prodMk measurable_id)).sub measurable_const
    have hx : Integrable (fun ω => G (r,ω) - z) μ :=
      (integrable_const U).mono' hm.aestronglyMeasurable h
    have hb := norm_integral_le_of_norm_le_const (μ:=μ) (C:=U)
      (f:=fun ω => G (r,ω) - z) h
    have hy : Integrable (fun ω => G (r,ω)) μ := by
      simpa only [sub_add_cancel] using hx.add'' (integrable_const z)
    rw [integral_sub hy (integrable_const z),integral_const] at hb
    exact hb.trans_eq (mul_right_comm _ _ _)
  obtain ⟨K,hk,hk'⟩ := tt_radial_large D hd hB hc n
  let H := K * μ.real Set.univ
  have hh : 0 ≤ H := by unfold H; positivity
  have up (r : ℝ) (hr : 1 ≤ r) : ‖J r‖ ≤ H * r ^ (-((n:ℝ)+1)) := by
    have h : ∀ᵐ ω ∂μ, ‖G (r,ω)‖ ≤ K * r ^ (-((n:ℝ)+1)) := by
      filter_upwards [hlarge r hr] with ω hw
      obtain ⟨f,hs,hf,he⟩ := hw
      rw [he]
      exact (hk' r hr f hs hf).2
    exact (norm_integral_le_of_norm_le_const h).trans_eq (mul_right_comm _ _ _)
  refine ⟨?_, IsBigO.of_bound H ?_, IsBigO.of_bound A ?_⟩
  · rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro k hsub hcompact
    have hm : StronglyMeasurable J := hg.stronglyMeasurable.integral_prod_right'
    have hu : IntegrableOn (fun _ => H + A + ‖Z‖) k volume :=
      integrableOn_const.mpr (Or.inr hcompact.measure_lt_top)
    refine Integrable.mono' hu hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hcompact.measurableSet] with r hr
    have hp : 0 < r := hsub hr
    change ‖J r‖ ≤ H + A + ‖Z‖
    rcases le_total r 1 with hl|hl
    · have hb := (lo r hp hl).trans
        (mul_le_of_le_one_right ha (Real.rpow_le_one hp.le hl (by positivity)))
      have hh' := norm_add_le (J r - Z) Z
      rw [sub_add_cancel] at hh'
      linarith
    · have hb := (up r hl).trans (mul_le_of_le_one_right hh
        (Real.rpow_le_one_of_one_le_of_nonpos hl (by have := Nat.cast_nonneg (α:=ℝ) n; linarith)))
      linarith [norm_nonneg Z]
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hr) _)]
    exact up r hr
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds zero_lt_one)] with r hr hr'
    change 0 < r at hr
    change r < 1 at hr'
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
    exact lo r hr hr'.le

/- Real profiles of (HT), lines 5872–5891. Constants including I_v,
the Fourier normalization and i^k are absorbed into the coefficient a.
Changing the signs of the scales handles the reflected profiles. -/
def ttRadialAxis (dual : Bool) (h : ℕ) (y : ℝ) : ℂ :=
  if dual then
    if 0 < y then ↑(y^(h-1) * Real.exp (-(2*Real.pi)*y)) else 0
  else ((1+Complex.I*y)^h)⁻¹

def ttRadialSample (dual : Bool) (h : V → ℕ) (R : ℝ)
    (u : V → ℝ) (a : Fˣ → ℂ) (x : Fˣ) : ℂ :=
  a x * ∏ j, ttRadialAxis dual (h j) (u j * (R * arch IsTotallyReal.isReal (x:F) j))

theorem tt_radial_axis_bound {δ : ℝ} (hδ : 0 < δ)
    {y t : ℝ} (ht : 0 ≤ t) (hy : δ*t ≤ |y|) {h : ℕ} (hh : 2 ≤ h) :
    ‖ttRadialAxis false h y‖ * (1+t)^2 ≤ 2 + 2/δ^2 ∧
    ‖ttRadialAxis true h y‖ * Real.exp (δ*t) ≤ ((h-1).factorial : ℝ) := by
  constructor
  · have he : ‖1+Complex.I*y‖^2 = 1 + y^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp
      ring
    have ho : 1 ≤ ‖1+Complex.I*y‖ := by nlinarith [norm_nonneg (1+Complex.I*y)]
    simp only [ttRadialAxis,Bool.false_eq_true,if_false,norm_inv,norm_pow]
    rw [inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans_le ho) _)]
    have ht' : t^2 ≤ y^2/δ^2 := by
      rw [le_div_iff₀ (by positivity),mul_comm,← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) hy 2).trans_eq (sq_abs y)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ho hh)
      (by positivity : 0 ≤ 2 + 2/δ^2))
    rw [he]
    simp only [div_eq_mul_inv] at ht' ⊢
    nlinarith [sq_nonneg (1-t),sq_nonneg y,show 0 ≤ (δ^2)⁻¹ by positivity]
  · simp only [ttRadialAxis,if_true]
    split_ifs with hp
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),mul_assoc,
        ← Real.exp_add]
      have he : -(2*Real.pi)*y + δ*t ≤ -y := by
        rw [abs_of_pos hp] at hy
        nlinarith [Real.pi_gt_three]
      refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
        (pow_nonneg hp.le (h-1))).trans ?_
      rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm (↑_ : ℝ)]
      exact (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp y hp.le (h-1))
    · simp

theorem tt_radial_sample_bound {δ R A : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (ha : 0 ≤ A)
    (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    (u : V → ℝ) (hu : ∀ j, δ ≤ |u j|) (a : Fˣ → ℂ) (hA : ∀ x, ‖a x‖ ≤ A)
    (x : Fˣ) :
    ‖ttRadialSample false h R u a x‖ * ttRadialHeight R x ^ 2 ≤ A * (2 + 2/δ^2)^d ∧
    ‖ttRadialSample true h R u a x‖ * ttRadialExp δ R x ≤
      A * ∏ j, ((h j - 1).factorial : ℝ) := by
  have haux (j : V) := tt_radial_axis_bound hδ
    (mul_nonneg hR (abs_nonneg (arch IsTotallyReal.isReal (x:F) j)))
    (y:=u j * (R * arch IsTotallyReal.isReal (x:F) j))
    (by rw [abs_mul,abs_mul,abs_of_nonneg hR]
        exact mul_le_mul_of_nonneg_right (hu j) (by positivity)) (hh j)
  simp only [ttRadialSample,norm_mul,norm_prod,ttRadialHeight,ttRadialExp,
    ← Finset.prod_pow,mul_assoc,← prod_mul_distrib]
  constructor
  · rw [← card_univ,← prod_const]
    exact mul_le_mul (hA x) (prod_le_prod (fun _ _ => by positivity)
      (fun j _ => (haux j).1)) (by positivity) ha
  · exact mul_le_mul (hA x) (prod_le_prod (fun _ _ => by positivity)
      (fun j _ => (haux j).2)) (by positivity) ha

/-- Specialization to exactly the two real profiles. The finite
coefficients and signed real scales may vary with both r and ω.
No analytic bound on a series or an integral is assumed. -/
theorem tt_radial_profile_tails {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (G : ℝ × Ω → ℂ) (hg : Measurable G) (z : ℂ)
    (I D : Ideal (𝓞 F)) (hi : I ≠ 0) (hd : D ≠ 0)
    (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    {δ A : ℝ} (hδ : 0 < δ) (ha : 0 ≤ A)
    (hsmall : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ᵐ ω ∂μ, ∃ (u : V → ℝ) (a : Fˣ → ℂ),
      (∀ j, δ ≤ |u j|) ∧ (∀ x, ‖a x‖ ≤ A) ∧
      (∀ x, a x ≠ 0 → (x : F) ∈ (1:L)/(I:L)) ∧
      G (r,ω) = z + ∑' x, ttRadialSample false h (r ^ (1/(d:ℝ)))⁻¹ u a x)
    (hlarge : ∀ r : ℝ, 1 ≤ r → ∀ᵐ ω ∂μ, ∃ (u : V → ℝ) (a : Fˣ → ℂ),
      (∀ j, δ ≤ |u j|) ∧ (∀ x, ‖a x‖ ≤ A) ∧
      (∀ x, a x ≠ 0 → (x : F) ∈ (1:L)/(D:L)) ∧
      G (r,ω) = (r : ℂ) * ∑' x, ttRadialSample true h (r ^ (1/(d:ℝ))) u a x)
    (n : ℕ) :
    ttRadialTails (fun r => ∫ ω, G (r,ω) ∂μ) (μ.real Set.univ • z)
      ((n:ℝ)+1) (2/(d:ℝ)) := by
  refine tt_radial_average_tails μ G hg z I D hi hd hδ (C:=A * (2+2/δ^2)^d)
    (B:=A * ∏ j, ((h j - 1).factorial : ℝ)) (by positivity) (by positivity) ?_ ?_ n
  · intro r hr hr1
    filter_upwards [hsmall r hr hr1] with ω hw
    obtain ⟨u,a,hu,hA,hs,he⟩ := hw
    refine ⟨_,?_,?_,he⟩
    · exact fun x hx => hs x (fun e => hx (by simp [ttRadialSample,e]))
    · exact fun x => (tt_radial_sample_bound hδ (by positivity) ha h hh u hu a hA x).1
  · intro r hr
    filter_upwards [hlarge r hr] with ω hw
    obtain ⟨u,a,hu,hA,hs,he⟩ := hw
    refine ⟨_,?_,?_,he⟩
    · exact fun x hx => hs x (fun e => hx (by simp [ttRadialSample,e]))
    · exact fun x => (tt_radial_sample_bound hδ (by positivity) ha h hh u hu a hA x).2

end QuadraticTwists.Hilbert.Hecke
