import QuadraticTwists.Lists
import Mathlib.Data.Complex.Norm
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exceptional primitive products (§20.2–20.4)

We state the degree-one, height-one specialization of the log-free
density theorem of Thorner–Zaman, Theorem 1.2, as a parameter. We use
an eventual upper bound for the number of ordered pairs, including
the diagonal, even when the list grows arbitrarily slowly.
-/

noncomputable section
open Real Finset Filter Topology
open scoped Classical

namespace QuadraticTwists.Exceptions

/-- α indexes primitive characters. N counts nontrivial zeros of
real part strictly larger than σ and absolute ordinate at most 1.
At height one only a lower bound of one per affected character
is needed, independent of the multiplicities of the zeros. -/
structure Zeros (α : Type*) where
  cond : α → ℕ
  family : ℝ → Finset α
  cover : ∀ (Q : ℝ) (χ : α), (cond χ : ℝ) ≤ Q → χ ∈ family Q
  zero : α → ℂ → Prop
  N : α → ℝ → ℕ
  lower : ∀ χ σ z, zero χ z → σ < z.re → |z.im| ≤ 1 → 1 ≤ N χ σ

variable {α G : Type*} [Group G] {t : ℕ}

/-- TZ, Theorem 1.2 (arXiv:1906.07717v6, p. 3), degree one over ℚ,
height one. The analytic cutoff can be enlarged by a constant A.
B includes the implied constant, and C is the density exponent. -/
def Density (Z : Zeros α) : Prop :=
  ∃ A B C : ℝ, 1 ≤ A ∧ 0 < B ∧ 0 < C ∧
    ∀ Q σ : ℝ, 1 ≤ Q → 0 ≤ σ → σ ≤ 1 →
      (∑ χ ∈ Z.family Q, (Z.N χ σ : ℝ)) ≤ B * (A*Q)^(C*(1-σ))

/-- Lift primitive characters to a common group in a fixed row, for
example by inflating to the units of a common multiple. All characters
have one sign, so distinct fundamental discriminants have distinct
absolute conductors q. -/
structure Products (Z : Zeros α) (G : Type*) [Group G] (t : ℕ) where
  q : Fin t → ℕ
  inj : Function.Injective q
  pos : ∀ i, 0 < q i
  original : Fin t → G
  distinct : Function.Injective original
  product : Fin t → Fin t → α
  lift : α → G
  induce : ∀ i j, lift (product i j) = original i * original j
  conductor : ∀ i j, Z.cond (product i j) ≤ q i * q j

def disk (Z : Zeros α) (u : ℝ) (χ : α) := ∃ z, Z.zero χ z ∧ ‖z-1‖ ≤ u

variable {Z : Zeros α}

theorem counted {χ : α} {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/2)
    (h : disk Z u χ) : 1 ≤ Z.N χ (1-2*u) := by
  obtain ⟨z,hz,h⟩ := h
  have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1
  have him := (Complex.abs_im_le_norm _).trans h
  simp only [Complex.sub_re,Complex.one_re] at hre
  simp only [Complex.sub_im,Complex.one_im,sub_zero] at him
  exact Z.lower χ _ z hz (by linarith) (by linarith)

namespace Products
variable (p : Products Z G t)

theorem injective (i : Fin t) : Function.Injective (p.product i) := by
  intro j j' h
  have he := congrArg p.lift h
  rw [p.induce,p.induce] at he
  exact p.distinct (mul_left_cancel he)

def bad (u : ℝ) (i : Fin t) :=
  insert i (univ.filter fun j => disk Z u (p.product i j))

theorem good {u : ℝ} {i j : Fin t} (hj : j ∉ p.bad u i) :
    i ≠ j ∧ ¬ disk Z u (p.product i j) := by
  simp only [bad,mem_insert,mem_filter,mem_univ,true_and,not_or] at hj
  exact ⟨Ne.symm hj.1,hj.2⟩

theorem row_count (i : Fin t) {K u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/2)
    (hc : ∀ j, (Z.cond (p.product i j) : ℝ) ≤ K) :
    ((p.bad u i).card : ℝ) ≤ 1 + ∑ χ ∈ Z.family K, (Z.N χ (1-2*u) : ℝ) := by
  let J := univ.filter fun j => disk Z u (p.product i j)
  let S := J.image (p.product i)
  have hJ : S.card = J.card := Finset.card_image_of_injective _ (p.injective i)
  have hS : S ⊆ Z.family K := by
    intro χ hχ
    obtain ⟨j,_,rfl⟩ := mem_image.mp hχ
    exact Z.cover K _ (hc j)
  have hnum : (J.card : ℝ) ≤ ∑ χ ∈ S, (Z.N χ (1-2*u) : ℝ) := by
    rw [← hJ,← mul_one (S.card : ℝ),← nsmul_eq_mul,← sum_const]
    apply Finset.sum_le_sum
    intro χ hχ
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hχ
    exact_mod_cast counted hu hu' (mem_filter.mp hj).2
  apply le_trans (b := 1 + (J.card : ℝ))
  · rw [add_comm]
    exact_mod_cast card_insert_le i J
  · exact add_le_add le_rfl (hnum.trans (sum_le_sum_of_subset_of_nonneg hS
      (fun _ _ _ => Nat.cast_nonneg _)))

theorem list_card {K : ℝ} (hk : 1 ≤ K) (hq : ∀ i, (p.q i : ℝ) ≤ K) :
    (t:ℝ) ≤ K := by
  have sub : univ.image p.q ⊆ Finset.Icc 1 ⌊K⌋₊ := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨p.pos i,Nat.le_floor (hq i)⟩
  have hh := Finset.card_le_card sub
  rw [card_image_of_injective _ p.inj,card_univ,Fintype.card_fin] at hh
  exact (Nat.cast_le.mpr (show t ≤ ⌊K⌋₊ by simpa using hh)).trans (Nat.floor_le (by linarith))

end Products


/-- The conductor of a product is at most K throughout the prescribed
range, eventually, with no restrictions on the rate of growth of t. -/
theorem product_range {K : ℕ → ℝ} (hk : Tendsto K atTop atTop) {δ : ℝ}
    (hd : δ < 1/2) (M : ℝ) : ∀ᶠ k in atTop, (M * (K k)^δ)^2 ≤ K k := by
  have h := (tendsto_rpow_atTop (show 0 < 1-2*δ by linarith)).comp hk
  filter_upwards [hk.eventually (eventually_gt_atTop 0),h.eventually (eventually_ge_atTop (M^2))]
    with k hk' hh
  change M^2 ≤ (K k)^(1-2*δ) at hh
  rw [Real.rpow_sub hk',Real.rpow_one] at hh
  rw [mul_pow,← Real.rpow_mul_natCast hk'.le,show δ*(↑(2:ℕ):ℝ) = 2*δ by push_cast; ring]
  exact (le_div_iff₀ (by positivity)).mp hh

theorem Products.covered (p : Products Z G t) {K x : ℝ}
    (hx : ∀ i, (p.q i : ℝ) ≤ x) (hx' : x^2 ≤ K) :
    (∀ i j, (Z.cond (p.product i j) : ℝ) ≤ K) ∧
    (∀ i, (p.q i : ℝ) ≤ K) := by
  have hp (i j) : (p.q i : ℝ) * p.q j ≤ K := by
    rw [sq] at hx'
    exact (mul_le_mul (hx i) (hx j) (by positivity) ((Nat.cast_nonneg _).trans (hx i))).trans hx'
  refine ⟨fun i j => le_trans ?_ (hp i j),fun i => le_trans ?_ (hp i i)⟩
  · exact_mod_cast p.conductor i j
  · exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast p.pos i)

def R (t : ℝ) := √(log t)
def radius (θ K t : ℝ) := R t / (θ*log K)

theorem R_limit {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun k => R (t k)) atTop atTop := by
  simp_rw [R,Real.sqrt_eq_rpow]
  exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp (Real.tendsto_log_atTop.comp ht)

theorem radius_bounds {θ K t : ℝ} (hθ : 0 < θ) (ht : 1 < t) (htk : t ≤ K) :
    0 < radius θ K t ∧ radius θ K t ≤ 1 / (θ * R t) := by
  have ht' := Real.log_pos ht
  have hk := Real.log_pos (ht.trans_le htk)
  have hr : 0 < R t := Real.sqrt_pos_of_pos ht'
  unfold radius
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show R t * (θ * R t) = θ * log t by
      rw [mul_left_comm,← sq]; simp [R, Real.sq_sqrt ht'.le]]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) htk) hθ.le

theorem radius_limit {θ : ℝ} {t K : ℕ → ℝ} (hθ : 0 < θ)
    (ht : Tendsto t atTop atTop) (htk : ∀ᶠ k in atTop, t k ≤ K k) :
    Tendsto (fun k => radius θ (K k) (t k)) atTop (𝓝 0) := by
  have hv := (R_limit ht).const_mul_atTop hθ
  have hu : Tendsto (fun k => 1/(θ*R (t k))) atTop (𝓝 0) := by
    simpa only [one_div] using hv.inv_tendsto_atTop
  have he := ht.eventually (eventually_gt_atTop 1)
  apply squeeze_zero' _ _ hu
  · filter_upwards [he,htk] with k hx hy using (radius_bounds hθ hx hy).1.le
  · filter_upwards [he,htk] with k hx hy using (radius_bounds hθ hx hy).2

/-- The density factor is at most exp(4 C R/θ) and hence at most
√t once R is large enough. This is the step that makes the proof
uniform even for very slowly growing lists. -/
theorem density_factor {A C θ K t : ℝ} (ha : 1 ≤ A) (hak : A ≤ K)
    (hc : 0 < C) (hθ : 0 < θ) (ht : 1 < t) (htk : t ≤ K)
    (hr : 8*C/θ ≤ R t) :
    (A*K)^(C*(1-(1-2*radius θ K t))) ≤ √t := by
  have ht0 := zero_lt_one.trans ht
  have hl := Real.log_pos (ht.trans_le htk)
  have ha' := zero_lt_one.trans_le ha
  have hk := ht0.trans_le htk
  have hr' : 0 < R t := Real.sqrt_pos_of_pos (Real.log_pos ht)
  rw [Real.rpow_def_of_pos (by positivity),Real.sqrt_eq_rpow,Real.rpow_def_of_pos ht0,
    Real.exp_le_exp,Real.log_mul ha'.ne' hk.ne',show 1-(1-2*radius θ K t) =
      2*R t/(θ*log K) by unfold radius; ring]
  have hx := Real.log_le_log ha' hak
  calc
    _ ≤ (2*log K)*(C*(2*R t/(θ*log K))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (8*C/θ)*R t*(1/2) := by field_simp; ring
    _ ≤ R t * R t * (1/2) := by gcongr
    _ = log t * (1/2) := by rw [← sq]; simp [R, Real.sq_sqrt (Real.log_pos ht).le]

theorem Products.total_bad (p : Products Z G t) {u K B : ℝ} (ht : 0 < t)
    (hu : 0 < u) (hu' : u ≤ 1/2)
    (hc : ∀ i j, (Z.cond (p.product i j) : ℝ) ≤ K)
    (hd : (∑ χ ∈ Z.family K, (Z.N χ (1-2*u) : ℝ)) ≤ B * √t) :
    (∑ i, ((p.bad u i).card : ℝ)) / (t:ℝ)^2 ≤ 1/t + B / √t := by
  have h := sum_le_sum (s := univ) fun i _ =>
    (p.row_count i hu hu' (hc i)).trans (add_le_add le_rfl hd)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (t:ℝ)^2)).trans
  have hsr : √(t:ℝ)^2 = (t:ℝ) := Real.sq_sqrt (by positivity)
  apply le_of_eq
  field_simp
  nlinarith only [congrArg (fun x => B * x) hsr]


/-- Main exceptional-pair conclusion. The diagonal has been included
and the disk is closed, although the zero count uses a strict bound. -/
theorem exceptional_pairs {T : ℕ → ℕ} (p : ∀ k, Products Z G (T k))
    (hdensity : Density Z) {K : ℕ → ℝ} (hK : Tendsto K atTop atTop)
    (ht : Tendsto (fun k => (T k : ℝ)) atTop atTop)
    {δ M θ : ℝ} (hd : δ < 1/2) (hθ : 0 < θ)
    (hq : ∀ᶠ k in atTop, ∀ i, ((p k).q i : ℝ) ≤ M*(K k)^δ) :
    Tendsto (fun k => (∑ i, (((p k).bad (radius θ (K k) (T k)) i).card : ℝ)) /
      (T k : ℝ)^2) atTop (𝓝 0) := by
  obtain ⟨A,B,C,hA,hB,hC,hTZ⟩ := hdensity
  have he := product_range hK hd M
  have htk : ∀ᶠ k in atTop, (T k : ℝ) ≤ K k := by
    filter_upwards [hq,he,hK.eventually (eventually_ge_atTop 1)] with k hq' he' hk
    exact (p k).list_card hk ((p k).covered hq' he').2
  have hr := radius_limit hθ ht htk
  have hs : Tendsto (fun k => √(T k : ℝ)) atTop atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp ht
  have hb : Tendsto (fun k => 1/(T k : ℝ) + B/√(T k : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ht.inv_tendsto_atTop.add (hs.inv_tendsto_atTop.const_mul B)
  apply squeeze_zero' (Eventually.of_forall fun k => by positivity) _ hb
  filter_upwards [hq,he,htk,ht.eventually (eventually_gt_atTop 1),
    (R_limit ht).eventually (eventually_ge_atTop (8*C/θ)),
    hr.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    hK.eventually (eventually_ge_atTop A)] with k hq' he' htK ht' hs' hu' hk
  have hu := (radius_bounds hθ ht' htK).1
  have hf := density_factor hA hk hC hθ ht' htK hs'
  have htz := hTZ (K k) (1-2*radius θ (K k) (T k)) (hA.trans hk)
    (by linarith only [hu']) (by linarith only [hu])
  have ht0 : 0 < T k := by exact_mod_cast (zero_lt_one.trans ht')
  exact (p k).total_bad ht0 hu hu'.le ((p k).covered hq' he').1
    (htz.trans (mul_le_mul_of_nonneg_left hf hB.le))

open Lists

/-- Analytic estimates on nonexceptional pairs after the comparison
with the sharp profile. A zero-free disk is required only in the
mixed hypothesis. The list size and the common weight vary by row. -/
def Estimates (r : ℕ → Row) (p : ∀ k, Products Z G (r k).t) (K : ℕ → ℝ) (δ : ℝ) :=
  ∀ θ : ℝ, 0 < θ → θ < (1-2*δ)/4 →
    ∃ (v : ∀ k, (r k).Values) (ε : ℕ → ℝ),
      Tendsto ε atTop (𝓝 0) ∧
      (∀ᶠ k in atTop, ∀ i, 1 - ε k ≤ (r k).μ.avg (fun x => v k x i)) ∧
      (∀ᶠ k in atTop, ∀ i,
        (r k).μ.avg (fun x => (v k x i)^2) ≤ 1 + (1+δ)/θ + ε k) ∧
      (∀ᶠ k in atTop, ∀ i j, i ≠ j →
        ¬ disk Z (radius θ (K k) (r k).t) ((p k).product i j) →
        (r k).μ.avg (fun x => v k x i * v k x j) ≤ 1 + ε k) ∧
      Tendsto (fun k => (r k).error (v k)) atTop (𝓝 0)

/-- Theorem 20.1 after the sharp moment estimates. No bound for the
fraction of exceptional pairs is assumed. -/
theorem theorem20_1 {r : ℕ → Row} {p : ∀ k, Products Z G (r k).t}
    (hdensity : Density Z) {K : ℕ → ℝ} (hK : Tendsto K atTop atTop)
    (ht : Tendsto (fun k => ((r k).t : ℝ)) atTop atTop)
    {δ M : ℝ} (hd : δ < 1/2)
    (hq : ∀ᶠ k in atTop, ∀ i, ((p k).q i : ℝ) ≤ M*(K k)^δ)
    (hm : Estimates r p K δ) :
    (∀ a : ℝ, 0 < a → a < 1 →
      limsup (fun k => (r k).prob a) atTop ≤
        min 1 (4*(1+δ)/(1-2*δ) * (a/(1-a)))) ∧
    (∀ s : ℕ → ℕ, Tendsto (fun k => (s k : ℝ) / (r k).t) atTop (𝓝 0) →
      Tendsto (fun k => (r k).enough (s k)) atTop (𝓝 1)) := by
  apply growing_lists hd
  intro θ hθ hθ'
  obtain ⟨v,ε,he,h₁,h₂,h₃,h₄⟩ := hm θ hθ hθ'
  refine ⟨v,fun k => (p k).bad (radius θ (K k) (r k).t), ε, he,
    exceptional_pairs p hdensity hK ht hd hθ hq,h₁,h₂,?_,h₄⟩
  filter_upwards [h₃] with k hk
  intro i j hj
  have h := (p k).good hj
  exact hk i j h.1 h.2


/-- The smaller disk in §20.2 avoids all the primitive zeros. At
β = 1+u the logarithmic derivative controls the reciprocal square
at s uniformly with a factor 16/u. -/
theorem zero_distance {ρ s : ℂ} {u : ℝ} (hu : 0 < u)
    (hr : ρ.re ≤ 1) (hz : u < ‖ρ-1‖) (hs : ‖s-1‖ ≤ u/2) :
    1 / ‖s-ρ‖^2 ≤ (16/u) * (((1+(u:ℂ))-ρ)⁻¹).re := by
  let β : ℂ := 1 + u
  have hdist := dist_triangle ρ s 1
  simp only [dist_eq_norm] at hdist
  rw [norm_sub_rev ρ s] at hdist
  have hn : 0 < ‖s-ρ‖ := by linarith
  have hβ := dist_triangle β 1 ρ
  simp only [dist_eq_norm] at hβ
  rw [norm_sub_rev 1 ρ,show β-1 = (u:ℂ) by unfold β; ring,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu] at hβ
  have hsize : ‖β-ρ‖ ≤ 4*‖s-ρ‖ := by linarith
  have hre : u ≤ (β-ρ).re := by simp [β]; linarith
  have h₀ := (hu.trans_le hre).trans_le (Complex.re_le_norm _)
  change _ ≤ (16/u) * (β-ρ)⁻¹.re
  rw [Complex.inv_re,Complex.normSq_eq_norm_sq,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,
    le_div_iff₀ hu]
  have ha := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hsize 2) hu.le
  linarith only [ha,mul_le_mul_of_nonneg_right hre (sq_nonneg ‖s-ρ‖)]

/-- An arbitrary zero indexing includes multiplicities. -/
theorem zero_sum {ι : Type*} (ρ : ι → ℂ) {s : ℂ} {u B : ℝ} (hu : 0 < u)
    (hr : ∀ i, (ρ i).re ≤ 1) (hz : ∀ i, u < ‖ρ i-1‖) (hs : ‖s-1‖ ≤ u/2)
    (hb : ∀ t : Finset ι, ∑ i ∈ t, (((1+(u:ℂ))-ρ i)⁻¹).re ≤ B) :
    ∑' i, 1 / ‖s-ρ i‖^2 ≤ (16/u)*B := by
  have hB : 0 ≤ B := by simpa using hb ∅
  apply tsum_le_of_sum_le' (by positivity : 0 ≤ (16/u)*B)
  intro t
  apply le_trans _ (mul_le_mul_of_nonneg_left (hb t) (by positivity : 0 ≤ 16/u))
  rw [mul_sum]
  exact sum_le_sum fun i _ => zero_distance hu (hr i) (hz i) hs

/-- Actual second-difference estimate of the logarithm in (20.2).
The origin here is the expansion point s = 1. -/
theorem mixed_difference (F : ℂ → ℂ) {r D : ℝ}
    (hf : ∀ x : ℂ, 0 ≤ x.re → ‖x‖ ≤ r → DifferentiableAt ℂ F x)
    (hf' : ∀ x : ℂ, 0 ≤ x.re → ‖x‖ ≤ r → DifferentiableAt ℂ (deriv F) x)
    (hb : ∀ x : ℂ, 0 ≤ x.re → ‖x‖ ≤ r → ‖deriv (deriv F) x‖ ≤ D)
    {z w : ℂ} (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) (hzw : ‖z‖ + ‖w‖ ≤ r) :
    ‖F 0 + F (z+w) - F z - F w‖ ≤ D * ‖w‖ * ‖z‖ := by
  let g := fun x : ℂ => F (x+w) - F x
  let S := Metric.closedBall (0:ℂ) ‖z‖ ∩ {c : ℂ | 0 ≤ c.re}
  have hS : Convex ℝ S := (convex_closedBall _ _).inter (convex_halfSpace_re_ge _)
  have hy (x : ℂ) (hx : x ∈ S) : ‖x‖ ≤ r ∧ ‖x+w‖ ≤ r := by
    have h := Metric.mem_closedBall.mp hx.1
    rw [dist_zero_right] at h
    exact ⟨by linarith [norm_nonneg w],(norm_add_le _ _).trans (by linarith)⟩
  have hd (x : ℂ) (hx : x ∈ S) :
      HasDerivAt g (deriv F (x+w) - deriv F x) x := by
    have h := hy x hx
    simpa [g,Function.comp_def] using
      (((hf (x+w) (by rw [Complex.add_re]; exact add_nonneg hx.2 hw) h.2).hasDerivAt.comp x ((hasDerivAt_id' x).add_const w)).sub
        (hf x hx.2 h.1).hasDerivAt)
  have h₁ (x : ℂ) (hx : x ∈ S) : ‖deriv g x‖ ≤ D * ‖w‖ := by
    rw [(hd x hx).deriv]
    have he := hy x hx
    have h := ((convex_closedBall (0:ℂ) r).inter (convex_halfSpace_re_ge 0)).norm_image_sub_le_of_norm_deriv_le
      (f := deriv F) (fun y hy' => hf' y hy'.2 (by simpa [Metric.mem_closedBall] using hy'.1))
      (fun y hy' => hb y hy'.2 (by simpa [Metric.mem_closedBall] using hy'.1))
      (x := x) (y := x+w) ⟨by simpa [Metric.mem_closedBall] using he.1,hx.2⟩
      ⟨by simpa [Metric.mem_closedBall] using he.2,show 0 ≤ (x+w).re from add_nonneg hx.2 hw⟩
    simpa using h
  have h := hS.norm_image_sub_le_of_norm_deriv_le (f := g)
    (fun x hx => (hd x hx).differentiableAt) h₁
    (x := 0) (y := z) (by simp [S]) (by simp [S,hz])
  rw [sub_zero,show g z - g 0 = F 0 + F (z+w) - F z - F w by unfold g; rw [zero_add]; ring] at h
  exact h


/-- A logarithm on the shifted right half-disk. The functions L and F
are written in the variable s−1. -/
structure LogData (L F : ℂ → ℂ) (r D : ℝ) : Prop where
  eqn : ∀ x : ℂ, 0 ≤ x.re → ‖x‖ ≤ r → L x = Complex.exp (F x)
  diff : ∀ x : ℂ, 0 ≤ x.re → ‖x‖ ≤ r → DifferentiableAt ℂ F x
  diff' : ∀ x : ℂ, 0 ≤ x.re → ‖x‖ ≤ r → DifferentiableAt ℂ (deriv F) x
  second : ∀ x : ℂ, 0 ≤ x.re → ‖x‖ ≤ r → ‖deriv (deriv F) x‖ ≤ D

theorem ratio {L F : ℂ → ℂ} {r D : ℝ} (h : LogData L F r D)
    {z w : ℂ} (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) (hzw : ‖z‖ + ‖w‖ ≤ r) :
    L 0 * L (z+w) / (L z * L w) =
      Complex.exp (F 0 + F (z+w) - F z - F w) := by
  rw [h.eqn 0 (by simp) (by rw [norm_zero]; linarith [norm_nonneg z,norm_nonneg w]),
    h.eqn z hz (by linarith [norm_nonneg w]), h.eqn w hw (by linarith [norm_nonneg z]),
    h.eqn (z+w) (show 0 ≤ z.re + w.re from add_nonneg hz hw) ((norm_add_le z w).trans hzw),
    sub_sub,Complex.exp_sub,Complex.exp_add,Complex.exp_add]

/-- Equation (20.2) for arbitrary bounded families of complex increments
already scaled by U. A derivative term O(U²/R) and any o(U²) correction
are allowed. Neither first derivative is assumed small. -/
theorem ratio_limit {L F : ℕ → ℂ → ℂ} {U r D : ℕ → ℝ} {M : ℝ}
    (hU : ∀ᶠ k in atTop, 0 < U k)
    (hr : Tendsto (fun k => r k * U k) atTop atTop)
    (hd : Tendsto (fun k => D k / (U k)^2) atTop (𝓝 0))
    (h : ∀ᶠ k in atTop, LogData (L k) (F k) (r k) (D k))
    {z w : ℕ → ℂ}
    (hz : ∀ᶠ k in atTop, 0 ≤ (z k).re ∧ ‖z k‖ ≤ M/U k)
    (hw : ∀ᶠ k in atTop, 0 ≤ (w k).re ∧ ‖w k‖ ≤ M/U k) :
    Tendsto (fun k => L k 0 * L k (z k + w k) / (L k (z k) * L k (w k))) atTop (𝓝 1) := by
  have hrs : ∀ᶠ k in atTop, ‖z k‖ + ‖w k‖ ≤ r k := by
    filter_upwards [hU,hz,hw,hr.eventually (eventually_ge_atTop (M+M))] with k hu h₁ h₂ h₃
    apply (add_le_add h₁.2 h₂.2).trans
    rw [← add_div,div_le_iff₀ hu]
    exact h₃
  let E := fun k => F k 0 + F k (z k + w k) - F k (z k) - F k (w k)
  have he : Tendsto E atTop (𝓝 0) := by
    have hd' : Tendsto (fun k => D k / (U k)^2 * M^2) atTop (𝓝 0) := by
      simpa only [zero_mul] using hd.mul_const (M^2)
    apply squeeze_zero_norm' _ hd'
    filter_upwards [hU,h,hrs,hz,hw] with k hu h₀ h₁ h₂ h₃
    have hD := (norm_nonneg _).trans (h₀.second (z k) h₂.1 (by linarith [norm_nonneg (w k)]))
    apply (mixed_difference (F k) h₀.diff h₀.diff' h₀.second h₂.1 h₃.1 h₁).trans
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul h₃.2 h₂.2 (norm_nonneg _)
      ((norm_nonneg _).trans h₃.2)) hD).trans
    exact le_of_eq (by field_simp; ring)
  have ha : Tendsto (fun k => Complex.exp (E k)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Complex.continuous_exp.tendsto (0:ℂ)).comp he
  apply ha.congr'
  filter_upwards [h,hrs,hz,hw] with k h₀ h₁ h₂ h₃ using (ratio h₀ h₂.1 h₃.1 h₁).symm


/-- The endpoint-singular sum in the last step of §20.1. The gain
comes from a telescoping envelope, also valid when the sum is empty. -/
theorem inv_sqrt_sum (n : ℕ) :
    ∑ i ∈ range n, 1/√((i:ℝ)+1) ≤ 2*√(n : ℝ) := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have hh := Real.sqrt_le_sqrt (show (i:ℝ) ≤ (i:ℝ) + 1 by linarith)
    have hs := Real.sq_sqrt (by positivity : (0:ℝ) ≤ i)
    have ht := Real.sq_sqrt (by positivity : (0:ℝ) ≤ (i:ℝ) + 1)
    have h : 1/√((i:ℝ)+1) ≤ 2*(√((i:ℝ)+1)-√(i:ℝ)) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [ht,hs,sq_nonneg (√((i:ℝ)+1)-√(i:ℝ))]
    linarith only [ih,h]

theorem inverse_quarter {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1/√(√(x*y)) ≤ 1/√x + 1/√y := by
  rcases le_total x y with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply one_div_le_one_div_of_le (by positivity)
    exact Real.sqrt_le_sqrt (Real.le_sqrt_of_sq_le (by nlinarith))
  · apply le_add_of_nonneg_of_le (by positivity)
    apply one_div_le_one_div_of_le (by positivity)
    exact Real.sqrt_le_sqrt (Real.le_sqrt_of_sq_le (by nlinarith))

/-- With T = n+1 and m = i+1, the arguments are m and T−m. -/
theorem frequency_sum (n : ℕ) :
    ∑ i ∈ range n, 1 / √(√(((i:ℝ)+1) * ((n-i:ℕ):ℝ))) ≤ 4*√(n : ℝ) := by
  let f := fun i : ℕ => 1/√((i:ℝ)+1)
  calc
    _ ≤ ∑ i ∈ range n, (f i + f (n-1-i)) := by
      refine sum_le_sum fun i hi => ?_
      have he := mem_range.mp hi
      have h' : 0 < n-i := Nat.sub_pos_of_lt he
      have eq : ((n-i:ℕ):ℝ) = ((n-1-i:ℕ):ℝ) + 1 := by
        exact_mod_cast (show n-i = n-1-i+1 by omega)
      have h := inverse_quarter (by positivity : 0 < (i:ℝ)+1)
        (by positivity : 0 < ((n-i:ℕ):ℝ))
      rw [eq] at h ⊢
      exact h
    _ ≤ _ := by
      rw [sum_add_distrib,sum_range_reflect]
      have h : ∑ i ∈ range n, f i ≤ 2 * √(n:ℝ) := inv_sqrt_sum n
      linarith only [h]




/-- Scaling the preceding estimate back to the original conductor
variables cancels g₂ completely. -/
theorem scaled_frequencies (n : ℕ) {g₁ g₂ : ℝ} (h₁ : 1 ≤ g₁) (h₂ : 0 < g₂) :
    √(g₂/g₁) * (∑ i ∈ range n, 1 / √(√(((i:ℝ)+1) * ((n-i:ℕ):ℝ)))) ≤
      4 * √(g₁*g₂*((n:ℝ)+1)) / g₁ := by
  have hg := one_pos.trans_le h₁
  apply (mul_le_mul_of_nonneg_left (frequency_sum n) (Real.sqrt_nonneg _)).trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  field_simp
  rw [div_le_div_iff₀ hg (by positivity)]
  linarith only [mul_pos (pow_pos hg 2) h₂]

/-- Cancellation of the terms of degree 1 in the normalized
unramified local polynomial of §20.3. h=1/p, x=p^(−s), y=p^(−v).
The remainder after clearing (1−h)² is explicitly quadratic in h. -/
theorem local_remainder (h e x y : ℂ) :
    (1-h)^2 + (1-e)*h*(1-h)*(x+y) + ((1-2*h)*e+h)*h*x*y -
      (1-h)^2 * (1 + h*((1-e)*(x+y)+e*x*y)) =
      h^2 * ((1-h)*(1-e)*(x+y)+(1-h*e)*x*y) := by
  ring

end QuadraticTwists.Exceptions
