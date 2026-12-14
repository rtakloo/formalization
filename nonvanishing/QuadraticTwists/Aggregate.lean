import Mathlib.Analysis.PSeries
import QuadraticTwists.Lattice
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Summation in §§8 and 9 of *Quadratic twists in a single weight*

The finite estimates here begin with an explicit decomposition into
diagonal, saddle remainder and dyadic terms. The earlier trace, saddle,
separation and oscillatory calculations needed to construct that decomposition
are separate obligations. They are not consequences of this file.
-/

noncomputable section
open Real Finset
namespace QuadraticTwists.Aggregate

/-- Positive indices up to a real endpoint. -/
def indices (R : ℝ) : Finset ℕ := Icc 1 ⌊R⌋₊

theorem pos_index {R : ℝ} {u : ℕ} (hu : u ∈ indices R) : 0 < (u : ℝ) := by
  exact_mod_cast show 0 < u from (mem_Icc.mp hu).1

theorem le_index {R : ℝ} {u : ℕ} (hu : u ∈ indices R) (h : 0 ≤ R) : (u : ℝ) ≤ R :=
  le_trans (Nat.cast_le.mpr (mem_Icc.mp hu).2) (Nat.floor_le h)

theorem card_indices {R : ℝ} (h : 0 ≤ R) : ((indices R).card : ℝ) ≤ R := by
  simpa [indices, Nat.card_Icc] using Nat.floor_le h

/-- The convergent sum over u or e. Zero contributes zero. -/
def decay (u : ℕ) := 1 / ((u : ℝ) * √(u : ℝ))
def Z := ∑' n : ℕ, decay n

theorem decay_nonneg (u : ℕ) : 0 ≤ decay u := by unfold decay; positivity

theorem decay_summable : Summable decay := by
  apply (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3/2)).congr
  intro n
  rw [decay, Real.sqrt_eq_rpow, show (3/2:ℝ) = 1 + 1/2 by norm_num,
    Real.rpow_add_of_nonneg (Nat.cast_nonneg _) (by norm_num) (by norm_num), Real.rpow_one]

theorem Z_nonneg : 0 ≤ Z := tsum_nonneg decay_nonneg

theorem decay_sum (s : Finset ℕ) : ∑ u ∈ s, decay u ≤ Z :=
  decay_summable.sum_le_tsum _ (fun i _ => decay_nonneg i)

/-- A finite triangular majorization, also valid for the mixed moment. -/
theorem saddle_sum {R : ℝ} (hR : 0 < R) :
    (∑ u ∈ indices R, ∑ v ∈ indices (R/u), √(v : ℝ) / (u : ℝ)) ≤ R * √R * Z := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (decay_sum (indices R)) (by positivity))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro u hu
  have hu' := pos_index hu
  calc
    _ ≤ ∑ _v ∈ indices (R/u), √(R/u) / (u : ℝ) := by
      apply sum_le_sum
      intro v hv
      exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (le_index hv (by positivity))) hu'.le
    _ ≤ (R/u) * (√(R/u) / (u : ℝ)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_indices (by positivity)) (by positivity)
    _ ≤ R * √R * decay u := by
      have hu1 : (1:ℝ) ≤ u := by exact_mod_cast (mem_Icc.mp hu).1
      rw [decay, Real.sqrt_div hR.le]
      field_simp
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) hu1

/-- The Möbius variable divides v even at common primes of the conductors. -/
theorem rescale {A B C D q₀ v e : ℕ} (he : 0 < e) (hc : e.Coprime q₀)
    (eqn : A*(e*B)+(e*C)*D = q₀^2*v) :
    ∃ w : ℕ, v = e*w ∧ A*B+C*D = q₀^2*w := by
  have hd : e ∣ q₀^2*v := ⟨A*B+C*D, by rw [← eqn]; ring⟩
  obtain ⟨w,hw⟩ := (hc.pow_right 2).dvd_of_dvd_mul_left hd
  refine ⟨w,hw,Nat.eq_of_mul_eq_mul_left he ?_⟩
  calc
    _ = A*(e*B)+(e*C)*D := by ring
    _ = q₀^2*v := eqn
    _ = _ := by rw [hw]; ring

theorem phase_rescale {x y t : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Projection.phase (t*x) (t*y) = Projection.phase x y := by
  unfold Projection.phase
  rw [Real.mul_rpow ht.le hx, Real.mul_rpow ht.le hy,
    mul_div_mul_left _ _ (by positivity : t^(1/2:ℝ) ≠ 0)]

/-- Bounds for a lattice modulus Q = (q/g)². -/
theorem modulus {q Q : ℝ} (hQ : 0 < Q) (hq : 0 < q) (hle : Q ≤ q^2) :
    Q^(2/3:ℝ) ≤ q^(4/3:ℝ) ∧ Q^(1/3:ℝ) ≤ q^(2/3:ℝ) := by
  constructor
  · refine (Real.rpow_le_rpow hQ.le hle (by norm_num : (0:ℝ) ≤ 2/3)).trans_eq ?_
    rw [← Real.rpow_natCast_mul hq.le]
    norm_num
  · refine (Real.rpow_le_rpow hQ.le hle (by norm_num : (0:ℝ) ≤ 1/3)).trans_eq ?_
    rw [← Real.rpow_natCast_mul hq.le]
    norm_num

variable {K q R U V Q : ℝ}

/-- The global range implies the exact range needed by Lemma 3.1. -/
theorem lattice_range (hq : 0 < q) (hR : 0 ≤ R)
    (h : q^(4/3:ℝ)*R ≤ K^(2/3:ℝ)) (hQ : 0 < Q) (hle : Q ≤ q^2)
    {u e : ℕ} (hu : u ∈ indices R) (he : e ∈ indices R)
    (hV : V ≤ Q*R/((u : ℝ)*e)) : V ≤ K^(2/3:ℝ)*Q^(1/3:ℝ) := by
  have hu1 : (1:ℝ) ≤ u := by exact_mod_cast (mem_Icc.mp hu).1
  have he1 : (1:ℝ) ≤ e := by exact_mod_cast (mem_Icc.mp he).1
  have h₁ : Q^(2/3:ℝ)*R ≤ K^(2/3:ℝ) :=
    (mul_le_mul_of_nonneg_right (modulus hQ hq hle).1 hR).trans h
  refine hV.trans ((div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hu1 he1)).trans ?_)
  apply le_trans _ (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ Q^(1/3:ℝ)))
  rw [mul_right_comm, ← Real.rpow_add hQ, show (2/3:ℝ)+1/3=1 by norm_num, Real.rpow_one]

/-- Convert a weighted estimate on one box to a bound with no V-loss. -/
theorem box_bound (hq : 0 < q) (hR : 0 < R) (hQ : 0 < Q) (hle : Q ≤ q^2)
    {u e : ℕ} (hu : u ∈ indices R) (he : e ∈ indices R)
    (hV0 : 0 < V) (hUV : U ≤ V) (hV : V ≤ Q*R/((u : ℝ)*e)) :
    √(Q/V) * Q^(-(2/3:ℝ)) * √(U*V) ≤ q^(2/3:ℝ)*√R/(√(u:ℝ)*√(e:ℝ)) := by
  have hu' := pos_index hu
  have he' := pos_index he
  calc
    _ = Q^(-(2/3:ℝ)) * √Q * √U := by
      rw [Real.sqrt_div hQ.le, mul_comm U V, Real.sqrt_mul hV0.le]
      have : 0 < √V := by positivity
      field_simp
      ring
    _ ≤ Q^(-(2/3:ℝ)) * √Q * √(Q*R/((u:ℝ)*e)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hUV.trans hV)) (by positivity)
    _ = Q^(1/3:ℝ)*√R/(√(u:ℝ)*√(e:ℝ)) := by
      rw [Real.sqrt_div (by positivity),Real.sqrt_mul hQ.le, Real.sqrt_mul hu'.le]
      have hid : Q^(-(2/3:ℝ))*Q = Q^(1/3:ℝ) := by
        rw [← Real.rpow_add_one hQ.ne',show -(2/3:ℝ)+1 = 1/3 by norm_num]
      rw [← hid]
      have hh := Real.sq_sqrt hQ.le
      field_simp
      ring_nf
      rw [hh]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (modulus hQ hq hle).2 (by positivity)) (by positivity)


/-- The normalization in equation (8.1). -/
theorem weight_rescale {x y g e w : ℝ}
    (hg : 0 < g) (he : 0 < e) (hx : 0 < x) (hy : 0 < y) :
    1 / (√(e*w) * ((g^2*e*x)*(g^2*e*y))^(1/4:ℝ)) =
    1 / (g*e) * (1 / (√w*(x*y)^(1/4:ℝ))) := by
  have h₁ : (g^4)^(1/4:ℝ) = g := by
    rw [← Real.rpow_natCast_mul hg.le]; norm_num
  have h₂ : (e^2)^(1/4:ℝ) = √e := by
    rw [← Real.rpow_natCast_mul he.le, Real.sqrt_eq_rpow]; norm_num
  rw [show (g^2*e*x)*(g^2*e*y) = g^4 * e^2 * (x*y) by ring,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    h₁,h₂,Real.sqrt_mul he.le]
  rw [show √e * √w * (g * √e * (x*y)^(1/4:ℝ)) = g*e * (√w * (x*y)^(1/4:ℝ)) by
    ring_nf; rw [Real.sq_sqrt he.le]; ring]
  simp only [one_div,mul_inv]

/-- Target scale, with the harmless K^ε factors kept separate. -/
def scale (K q R : ℝ) := K^(-(1/3:ℝ)) * q^(2/3:ℝ) * √R

theorem scale_pos (hK : 0 < K) (hq : 0 < q) (hR : 0 < R) :
    0 < scale K q R := by unfold scale; positivity

theorem saddle_scale (hK : 1 ≤ K) (hq : 1 ≤ q) (hR : 1 ≤ R)
    (h : q^(4/3:ℝ)*R ≤ K^(2/3:ℝ)) :
    K^(-(3/2:ℝ)) * q^2 * (R*√R) ≤ scale K q R * K^(-(1/2:ℝ)) := by
  have hK' : 0 < K := by linarith
  have hq' : 0 < q := by linarith
  have hR' : 0 < R := by linarith
  calc
    _ = K^(-(3/2:ℝ)) * q^(2/3:ℝ)*√R * (q^(4/3:ℝ)*R) := by
      have he : q^(2/3:ℝ)*q^(4/3:ℝ) = q^2 := by
        rw [← Real.rpow_add hq', show (2/3:ℝ)+4/3=2 by norm_num, Real.rpow_two]
      rw [← he]
      ring
    _ ≤ K^(-(3/2:ℝ)) * q^(2/3:ℝ)*√R * K^(2/3:ℝ) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      have he : K^(-(3/2:ℝ))*K^(2/3:ℝ) = K^(-(1/3:ℝ))*K^(-(1/2:ℝ)) := by
        rw [← Real.rpow_add hK', ← Real.rpow_add hK']; norm_num
      unfold scale
      rw [show ∀ a b c d : ℝ, a*b*c*d = a*d*b*c by intros; ring, he]
      ring

theorem diagonal_scale (hK : 1 ≤ K) (hq : 1 ≤ q) (hR : 1 ≤ R)
    (h : q^(4/3:ℝ)*R ≤ K^(2/3:ℝ)) :
    R/K ≤ scale K q R := by
  have hK' : 0 < K := by linarith
  have hq' : 0 < q := by linarith
  have hr : R ≤ K^(2/3:ℝ) :=
    (le_mul_of_one_le_left (by linarith) (Real.one_le_rpow hq (by norm_num))).trans h
  calc
    _ ≤ K^(2/3:ℝ)/K := div_le_div_of_nonneg_right hr hK'.le
    _ = K^(-(1/3:ℝ)) := by
      rw [← Real.rpow_sub_one hK'.ne',show (2/3:ℝ)-1 = -(1/3) by norm_num]
    _ ≤ K^(-(1/3:ℝ)) * q^(2/3:ℝ) :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hq (by norm_num))
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hR)


/-- A packet of dyadic boxes for each g,u,e. The mass pays for the
separation, Mellin integrals, logarithms, the implicit constant in
the lattice bound and both signs. The global factor K^(-1/2)/(ue)
remains outside. The coefficients are independent of β. -/
structure Packet where
  boxes : Finset ℕ
  U : ℕ → ℝ
  V : ℕ → ℝ
  mass : ℕ → ℝ
  coeff : ℕ → ℕ → ℝ

def test (R : ℝ) (β f : ℕ → ℝ) := ∑ r ∈ indices R, β r * f r

def packetValue (p : Packet) (R : ℝ) (β : ℕ → ℝ) :=
  ∑ b ∈ p.boxes, test R β (p.coeff b)

def envelope (Q U V : ℝ) := √(Q/V) * Q^(-(2/3:ℝ)) * √(U*V)

open MeasureTheory

/-- A Mellin representation may include finite counting measures for
the separated terms and the two signs. Coefficients are normalized to
the unit ball. All scalar factors occur in the integrable amplitude. -/
structure IntegralBox where
  Ω : Type
  measurable : MeasurableSpace Ω
  μ : Measure Ω
  s : Finset Lattice.Pt
  q : ℤ
  M : Ω → ℝ
  A : Ω → ℤ → ℂ
  B : Ω → ℤ → ℂ
  L : Ω → ℤ → ℂ
  amp : Ω → ℂ

attribute [local instance] IntegralBox.measurable

def integrand (f : IntegralBox) (x : f.Ω) :=
  f.amp x * Lattice.W f.s f.q (f.M x) (f.A x) (f.B x) (f.L x)

structure Realizes (f : IntegralBox) (K Q U V C mass value : ℝ) : Prop where
  modulus : (f.q:ℝ) = Q
  data : Lattice.Data f.s f.q K U V ((U*V)^(3/2:ℝ)/(K*Q^2))
  phase : ∀ x, f.M x = K ∨ f.M x = 2-K
  a : ∀ x, Lattice.bounded (f.A x)
  b : ∀ x, Lattice.bounded (f.B x)
  l : ∀ x, Lattice.bounded (f.L x)
  int : Integrable f.amp f.μ
  full : Integrable (integrand f) f.μ
  repr : value = (∫ x, integrand f x ∂f.μ).re
  cost : (∫ x, ‖f.amp x‖ ∂f.μ) * (240*C * √(log (2*U))) ≤ mass * √(Q/V)

theorem integrate_box {f : IntegralBox} {C mass value : ℝ}
    (h : Realizes f K Q U V C mass value) (vd : Lattice.Differencing)
    (cf : Lattice.FirstDerivative C) (hc : 1 ≤ C)
    (v : V ≤ K^(2/3:ℝ)*Q^(1/3:ℝ)) :
    |value| ≤ mass * (K^(1/6:ℝ) * envelope Q U V) := by
  let T := 240*C * K^(1/6:ℝ) * Q^(-(2/3:ℝ)) * (U*V)^(1/2:ℝ) * √(log (2*U))
  have hv : V ≤ K^(2/3:ℝ)*(f.q:ℝ)^(1/3:ℝ) := by rw [h.modulus]; exact v
  have ht : ∀ x, ‖integrand f x‖ ≤ ‖f.amp x‖ * T := by
    intro x
    have hz := (Lattice.trilinear h.data vd cf hc hv (h.a x) (h.b x) (h.l x) (h.phase x)).2
    rw [h.modulus] at hz
    rw [integrand,norm_mul]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  have hq : 0 < Q := by rw [← h.modulus]; linarith [h.data.q]
  have hk : 0 < K := by linarith [h.data.k]
  have hu : 0 < U := by linarith [h.data.u]
  have hv' : 0 < V := by linarith [h.data.v]
  rw [h.repr]
  refine (Complex.abs_re_le_norm _).trans ?_
  refine (norm_integral_le_of_norm_le (h.int.norm.mul_const T)
    (Filter.Eventually.of_forall ht)).trans ?_
  rw [integral_mul_const]
  unfold envelope T
  rw [Real.sqrt_eq_rpow (U*V)]
  have hh := mul_le_mul_of_nonneg_right h.cost
    (show 0 ≤ K^(1/6:ℝ) * Q^(-(2/3:ℝ)) * (U*V)^(1/2:ℝ) by positivity)
  convert hh using 1 <;> ring

structure BoxEstimates (p : Packet) (K Q R B : ℝ) (u e : ℕ) : Prop where
  cost : ∑ b ∈ p.boxes, p.mass b ≤ B
  mass_nonneg : ∀ b ∈ p.boxes, 0 ≤ p.mass b
  size : ∀ b ∈ p.boxes, 1 ≤ p.U b ∧ p.U b ≤ p.V b ∧ p.V b ≤ Q*R/((u:ℝ)*e)
  differencing : Lattice.Differencing
  separated : ∃ C : ℝ, 1 ≤ C ∧ Lattice.FirstDerivative C ∧
    ∀ b ∈ p.boxes, ∀ β : ℕ → ℝ, (∀ r, |β r| ≤ 1) →
    ∃ f : IntegralBox, Realizes f K Q (p.U b) (p.V b) C (p.mass b) (test R β (p.coeff b))

theorem BoxEstimates.oscillation {p : Packet} {B : ℝ} {u e : ℕ}
    (h : BoxEstimates p K Q R B u e) (b : ℕ) (hb : b ∈ p.boxes)
    (hv : p.V b ≤ K^(2/3:ℝ)*Q^(1/3:ℝ))
    (β : ℕ → ℝ) (hβ : ∀ r, |β r| ≤ 1) :
    |test R β (p.coeff b)| ≤ p.mass b * (K^(1/6:ℝ) * envelope Q (p.U b) (p.V b)) := by
  obtain ⟨C,hc,cf,hs⟩ := h.separated
  obtain ⟨f,hf⟩ := hs b hb β hβ
  exact integrate_box hf h.differencing cf hc hv

variable {B : ℝ} {β : ℕ → ℝ}

theorem packet_bound (hK : 1 ≤ K) (hq : 1 ≤ q) (hR : 1 ≤ R)
    (h : q^(4/3:ℝ)*R ≤ K^(2/3:ℝ)) (hQ : 0 < Q) (hle : Q ≤ q^2)
    {u e : ℕ} (hu : u ∈ indices R) (he : e ∈ indices R)
    {p : Packet} (hp : BoxEstimates p K Q R B u e) (hβ : ∀ r, |β r| ≤ 1) :
    |K^(-(1/2:ℝ)) / ((u:ℝ)*e) * packetValue p R β| ≤
      B * scale K q R * decay u * decay e := by
  have hK' : 0 < K := by linarith
  have hq' : 0 < q := by linarith
  have hR' : 0 < R := by linarith
  have hu' := pos_index hu
  have he' := pos_index he
  let D := K^(1/6:ℝ)*(q^(2/3:ℝ)*√R/(√(u:ℝ)*√(e:ℝ)))
  have hv : |packetValue p R β| ≤ B*D := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right hp.cost (show 0 ≤ D by unfold D; positivity))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro b hb
    obtain ⟨hU,hUV,hV⟩ := hp.size b hb
    have hr := lattice_range hq' hR'.le h hQ hle hu he hV
    refine (hp.oscillation b hb hr β hβ).trans ?_
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (box_bound hq' hR' hQ hle hu he
        (by linarith : 0 < p.V b) hUV hV) (by positivity)) (hp.mass_nonneg b hb)
  rw [abs_mul,abs_of_pos (show 0 < K^(-(1/2:ℝ)) / ((u:ℝ)*e) by positivity)]
  apply (mul_le_mul_of_nonneg_left hv (by positivity :
    0 ≤ K^(-(1/2:ℝ)) / ((u:ℝ)*e))).trans_eq
  have ht : K^(-(1/3:ℝ)) = K^(-(1/2:ℝ))*K^(1/6:ℝ) := by
    rw [← Real.rpow_add hK']; norm_num
  unfold D scale decay
  rw [ht]
  field_simp
  ring


/-- Real projections of the trace expansion after applying constant phases
and dividing by √r. The common period q can also be used for fixed pairs. -/
structure Expansion where
  divisors : Finset ℕ
  Q : ℕ → ℝ
  diag : ℕ → ℝ
  saddle : ℕ → ℕ → ℝ
  packets : ℕ → ℕ → ℕ → Packet

def leading (D : Expansion) (K R : ℝ) (β : ℕ → ℝ) :=
  ∑ g ∈ D.divisors, ∑ u ∈ indices R, ∑ e ∈ indices R,
    K^(-(1/2:ℝ)) / ((u:ℝ)*e) * packetValue (D.packets g u e) R β

def remainder (D : Expansion) (R : ℝ) (β : ℕ → ℝ) :=
  ∑ u ∈ indices R, ∑ v ∈ indices (R/u), β (u*v) * D.saddle u v

def dual (R : ℝ) (β E : ℕ → ℝ) :=
  ∑ r ∈ indices R, β r * E r / √(r:ℝ)

def weighted (R : ℝ) (E : ℕ → ℝ) :=
  ∑ r ∈ indices R, |E r| / √(r:ℝ)

/-- Manuscript-specific obligations preceding the final summation. -/
structure Estimates (D : Expansion) (E : ℕ → ℝ) (K q R B : ℝ) : Prop where
  split : ∀ β : ℕ → ℝ, (∀ r, |β r| ≤ 1) →
    dual R β E = test R β D.diag + remainder D R β + leading D K R β
  diagonal : ∀ r ∈ indices R, |D.diag r| ≤ B/K
  error : ∀ u ∈ indices R, ∀ v ∈ indices (R/u),
    |D.saddle u v| ≤ B * K^(-(3/2:ℝ)) * q^2 * (√(v:ℝ) / (u:ℝ))
  count : (D.divisors.card : ℝ) ≤ B
  moduli : ∀ g ∈ D.divisors, 0 < D.Q g ∧ D.Q g ≤ q^2
  boxes : ∀ g ∈ D.divisors, ∀ u ∈ indices R, ∀ e ∈ indices R,
    BoxEstimates (D.packets g u e) K (D.Q g) R B u e

variable {D : Expansion} {E : ℕ → ℝ}

theorem sum_decay (s : Finset ℕ) (f : ℕ → ℝ) (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, |f i| ≤ B * decay i) : |∑ i ∈ s, f i| ≤ B * Z := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hf).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (decay_sum s) hB


theorem leading_bound (hK : 1 ≤ K) (hq : 1 ≤ q) (hR : 1 ≤ R) (hB : 1 ≤ B)
    (h : q^(4/3:ℝ)*R ≤ K^(2/3:ℝ)) (H : Estimates D E K q R B)
    (hβ : ∀ r, |β r| ≤ 1) :
    |leading D K R β| ≤ B^2 * scale K q R * Z^2 := by
  have hs := scale_pos (K := K) (q := q) (R := R) (by linarith) (by linarith) (by linarith)
  have hb : 0 ≤ B := by linarith
  have hz := Z_nonneg
  have hb' : ∀ g ∈ D.divisors,
      |∑ u ∈ indices R, ∑ e ∈ indices R,
        K^(-(1/2:ℝ)) / ((u:ℝ)*e) * packetValue (D.packets g u e) R β| ≤
        B * scale K q R * Z * Z := by
    intro g hg
    apply sum_decay _ _ (by positivity)
    intro u hu
    rw [mul_right_comm]
    apply sum_decay _ _ (mul_nonneg (by positivity) (decay_nonneg u))
    intro e he
    exact packet_bound hK hq hR h (H.moduli g hg).1 (H.moduli g hg).2 hu he
      (H.boxes g hg u hu e he) hβ
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hb').trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right H.count (by positivity :
    0 ≤ B * scale K q R * Z * Z)).trans_eq (by ring)

theorem bounded_factor {a b : ℝ} (ha : |a| ≤ 1) : |a*b| ≤ |b| := by
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ha

theorem remainder_bound (hK : 1 ≤ K) (hq : 1 ≤ q) (hR : 1 ≤ R) (hB : 1 ≤ B)
    (h : q^(4/3:ℝ)*R ≤ K^(2/3:ℝ)) (H : Estimates D E K q R B)
    (hβ : ∀ r, |β r| ≤ 1) :
    |remainder D R β| ≤ B * scale K q R * Z := by
  have hK' : 0 < K := by linarith
  have hb : 0 ≤ B := by linarith
  have hs := scale_pos (K := K) (q := q) (R := R) hK' (by linarith) (by linarith)
  let A := B * K^(-(3/2:ℝ)) * q^2
  have ha : 0 ≤ A := by unfold A; positivity
  calc
    _ ≤ A * (∑ u ∈ indices R, ∑ v ∈ indices (R/u), √(v:ℝ)/(u:ℝ)) := by
      rw [Finset.mul_sum]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro u hu
      rw [Finset.mul_sum]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro v hv
      exact (bounded_factor (hβ (u*v))).trans (H.error u hu v hv)
    _ ≤ A * (R*√R*Z) := mul_le_mul_of_nonneg_left (saddle_sum (by linarith)) ha
    _ = B * (K^(-(3/2:ℝ))*q^2*(R*√R)) * Z := by unfold A; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hb) Z_nonneg
      exact (saddle_scale hK hq hR h).trans
        (mul_le_of_le_one_right hs.le (Real.rpow_le_one_of_one_le_of_nonpos hK (by norm_num)))

theorem diagonal_bound (hK : 1 ≤ K) (hq : 1 ≤ q) (hR : 1 ≤ R) (hB : 1 ≤ B)
    (h : q^(4/3:ℝ)*R ≤ K^(2/3:ℝ)) (H : Estimates D E K q R B)
    (hβ : ∀ r, |β r| ≤ 1) :
    |test R β D.diag| ≤ B * scale K q R := by
  have hK' : 0 < K := by linarith
  have hb : 0 ≤ B := by linarith
  calc
    _ ≤ ∑ _r ∈ indices R, B/K :=
      (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun r hr => (bounded_factor (hβ r)).trans (H.diagonal r hr))
    _ ≤ R*(B/K) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_indices (by linarith)) (by positivity)
    _ = B*(R/K) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (diagonal_scale hK hq hR h) hb


/-- Test against the signs of the errors to recover the weighted ℓ¹ norm. -/
theorem duality {T : ℝ} (h : ∀ β : ℕ → ℝ, (∀ r, |β r| ≤ 1) → dual R β E ≤ T) :
    weighted R E ≤ T := by
  let b := fun r => if E r < 0 then (-1 : ℝ) else 1
  have hb : ∀ r, |b r| ≤ 1 := by intro r; unfold b; split <;> norm_num
  apply le_trans _ (h b hb)
  apply sum_le_sum
  intro r _
  dsimp [b]
  split
  · rename_i hr; simp [abs_of_neg hr]
  · rename_i hr; simp [abs_of_nonneg (not_lt.mp hr)]

/-- The finite summation step of §8 before absorbing any K^ε losses. -/
theorem finite_bound (hK : 1 ≤ K) (hq : 1 ≤ q) (hR : 1 ≤ R) (hB : 1 ≤ B)
    (h : q^(4/3:ℝ)*R ≤ K^(2/3:ℝ)) (H : Estimates D E K q R B) :
    weighted R E ≤ B^2 * (1 + Z + Z^2) * scale K q R := by
  apply duality
  intro β hβ
  rw [H.split β hβ]
  have hs := scale_pos (K := K) (q := q) (R := R) (by linarith) (by linarith) (by linarith)
  have hz := Z_nonneg
  have hbb : B ≤ B^2 := by nlinarith
  have hd := (le_abs_self _).trans (diagonal_bound hK hq hR hB h H hβ)
  have hr := (le_abs_self _).trans (remainder_bound hK hq hR hB h H hβ)
  have hl := (le_abs_self _).trans (leading_bound hK hq hR hB h H hβ)
  have hd' := hd.trans (mul_le_mul_of_nonneg_right hbb hs.le)
  have hr' := hr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbb hs.le) hz)
  linarith only [hd',hr',hl]

def constant (C : ℝ) := C^2 * (1 + Z + Z^2)

theorem constant_pos {C : ℝ} (hC : 1 ≤ C) : 0 < constant C := by
  have hc : 0 < C := by linarith
  have hz := Z_nonneg
  unfold constant
  positivity

/-- §8 for any real error function. The dependence on η lies entirely
in constructing the expansion. This step uses the second range alone. -/
theorem weighted_bound {ε C : ℝ} (hK : 1 ≤ K) (hq : 1 ≤ q) (hR : 1 ≤ R)
    (hC : 1 ≤ C) (hε : 0 < ε) (h : q^(4/3:ℝ)*R ≤ K^(2/3:ℝ))
    (H : Estimates D E K q R (C*K^(ε/2))) :
    weighted R E ≤ constant C * K^(-(1/3:ℝ)+ε) * q^(2/3:ℝ) * √R := by
  have hb := one_le_mul_of_one_le_of_one_le hC
    (Real.one_le_rpow hK (by positivity : 0 ≤ ε/2))
  have hk : 0 < K := by linarith
  refine (finite_bound hK hq hR hb h H).trans_eq ?_
  unfold constant scale
  rw [mul_pow,← Real.rpow_mul_natCast hk.le,show ε/2*(↑(2:ℕ):ℝ)=ε by push_cast; ring,
      Real.rpow_add hk]
  ring


/-- Fixed-conductor form of §9. The factor q^(2/3) stays in the
implied constant. Here q is the least common multiple of conductors. -/
theorem mixed_bound {ε C : ℝ} (hK : 1 ≤ K) (hq : 1 ≤ q) (hR : 1 ≤ R)
    (hC : 1 ≤ C) (hε : 0 < ε) (h : R ≤ q^(-(4/3:ℝ))*K^(2/3:ℝ))
    (H : Estimates D E K q R (C*K^(ε/2))) :
    weighted R E ≤ (constant C * q^(2/3:ℝ)) * K^(-(1/3:ℝ)+ε) * √R := by
  have hq' : 0 < q := by linarith
  rw [Real.rpow_neg hq'.le, ← div_eq_inv_mul] at h
  have hh := (le_div_iff₀ (by positivity)).mp h
  rw [mul_comm R] at hh
  exact (weighted_bound hK hq hR hC hε hh H).trans_eq (by ring)

/-- Absolute coefficient loss upon inserting a polynomial. -/
theorem insertion {a : ℕ → ℝ} {W : ℝ}
    (ha : ∀ r ∈ indices R, |a r| ≤ W / √(r:ℝ)) :
    |∑ r ∈ indices R, a r * E r| ≤ W * weighted R E := by
  unfold weighted
  rw [Finset.mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro r hr
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (ha r hr) (abs_nonneg _)).trans_eq (by ring)

end QuadraticTwists.Aggregate

