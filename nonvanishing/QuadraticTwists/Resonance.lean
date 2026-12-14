import QuadraticTwists.LargeValues
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Simultaneous resonance (§20, Theorem 20.5)
The four states record divisibility of the two squarefree summation
variables at an agreement prime. We use a finite exponential-moment
tail estimate in place of the variance argument in the manuscript.
The resonator and the product-versus-sum comparison follow Soundararajan
[§§2,4] and Heap–Li [discussion of (1.5)] as credited in the paper.
-/
noncomputable section
open Real Finset Filter Topology
open scoped Classical
namespace QuadraticTwists.Resonance

abbrev State := Bool × Bool

/-- u = g(p)/√p and g = g(p). The two values of j are 1 and 2. -/
def weight (j u g : ℝ) (s : State) : ℝ :=
  if s.1 then (if s.2 then g^2 + (2*j-1)*u^2 else j*u)
  else (if s.2 then j*u else 1)

def localFactor (j u g : ℝ) := 1+2*j*u+g^2+(2*j-1)*u^2

def numerator (j u g : ℝ) := j*u+g^2+(2*j-1)*u^2

theorem local_sum (j u g : ℝ) : ∑ s, weight j u g s = localFactor j u g := by
  rw [Fintype.sum_prod_type]
  simp [weight,localFactor,Fintype.sum_bool]
  ring

theorem weight_nonneg {j u : ℝ} (hj : 1 ≤ j) (hu : 0 ≤ u) (g : ℝ) (s : State) :
    0 ≤ weight j u g s := by
  have j0 : 0 ≤ j := by linarith
  have j1 : 0 ≤ 2*j-1 := by linarith
  unfold weight
  split_ifs <;> positivity

theorem local_lb {j u : ℝ} (hj : 1 ≤ j) (hu : 0 ≤ u) (g : ℝ) :
    1 ≤ localFactor j u g := by
  unfold localFactor
  have h1 := mul_nonneg hu (zero_le_one.trans hj)
  have h2 := mul_nonneg (show 0 ≤ 2*j-1 by linarith) (sq_nonneg u)
  linarith only [h1,h2,sq_nonneg g]

theorem local_diff (u g : ℝ) : localFactor 2 u g - localFactor 1 u g = 2*u + 2*u^2 := by
  unfold localFactor
  ring

theorem local_gain {u g D : ℝ} (hu : 0 ≤ u) (hd : localFactor 2 u g ≤ D) :
    2*u/D ≤ log (localFactor 2 u g) - log (localFactor 1 u g) := by
  have h1 := one_pos.trans_le (local_lb le_rfl hu g)
  have h2 := one_pos.trans_le (local_lb (by norm_num : (1:ℝ) ≤ 2) hu g)
  rw [← Real.log_div h2.ne' h1.ne']
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos (div_pos h2 h1))
  apply (div_le_div_of_nonneg_left (by positivity) h2 hd).trans
  rw [inv_div,le_sub_iff_add_le,← add_div,div_le_iff₀ h2]
  linarith only [local_diff u g,sq_nonneg u]

def axis (a : Bool) (s : State) := if a then s.1 else s.2

theorem local_tilt (a : Bool) (j u g z : ℝ) :
    ∑ s, weight j u g s * exp (if axis a s then z else 0) =
      localFactor j u g + numerator j u g * (exp z-1) := by
  rw [Fintype.sum_prod_type]
  cases a <;> simp [axis,weight,localFactor,numerator,Fintype.sum_bool] <;> ring

/-- A uniform local exponential moment bound. The auxiliary constant
A may be arbitrarily close to 1 from above. -/
theorem exp_tangent {A z : ℝ} (hz : 0 ≤ z) (ht : 1 ≤ A*(1-z)) (ha : 0 < A) :
    exp z - 1 ≤ A*z := by
  have h := Real.add_one_le_exp (-z)
  rw [Real.exp_neg] at h
  have h' : A⁻¹ ≤ (exp z)⁻¹ := by
    apply le_trans _ h
    rw [← one_div,div_le_iff₀ ha]
    linarith only [ht]
  have he : exp z ≤ A := (inv_le_inv₀ ha (Real.exp_pos _)).mp h'
  have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos z).le
  rw [inv_mul_cancel₀ (Real.exp_pos z).ne'] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right he hz]

theorem tilt_bound (a : Bool) {j u z A : ℝ} (g : ℝ)
    (hj : 1 ≤ j) (hu : 0 ≤ u) (hz : 0 ≤ z) (ht : 1 ≤ A*(1-z)) (ha : 0 < A) :
    ∑ s, weight j u g s * exp (if axis a s then z else 0) ≤
      localFactor j u g * exp (numerator j u g * (A*z)) := by
  rw [local_tilt]
  have j0 : 0 ≤ j := by linarith
  have j1 : 0 ≤ 2*j-1 := by linarith
  have hn : 0 ≤ numerator j u g := by unfold numerator; positivity
  have hf := local_lb hj hu g
  have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (numerator j u g * (A*z)))
    (zero_le_one.trans hf)
  apply le_trans _ hl
  have hh := mul_le_mul_of_nonneg_left (exp_tangent hz ht ha) hn
  have h' := mul_le_mul_of_nonneg_right hf (show 0 ≤ numerator j u g * (A*z) by positivity)
  linarith only [hh,h']


variable {ι : Type*} [Fintype ι]

/-- ℓ records log p. No probability independence hypothesis is needed. -/
structure Local (ι : Type*) where
  u : ι → ℝ
  g : ι → ℝ
  ℓ : ι → ℝ
  u0 : ∀ i, 0 ≤ u i
  ℓ0 : ∀ i, 0 ≤ ℓ i

namespace Local
variable (P : Local ι)

def F (j : ℝ) := ∏ i, localFactor j (P.u i) (P.g i)
def mass (j : ℝ) (x : ι → State) := ∏ i, weight j (P.u i) (P.g i) (x i)
def length (a : Bool) (x : ι → State) := ∑ i, if axis a (x i) then P.ℓ i else 0
def cost (j : ℝ) := ∑ i, numerator j (P.u i) (P.g i) * P.ℓ i

def trunc (j T : ℝ) := ∑ x : ι → State,
  if P.length true x ≤ T ∧ P.length false x ≤ T then P.mass j x else 0

theorem mass_nn {j : ℝ} (hj : 1 ≤ j) (x : ι → State) : 0 ≤ P.mass j x :=
  Finset.prod_nonneg fun i _ => weight_nonneg hj (P.u0 i) _ _

theorem total (j : ℝ) : ∑ x, P.mass j x = P.F j := by
  unfold mass F
  simp_rw [← local_sum]
  rw [Fintype.prod_sum]

theorem F_lb {j : ℝ} (hj : 1 ≤ j) : 1 ≤ P.F j := by
  have h := Finset.prod_le_prod (s := univ) (f := fun _ : ι => (1:ℝ))
    (g := fun i => localFactor j (P.u i) (P.g i)) (fun _ _ => zero_le_one)
    (fun i _ => local_lb hj (P.u0 i) _)
  simpa [F] using h

theorem log_F {j : ℝ} (hj : 1 ≤ j) :
    log (P.F j) = ∑ i, log (localFactor j (P.u i) (P.g i)) :=
  Real.log_prod _ _ (fun i _ => (one_pos.trans_le (local_lb hj (P.u0 i) _)).ne')

theorem gain {D : ℝ} (hD : ∀ i, localFactor 2 (P.u i) (P.g i) ≤ D) :
    (2/D)*(∑ i, P.u i) ≤ log (P.F 2) - log (P.F 1) := by
  rw [P.log_F (by norm_num : (1:ℝ) ≤ 2),P.log_F le_rfl,mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun i _ => by
    rw [div_mul_eq_mul_div]
    exact local_gain (P.u0 i) (hD i)

theorem tilt_product (a : Bool) {j A t : ℝ}
    (hj : 1 ≤ j) (ht : 0 < t) (hA : 0 < A)
    (hsmall : ∀ i, 1 ≤ A*(1-t*P.ℓ i)) :
    ∑ x, P.mass j x * exp (t*P.length a x) ≤
      P.F j * exp (t*A*P.cost j) := by
  let w := fun i s => weight j (P.u i) (P.g i) s
  have eq (x : ι → State) :
      P.mass j x * exp (t*P.length a x) =
        ∏ i, w i (x i) * exp (if axis a (x i) then t*P.ℓ i else 0) := by
    unfold length
    rw [mul_sum,Real.exp_sum,prod_mul_distrib]
    simp [mass,w,mul_ite]
  simp_rw [eq]
  rw [← Fintype.prod_sum (f := fun i s => w i s *
    exp (if axis a s then t*P.ℓ i else 0))]
  unfold cost F
  rw [mul_sum,Real.exp_sum,← prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i _
    exact sum_nonneg fun s _ => mul_nonneg (weight_nonneg hj (P.u0 i) _ _) (exp_pos _).le
  intro i _
  rw [show t*A*(numerator j (P.u i) (P.g i) * P.ℓ i) =
    numerator j (P.u i) (P.g i) * (A*(t*P.ℓ i)) by ring]
  exact tilt_bound a _ hj (P.u0 i) (mul_nonneg ht.le (P.ℓ0 i)) (hsmall i) hA

theorem trunc_le {j : ℝ} (T : ℝ) (hj : 1 ≤ j) : P.trunc j T ≤ P.F j := by
  rw [← P.total]
  unfold trunc
  apply sum_le_sum
  intro x _
  split
  · exact le_rfl
  · exact P.mass_nn hj x

/-- Simultaneous truncation. The loss is twice an exponentially small
tail when t(T−A cost) is large and positive. -/
theorem trunc_lb {j A t : ℝ} (T : ℝ)
    (hj : 1 ≤ j) (ht : 0 < t) (hA : 0 < A)
    (hsmall : ∀ i, 1 ≤ A*(1-t*P.ℓ i)) :
    P.F j * (1 - 2*exp (t*A*P.cost j - t*T)) ≤ P.trunc j T := by
  let Z (a : Bool) (x : ι → State) := P.mass j x * exp (t*P.length a x)
  have h (a : Bool) (x) (hx : T < P.length a x) : P.mass j x * exp (t*T) ≤ Z a x :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.le ht.le))
      (P.mass_nn hj x)
  have hn (a : Bool) (x) : 0 ≤ Z a x :=
    mul_nonneg (P.mass_nn hj x) (exp_pos _).le
  have loss : (P.F j - P.trunc j T)*exp (t*T) ≤
      ∑ x, (Z true x + Z false x) := by
    unfold trunc
    rw [← P.total,← Finset.sum_sub_distrib,sum_mul]
    apply sum_le_sum
    intro x _
    split
    · rw [sub_self,zero_mul]
      exact add_nonneg (hn _ _) (hn _ _)
    next hf =>
      rw [sub_zero]
      by_cases he : P.length true x ≤ T
      · exact le_add_of_nonneg_of_le (hn _ _) (h _ _ (lt_of_not_ge fun h' => hf ⟨he,h'⟩))
      · exact le_add_of_le_of_nonneg (h _ _ (lt_of_not_ge he)) (hn _ _)
  rw [sum_add_distrib] at loss
  have all := loss.trans (add_le_add (P.tilt_product true hj ht hA hsmall)
    (P.tilt_product false hj ht hA hsmall))
  rw [exp_sub]
  have he := (le_div_iff₀ (exp_pos (t*T))).mpr all
  rw [add_div,mul_div_assoc] at he
  linarith only [he]


theorem exp_gain {D L z : ℝ} (hL : 0 < L)
    (hD : ∀ i, localFactor 2 (P.u i) (P.g i) ≤ D)
    (hg : z + log (6/L) ≤ (2/D)*(∑ i, P.u i)) :
    6 * exp z * P.F 1 ≤ L * P.F 2 := by
  have h := Real.exp_le_exp.mpr (le_sub_iff_add_le.mp (hg.trans (P.gain hD)))
  rw [Real.exp_add,Real.exp_add,Real.exp_log (by positivity : (0:ℝ) < 6/L),
    Real.exp_log (one_pos.trans_le (P.F_lb le_rfl)),
    Real.exp_log (one_pos.trans_le (P.F_lb (by norm_num : (1:ℝ) ≤ 2)))] at h
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hL] at h
  linarith only [h]

theorem keep_mixed {A t T : ℝ}
    (ht : 0 < t) (hA : 0 < A)
    (hsmall : ∀ i, 1 ≤ A*(1-t*P.ℓ i))
    (hgap : log 8 ≤ t*(T - A*P.cost 2)) :
    3/4 * P.F 2 ≤ P.trunc 2 T := by
  have he : exp (t*A*P.cost 2-t*T) ≤ 1/8 := by
    have h := Real.exp_le_exp.mpr (show t*A*P.cost 2-t*T ≤ -log 8 by linarith only [hgap])
    simpa [Real.exp_neg,Real.exp_log,one_div] using h
  apply le_trans _ (P.trunc_lb T (by norm_num : (1:ℝ) ≤ 2) ht hA hsmall)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [he])
    (zero_le_one.trans (P.F_lb (by norm_num : (1:ℝ) ≤ 2)))

/-- Two first-moment and one mixed-moment error allowances are stated
before removing the length restrictions, with absolute slack 1,1,L.
Only the mixed product needs the truncation lower bound. -/
theorem surplus {U V W z T L : ℝ} (hL : 0 < L)
    (hu : U ≤ 2*P.trunc 1 T + 1) (hv : V ≤ 2*P.trunc 1 T + 1)
    (hw : 4*L*P.trunc 2 T - L ≤ W)
    (hm : 3/4*P.F 2 ≤ P.trunc 2 T) (hg : 6*exp z*P.F 1 ≤ L*P.F 2) :
    L ≤ W - exp z * V - exp z * U := by
  have h1 := P.F_lb (le_rfl : (1:ℝ) ≤ 1)
  have h2 := P.F_lb (by norm_num : (1:ℝ) ≤ 2)
  have ht := P.trunc_le T le_rfl
  have huf : U ≤ 3*P.F 1 := by linarith only [hu,h1,ht]
  have hvf : V ≤ 3*P.F 1 := by linarith only [hv,h1,ht]
  linarith only [mul_le_mul_of_nonneg_left huf (exp_pos z).le,
    mul_le_mul_of_nonneg_left hvf (exp_pos z).le,hg,hw,
    mul_le_mul_of_nonneg_left hm hL.le,mul_le_mul_of_nonneg_left h2 hL.le]

/-- Explicit upper bound for the tilt cost using g=Y/(√p log p).
This form avoids dividing by the local total mass. -/
theorem cost_bound {Y B : ℝ}
    (hu : ∀ i, P.u i ≤ B)
    (hg : ∀ i, (P.g i)^2 = Y * P.u i / P.ℓ i)
    (hℓ : ∀ i, 0 < P.ℓ i) :
    P.cost 2 ≤ Y*(∑ i, P.u i) + (2+3*B)*(∑ i, P.u i*P.ℓ i) := by
  unfold cost
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hv : (P.g i)^2 * P.ℓ i = Y*P.u i := (eq_div_iff (hℓ i).ne').mp (hg i)
  have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hu i) (P.u0 i)) (hℓ i).le
  unfold numerator
  linarith only [hv,hw]

end Local

/-- Constant coefficient of the eighth power in the local Hecke algebra.
The coefficient is computed below directly by the Hecke recurrence. -/
def eighth (g : ℝ) := 1 + 28*g^2 + 140*g^4 + 140*g^6 + 14*g^8

theorem eighth_bound {g : ℝ} (hg : |g| ≤ 1) :
    eighth g ≤ exp (322*g^2) := by
  have ha := abs_nonneg g
  have h4 := pow_le_pow_of_le_one ha hg (by decide : 2 ≤ 4)
  have h6 := pow_le_pow_of_le_one ha hg (by decide : 2 ≤ 6)
  have h8 := pow_le_pow_of_le_one ha hg (by decide : 2 ≤ 8)
  rw [Even.pow_abs (by decide : Even 4),sq_abs] at h4
  rw [Even.pow_abs (by decide : Even 6),sq_abs] at h6
  rw [Even.pow_abs (by decide : Even 8),sq_abs] at h8
  unfold eighth
  linarith only [h4,h6,h8,Real.add_one_le_exp (322*g^2)]

theorem eighth_product (g : ι → ℝ) (hg : ∀ i, |g i| ≤ 1) :
    (∏ i, eighth (g i)) ≤ exp (322*∑ i, (g i)^2) := by
  rw [mul_sum,Real.exp_sum]
  exact Finset.prod_le_prod (fun i _ => by unfold eighth; positivity)
    (fun i _ => eighth_bound (hg i))


/-- Coefficients of (1+g λ(p))^n in the λ(p^r) basis. At r=0 only
the neighboring coefficient at 1 enters the multiplication by λ(p). -/
def coeff (g : ℝ) : ℕ → ℕ → ℝ
  | 0, r => if r = 0 then 1 else 0
  | n+1, 0 => coeff g n 0 + g*coeff g n 1
  | n+1, r+1 => coeff g n (r+1) + g*(coeff g n r + coeff g n (r+2))

set_option maxHeartbeats 800000 in
theorem eighth_exact (g : ℝ) : coeff g 8 0 = eighth g := by
  norm_num [coeff,eighth]
  ring

theorem eighth_signed (g : ℝ) : coeff (-g) 8 0 = coeff g 8 0 := by
  rw [eighth_exact,eighth_exact]
  unfold eighth
  ring

/-- Choosing the exponent and a margin strictly inside the interval. -/
theorem parameters {c : ℝ} (hc : 0 < c) (hc' : c < 1 / √2) :
    ∃ a δ : ℝ, 0 < a ∧ a < 1/4 ∧ 0 < δ ∧ δ < 1 ∧ c < (1-δ)*√(2*a) := by
  have h2 := (lt_div_iff₀ (by positivity : 0 < √(2:ℝ))).mp hc'
  have hs := pow_lt_pow_left₀ h2 (by positivity) (by decide : 2 ≠ 0)
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hs
  obtain ⟨a,ha,ha'⟩ := exists_between (show c^2/2 < 1/4 by linarith)
  have ha0 : 0 < a := lt_trans (by positivity) ha
  have hl : c < √(2*a) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hq := hc.trans hl
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (show 0 < 1 - c/√(2*a) from
    sub_pos.mpr ((div_lt_one hq).mpr hl))
  exact ⟨a,δ,ha0,ha',hδ,by linarith [div_pos hc hq],(div_lt_iff₀ hq).mp (by linarith)⟩

/-- One row of the harmonic family with a specified resonator r. -/
structure Row where
  n : ℕ
  m : ℕ
  law : Law n
  P : Local (Fin m)
  x : Fin n → ℝ
  y : Fin n → ℝ
  r : Fin n → ℝ
  hx : ∀ i, 0 ≤ x i
  hy : ∀ i, 0 ≤ y i

namespace Row
variable (B : Row)

def first (x : Fin B.n → ℝ) := B.law.avg fun i => x i * B.r i^2
def mixed := B.law.avg fun i => B.x i * B.y i * B.r i^2

/-- Absolute errors in the three moments *before* removing the
cutoffs. The eighth upper bound allows 1 for the trace error. -/
structure Moments (T L : ℝ) : Prop where
  fx : B.first B.x ≤ 2*B.P.trunc 1 T + 1
  fy : B.first B.y ≤ 2*B.P.trunc 1 T + 1
  xy : 4*L*B.P.trunc 2 T - L ≤ B.mixed
  power : B.law.avg (fun i => B.r i^8) ≤ 1 + ∏ i, coeff (B.P.g i) 8 0

theorem finite {T L A t z D K ε : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hm : B.Moments T L) (ht : 0 < t) (hA : 0 < A)
    (hsmall : ∀ i, 1 ≤ A*(1-t*B.P.ℓ i)) (hgap : log 8 ≤ t*(T - A*B.P.cost 2))
    (hD : ∀ i, localFactor 2 (B.P.u i) (B.P.g i) ≤ D)
    (hg : z + log (6/L) ≤ (2/D)*(∑ i, B.P.u i))
    (hb : ∀ i, |B.P.g i| ≤ 1)
    (hp : 1 + exp (322*∑ i, (B.P.g i)^2) ≤ K^(ε/24))
    (hL' : 1/K^(ε/24) ≤ L)
    (hw : ∀ i, B.law.w i ≤ K^(ε/24) / K)
    (hx : B.law.avg (fun i => B.x i^3) ≤ K^(ε/24))
    (hy : B.law.avg (fun i => B.y i^3) ≤ K^(ε/24)) :
    K^(1-ε) ≤ ((Law.hits B.x B.y (exp z) (exp z)).card : ℝ) := by
  have hg' := B.P.exp_gain hL hD hg
  have ht' := B.P.keep_mixed ht hA hsmall hgap
  have hxy := B.P.surplus hL hm.fx hm.fy hm.xy ht' hg'
  have h8 := hm.power
  simp_rw [eighth_exact] at h8
  exact B.law.exponential_count hK (exp_pos z).le B.hx B.hy B.r hw hx hy
    (h8.trans ((add_le_add le_rfl (eighth_product B.P.g hb)).trans hp)) (hL'.trans hxy)

end Row

/-- Select t = G/T with G fixed. The maximum local log divided by
T tends to zero, so both truncations are harmless for each fixed
margin θ < 1 in the logarithmic cost. -/
theorem tilt_choice {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ A G η : ℝ, 0 < A ∧ 0 < G ∧ 0 < η ∧
      ∀ T M : ℝ, 0 < T → M ≤ θ*T →
      (∀ l : ℝ, l ≤ η*T → 1 ≤ A*(1-G/T*l)) ∧ log 8 ≤ G/T*(T-A*M) := by
  obtain ⟨A,hA,hA'⟩ := exists_between (show 1 < 1/θ by
    rw [lt_div_iff₀ hθ,one_mul]; exact hθ')
  have ha := zero_lt_one.trans hA
  have hA₀ := sub_pos.mpr ((lt_div_iff₀ hθ).mp hA')
  let G := log 8 / (1-A*θ)
  have hg : 0 < G := div_pos (Real.log_pos (by norm_num)) hA₀
  let η := (A-1)/(A*G)
  have he : 0 < η := div_pos (sub_pos.mpr hA) (by positivity)
  refine ⟨A,G,η,ha,hg,he,?_⟩
  intro T M hT hM
  constructor
  · intro l hl
    have hu := mul_le_mul_of_nonneg_left hl (show 0 ≤ A*(G/T) by positivity)
    rw [show A*(G/T)*(η*T) = A-1 by unfold η; field_simp; ring] at hu
    linarith only [hu]
  · have hu := mul_le_mul_of_nonneg_left hM (show 0 ≤ G/T*A by positivity)
    rw [show G/T*A*(θ*T) = G*A*θ by field_simp; ring] at hu
    have heq : G*(1-A*θ) = log 8 := div_mul_cancel₀ _ hA₀.ne'
    rw [mul_sub,div_mul_cancel₀ _ hT.ne']
    linarith only [hu,heq]

def scale (K : ℝ) := √(log K / log (log K))

theorem scale_tendsto {K : ℕ → ℝ} (hk : Tendsto K atTop atTop) :
    Tendsto (fun k => scale (K k)) atTop atTop := by
  have ht := Real.tendsto_log_atTop.comp hk
  have hs : Tendsto (fun k => log (K k) / log (log (K k))) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    let a := max b 1
    have ha : 0 < a := zero_lt_one.trans_le (le_max_right _ _)
    have hg := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).bound (inv_pos.mpr ha)
    filter_upwards [ht.eventually hg,ht.eventually (eventually_gt_atTop 1)] with k h h1
    change 1 < log (K k) at h1
    have hp := Real.log_pos h1
    change ‖log (log (K k))‖ ≤ a⁻¹ * ‖(log (K k))^(1:ℝ)‖ at h
    rw [Real.rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp,
      abs_of_pos (zero_lt_one.trans h1),← div_eq_inv_mul,le_div_iff₀ ha] at h
    exact (le_max_left b 1).trans ((le_div_iff₀ hp).mpr (by rw [mul_comm]; exact h))
  simp_rw [scale,Real.sqrt_eq_rpow]
  exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp hs

theorem gain_choice {K : ℕ → ℝ} (hk : Tendsto K atTop atTop)
    {b c : ℝ} (hc : 0 < c) (hb : c < b) (L : ℝ) :
    ∃ D : ℝ, 1 < D ∧ ∀ᶠ k in atTop, ∀ U : ℝ, b*scale (K k) ≤ 2*U →
      c*scale (K k) + log (6/L) ≤ (2/D)*U := by
  obtain ⟨D,hD,hD'⟩ := exists_between (show 1 < b/c by
    rw [lt_div_iff₀ hc,one_mul]; exact hb)
  have hd := zero_lt_one.trans hD
  have hpos : 0 < b - D*c := sub_pos.mpr ((lt_div_iff₀ hc).mp hD')
  refine ⟨D,hD,?_⟩
  filter_upwards [(scale_tendsto hk).eventually (eventually_ge_atTop (D*log (6/L)/(b-D*c)))]
    with k hk'
  intro U hu
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith only [hu,(div_le_iff₀ hpos).mp hk']

theorem power_choice {K U : ℕ → ℝ} (hk : Tendsto K atTop atTop)
    (hu : ∀ a : ℝ, 0 < a → ∀ᶠ k in atTop, U k ≤ a * log (K k))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, 1 + exp (322 * U k) ≤ (K k)^(ε/24) := by
  have h := (tendsto_rpow_atTop (show 0 < ε/48 by positivity)).comp hk
  filter_upwards [hk.eventually (eventually_gt_atTop 0), h.eventually (eventually_ge_atTop 2),
    hu (ε/(48*322)) (by positivity)] with k hk' hp hg
  have hx : exp (322 * U k) ≤ K k ^ (ε/48) := by
    rw [Real.rpow_def_of_pos hk',Real.exp_le_exp]
    linarith only [hg]
  change 2 ≤ K k ^ (ε/48) at hp
  rw [show ε/24 = ε/48 + ε/48 by ring,Real.rpow_add hk']
  nlinarith only [hx,hp,sq_nonneg (K k ^ (ε/48) - 2)]


/-- A single smallness condition controls both the second local
factor and the eighth coefficient estimate. -/
theorem local_small {D : ℝ} (hd : 1 < D) :
    ∃ b : ℝ, 0 < b ∧ ∀ u g : ℝ, 0 ≤ u → u ≤ b → |g| ≤ b →
      u ≤ 1 ∧ |g| ≤ 1 ∧ localFactor 2 u g ≤ D := by
  let b := min 1 ((D-1)/8)
  have hb : 0 < b := lt_min zero_lt_one (div_pos (sub_pos.mpr hd) (by norm_num))
  refine ⟨b,hb,?_⟩
  intro u g hu hu' hg
  have h1 : b ≤ 1 := min_le_left _ _
  have h2 : b ≤ (D-1)/8 := min_le_right _ _
  have h3 := mul_le_mul hu' (hu'.trans h1) hu hb.le
  have h4 := mul_le_mul hg (hg.trans h1) (abs_nonneg _) hb.le
  rw [← sq,sq_abs] at h4
  refine ⟨hu'.trans h1,hg.trans h1,?_⟩
  unfold localFactor
  nlinarith only [h2,h3,h4,hu']

/-- Arithmetic data at a fixed choice of a and δ. T = log N,
Y is the resonator scale and L = L(1,ψ). The two prime-sum margins
are the strict versions of the estimates following (20.7), before
truncation or taking logarithms of products. -/
structure Inputs (B : ℕ → Row) (K Y T : ℕ → ℝ) (b θ L : ℝ) : Prop where
  positive : ∀ᶠ k in atTop, 0 < T k
  small : ∀ s : ℝ, 0 < s → ∀ᶠ k in atTop, ∀ i,
    (B k).P.u i ≤ s ∧ |(B k).P.g i| ≤ s ∧ (B k).P.ℓ i ≤ s*T k
  identity : ∀ᶠ k in atTop, ∀ i, 0 < (B k).P.ℓ i ∧
    ((B k).P.g i)^2 = Y k * (B k).P.u i / (B k).P.ℓ i
  primes : ∀ᶠ k in atTop,
    b * scale (K k) ≤ 2 * (∑ i, (B k).P.u i) ∧
    Y k*(∑ i, (B k).P.u i) + 5*(∑ i, (B k).P.u i*(B k).P.ℓ i) ≤ θ*T k
  squares : ∀ s : ℝ, 0 < s → ∀ᶠ k in atTop,
    ∑ i, ((B k).P.g i)^2 ≤ s * log (K k)
  traces : ∀ᶠ k in atTop, (B k).Moments (T k) L
  cubic : ∀ s : ℝ, 0 < s → ∀ᶠ k in atTop,
    (∀ i, (B k).law.w i ≤ (K k)^s / K k) ∧
    (B k).law.avg (fun i => ((B k).x i)^3) ≤ (K k)^s ∧
    (B k).law.avg (fun i => ((B k).y i)^3) ≤ (K k)^s

/-- The exponential count from the arithmetic inputs. Strict margins
b > c and θ < 1 suffice. The witnesses need not have any prescribed
rate of convergence. -/
theorem theorem20_5 {B : ℕ → Row} {K Y T : ℕ → ℝ} {b c θ L ε : ℝ}
    (hk : Tendsto K atTop atTop) (hL : 0 < L) (hθ : 0 < θ) (hθ' : θ < 1)
    (hc : 0 < c) (hb : c < b) (h : Inputs B K Y T b θ L) (he : 0 < ε) :
    ∀ᶠ k in atTop, (K k)^(1-ε) ≤ ((Law.hits (B k).x (B k).y
      (exp (c*scale (K k))) (exp (c*scale (K k)))).card : ℝ) := by
  obtain ⟨A,G,η,hA,hG,hη,hT⟩ := tilt_choice hθ hθ'
  obtain ⟨D,hd,hgain⟩ := gain_choice hk hc hb L
  obtain ⟨s,hs,hlocal⟩ := local_small hd
  have hinv : Tendsto (fun k => 1 / (K k)^(ε/24)) atTop (𝓝 0) := by
    simpa only [one_div] using
      ((tendsto_rpow_atTop (show 0 < ε/24 by positivity)).comp hk).inv_tendsto_atTop
  filter_upwards [hk.eventually (eventually_gt_atTop 0),h.positive,h.small s hs,
    h.small η hη,h.identity,h.primes,h.traces,h.cubic (ε/24) (by positivity),
    power_choice hk h.squares he,hgain,hinv.eventually_lt_const hL]
    with k hk' ht hsm hsm' hi hpr hm hC hp hq hl
  have hi' (i) := hlocal _ _ ((B k).P.u0 i) (hsm i).1 (hsm i).2.1
  have hcost := (B k).P.cost_bound (Y := Y k) (B := 1)
    (fun i => (hi' i).1) (fun i => (hi i).2) (fun i => (hi i).1)
  rw [show (2:ℝ)+3*1=5 by norm_num] at hcost
  obtain ⟨hsm₀,hgap⟩ := hT (T k) _ ht (hcost.trans hpr.2)
  exact (B k).finite hk' hL hm (div_pos hG ht) hA
    (fun i => hsm₀ _ (hsm' i).2.2) hgap (fun i => (hi' i).2.2)
    (hq _ hpr.1) (fun i => (hi' i).2.1) hp hl.le hC.1 hC.2.1 hC.2.2



/-- Recover the two strict inequalities of Inputs.primes from the three
normalized estimates on the raw prime sums. U = ∑ u, V = ∑ u log p.
Thus V = Y ∑ 1/p, with no character factor remaining. -/
theorem prime_margins {a δ c : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (hc : c < (1-δ)*√(2*a))
    {K T Y U V : ℕ → ℝ} (hK : Tendsto K atTop atTop) (hT : ∀ᶠ k in atTop, 0 < T k)
    (hu : Tendsto (fun k => 2*U k/scale (K k)) atTop (𝓝 ((1-δ)*√(2*a))))
    (hy : Tendsto (fun k => Y k*U k/T k) atTop (𝓝 ((1-δ)^2)))
    (hv : Tendsto (fun k => V k/T k) atTop (𝓝 0)) :
    ∃ b θ : ℝ, c < b ∧ 0 < θ ∧ θ < 1 ∧ ∀ᶠ k in atTop,
      b*scale (K k) ≤ 2*U k ∧ Y k*U k + 5*V k ≤ θ*T k := by
  obtain ⟨b,hb,hb'⟩ := exists_between hc
  obtain ⟨θ,hθ,hθ'⟩ := exists_between (show (1-δ)^2 < 1 by nlinarith)
  have hl := hy.add (hv.const_mul 5)
  rw [mul_zero,add_zero] at hl
  refine ⟨b,θ,hb,(sq_nonneg _).trans_lt hθ,hθ',?_⟩
  filter_upwards [hT,(scale_tendsto hK).eventually (eventually_gt_atTop 0),
    hu.eventually_const_lt hb', hl.eventually_lt_const hθ] with k ht hs h₁ h₂
  exact ⟨((lt_div_iff₀ hs).mp h₁).le, (div_le_iff₀ ht).mp
    (by rw [add_div,mul_div_assoc 5]; exact h₂.le)⟩



/-- Equation (20.8) for an arbitrary collection of allowed prime
subsets. The condition s.card ≤ N follows from injectivity of the
squarefree product map when the cutoff is imposed. -/
theorem coefficient_sum (s : Finset (ι → Bool)) (g : ι → ℝ)
    {N : ℝ} (hs : (s.card : ℝ) ≤ N) :
    (∑ x ∈ s, ∏ i, if x i then g i else 1)^2 ≤ N * exp (∑ i, (g i)^2) := by
  let f := fun x : ι → Bool => ∏ i, if x i then g i else 1
  have h : (∑ x ∈ s, f x)^2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x)^2 := by
    simpa using (Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f)
  have hN : 0 ≤ N := (Nat.cast_nonneg _).trans hs
  apply h.trans
  apply mul_le_mul hs _ (sum_nonneg (fun _ _ => sq_nonneg _)) hN
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun _ _ _ => sq_nonneg _)).trans
  unfold f
  simp_rw [← Finset.prod_pow]
  rw [← Fintype.prod_sum (f := fun i (b : Bool) => (if b then g i else 1)^2),Real.exp_sum]
  apply Finset.prod_le_prod
  · exact fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  · intro i _
    simpa [Fintype.sum_bool,add_comm] using Real.add_one_le_exp ((g i)^2)

end QuadraticTwists.Resonance
