import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic separation in §7

An alternative to the multiplicative Fourier expansion of Lemma 7.1.
Reindex the unit sum by a dilation depending on A. This preserves
the linear local cost even for the exceptional classes.
-/

open Finset
noncomputable section
namespace QuadraticTwists.Separation

variable {X Y Z : Type}

/-- A decomposition into bounded elementary tensors with coefficient 1.
The three blocks are (A,B), (C,D') and v. -/
def Split (n : ℕ) (K : X → Y → Z → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (u : I → X → ℂ) (w : I → Y → ℂ) (r : I → Z → ℂ),
  Fintype.card I ≤ n ∧ (∀ i x, ‖u i x‖ ≤ 1) ∧ (∀ i y, ‖w i y‖ ≤ 1) ∧
    (∀ i z, ‖r i z‖ ≤ 1) ∧ ∀ x y z, K x y z = ∑ i, u i x * w i y * r i z

variable {n m : ℕ} {K L : X → Y → Z → ℂ}

theorem unit_product {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans ha

theorem atom (u : X → ℂ) (w : Y → ℂ) (r : Z → ℂ)
    (hu : ∀ x, ‖u x‖ ≤ 1) (hw : ∀ y, ‖w y‖ ≤ 1) (hr : ∀ z, ‖r z‖ ≤ 1) :
    Split 1 (fun x y z => u x * w y * r z) :=
  ⟨Unit, inferInstance, fun _ => u, fun _ => w, fun _ => r, by simp,
   fun _ => hu, fun _ => hw, fun _ => hr, by simp⟩

theorem Split.add (h : Split n K) (g : Split m L) : Split (n+m) (fun x y z => K x y z + L x y z) := by
  obtain ⟨I,i,a,b,c,hi,ha,hb,hc,hK⟩ := h
  obtain ⟨J,j,d,e,f,hj,hd,he,hf,hL⟩ := g
  refine ⟨I ⊕ J, inferInstance, Sum.elim a d, Sum.elim b e, Sum.elim c f,
    by rw [Fintype.card_sum]; exact Nat.add_le_add hi hj, ?_, ?_, ?_, ?_⟩
  · rintro (s|t)
    exact ha s
    exact hd t
  · rintro (s|t)
    exact hb s
    exact he t
  · rintro (s|t)
    exact hc s
    exact hf t
  · intro x y z
    dsimp only
    rw [hK,hL,Fintype.sum_sum_type]
    rfl

theorem Split.mul (h : Split n K) (g : Split m L) : Split (n*m) (fun x y z => K x y z * L x y z) := by
  obtain ⟨I,i,a,b,c,hi,ha,hb,hc,hK⟩ := h
  obtain ⟨J,j,d,e,f,hj,hd,he,hf,hL⟩ := g
  refine ⟨I × J, inferInstance, fun p x => a p.1 x * d p.2 x,
    fun p y => b p.1 y * e p.2 y, fun p z => c p.1 z * f p.2 z,
    by rw [Fintype.card_prod]; exact Nat.mul_le_mul hi hj, ?_, ?_, ?_, ?_⟩
  · exact fun p x => unit_product (ha _ _) (hd _ _)
  · exact fun p y => unit_product (hb _ _) (he _ _)
  · exact fun p z => unit_product (hc _ _) (hf _ _)
  · intro x y z
    dsimp only
    rw [hK,hL,Fintype.sum_prod_type,Finset.sum_mul]
    apply sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro t _
    ring

theorem Split.pull {A B C : Type} (h : Split n K) (f : A → X) (g : B → Y) (r : C → Z) :
    Split n (fun x y z => K (f x) (g y) (r z)) := by
  obtain ⟨I,i,a,b,c,hi,ha,hb,hc,hK⟩ := h
  exact ⟨I,i,fun j x => a j (f x), fun j y => b j (g y), fun j z => c j (r z),
    hi, fun _ _ => ha _ _, fun _ _ => hb _ _, fun _ _ => hc _ _, fun _ _ _ => hK _ _ _⟩

theorem split_prod {I : Type} (s : Finset I) (R : I → X → Y → Z → ℂ) (N : I → ℕ)
    (h : ∀ i ∈ s, Split (N i) (R i)) :
    Split (∏ i ∈ s, N i) (fun x y z => ∏ i ∈ s, R i x y z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    simpa using atom (fun _ : X => 1) (fun _ : Y => 1) (fun _ : Z => 1)
      (by simp) (by simp) (by simp)
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))


/-- Reindex for each first block, then sum over the two possibilities
for the normalized first coordinate. -/
theorem split_reindex {I : Type} [Fintype I]
    (f : X → Y → Z → I → ℂ) (σ : X → Equiv.Perm I) (e : X → Bool)
    (u : I → X → ℂ) (w : Bool → I → Y → ℂ) (r : Bool → I → Z → ℂ)
    (hu : ∀ i x, ‖u i x‖ ≤ 1) (hw : ∀ a i y, ‖w a i y‖ ≤ 1)
    (hr : ∀ a i z, ‖r a i z‖ ≤ 1)
    (h : ∀ x y z i, f x y z (σ x i) = u i x * w (e x) i y * r (e x) i z) :
    Split (2 * Fintype.card I) (fun x y z => ∑ i, f x y z i) := by
  refine ⟨I × Bool, inferInstance,
    fun p x => if p.2 = e x then u p.1 x else 0, fun p => w p.2 p.1,
    fun p => r p.2 p.1, by simp [mul_comm], ?_, fun _ _ => hw _ _ _, fun _ _ => hr _ _ _, ?_⟩
  · intro p x
    dsimp only
    split
    exact hu _ _
    simp
  · intro x y z
    dsimp only
    rw [← Equiv.sum_comp (σ x) (f x y z), Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    simp only [h, ite_mul,zero_mul, sum_ite_eq', mem_univ, if_true]

variable {F : Type} [Field F] [DecidableEq F]

/-- A local quadratic character, extended by zero. -/
structure Quad (F : Type) [Field F] where
  val : F →*₀ ℂ
  sq : ∀ a : F, a ≠ 0 → val a * val a = 1

theorem Quad.bound (χ : Quad F) (a : F) : ‖χ.val a‖ ≤ 1 := by
  by_cases h : a = 0
  · simp [h]
  have he := congrArg norm (χ.sq a h)
  rw [norm_mul,norm_one] at he
  nlinarith

def scale (a : F) := if a = 0 then 1 else a
def flag (a : F) : Bool := decide (a ≠ 0)
def bit (b : Bool) : F := if b then 1 else 0

theorem scale_ne (a : F) : scale a ≠ 0 := by
  unfold scale
  split <;> simp_all

theorem bit_eq (a : F) : bit (flag a) = a / scale a := by
  by_cases h : a = 0 <;> simp [h,scale,bit,flag]

variable [Fintype F]

/-- Odd local factor when p divides g but does not divide C.
The C-selector depends only on the second block. -/
def plain (χ : Quad F) (q : F) (x y : F × F) (v : F) : ℂ :=
  ∑ h : F, if y.1 = 0 ∨ h = 0 then 0 else
    χ.val ((q*v*h+x.1)*(q/h+x.2))

theorem plain_split (χ : Quad F) (q : F) :
    Split (2 * Fintype.card F) (plain χ q) := by
  unfold plain
  refine split_reindex _
    (fun x => Equiv.mulLeft₀ _ (scale_ne x.1)) (fun x => flag x.1)
    (fun z x => if z = 0 then 0 else χ.val (q/z+scale x.1*x.2))
    (fun _ _ y => if y.1 = 0 then 0 else 1)
    (fun e z v => χ.val (q*v*z+bit e)) ?_ ?_ (fun _ _ _ => χ.bound _) ?_
  · intro z x
    dsimp only
    split
    simp
    exact χ.bound _
  · intro a z y
    dsimp only
    split <;> simp
  · intro x y v z
    change (if y.1 = 0 ∨ scale x.1 * z = 0 then (0:ℂ) else
      χ.val ((q*v*(scale x.1*z)+x.1)*(q/(scale x.1*z)+x.2))) = _
    by_cases h : y.1 = 0
    · simp [h]
    by_cases hz : z = 0
    · simp [hz]
    have hd := scale_ne x.1
    simp only [h,hz,mul_ne_zero hd hz,or_self,if_false,mul_one,bit_eq]
    rw [← map_mul]
    congr 1
    field_simp
    ring

/-- Odd local factor when p divides C as well as g. -/
def ramified (χ : Quad F) (x y : F × F) (_ : F) : ℂ :=
  ∑ t : F, if y.1 = 0 then χ.val ((-x.2)*t*(y.2+x.1*t)) else 0

theorem ramified_split (χ : Quad F) :
    Split (2 * Fintype.card F) (ramified χ) := by
  unfold ramified
  refine split_reindex _
    (fun x => Equiv.mulLeft₀ _ (inv_ne_zero (scale_ne x.1))) (fun x => flag x.1)
    (fun z x => χ.val ((-x.2)*((scale x.1)⁻¹*z)))
    (fun e z y => if y.1 = 0 then χ.val (y.2 + bit e*z) else 0)
    (fun _ _ _ => 1) (fun _ _ => χ.bound _) ?_ (by simp) ?_
  · intro a z y
    dsimp only
    split
    exact χ.bound _
    simp
  · intro x y v z
    change (if y.1 = 0 then χ.val ((-x.2)*((scale x.1)⁻¹*z)*
      (y.2 + x.1*((scale x.1)⁻¹*z))) else 0) = _
    by_cases h : y.1 = 0
    · simp only [h,if_true,mul_one,bit_eq,div_eq_mul_inv,mul_assoc]
      rw [← map_mul]
      simp only [mul_assoc]
    · simp [h]

theorem odd_split (χ : Quad F) (q : F) :
    Split (4 * Fintype.card F) (fun x y v => plain χ q x y v + ramified χ x y v) := by
  rw [show 4 * Fintype.card F = 2 * Fintype.card F + 2 * Fintype.card F by ring]
  exact (plain_split χ q).add (ramified_split χ)



omit [Fintype F] [DecidableEq F] in
/-- Cancelling the squared denominator in the local quotient. -/
theorem plain_quotient (χ : Quad F) {C s t a b : F} (hc : C ≠ 0)
    (hs : C*s = a) (ht : C*t = b) :
    χ.val s * χ.val t = χ.val (a*b) := by
  rw [← hs,← ht,show C*s*(C*t)=C*C*(s*t) by ring,map_mul,map_mul,map_mul,
    χ.sq C hc,one_mul]

omit [Fintype F] [DecidableEq F] in
/-- The residue equation on the ramified branch, including t=0. -/
theorem ramified_quotient (χ : Quad F) {A B C D s t : F} (hc : C = 0) (hb : B ≠ 0)
    (hl : s*(C*t-B) = D+A*t) :
    χ.val s * χ.val t = χ.val ((-B)*t*(D+A*t)) := by
  rw [hc,zero_mul,zero_sub] at hl
  rw [← hl,show -B*t*(s * -B)=(-B)*(-B)*(s*t) by ring,map_mul,map_mul,map_mul,
    χ.sq _ (neg_ne_zero.mpr hb), one_mul]

omit [Fintype F] in
/-- At an odd divisor of q outside g the local factor has one term. -/
theorem outside (χ : Quad F) :
    Split 1 (fun (x : F × F) (_ : F × F) (_ : F) => χ.val (x.1*x.2)) := by
  simpa using atom (fun x : F × F => χ.val (x.1*x.2)) (fun _ : F × F => 1)
    (fun _ : F => 1) (fun _ => χ.bound _) (by simp) (by simp)

/-- Affine permutation of the inverse lifts when the slope is a unit.
This applies to a residue ring, including Z/4 and Z/8. -/
theorem lift_permutation {R : Type} [CommRing R] (a b : R) (hb : IsUnit b) :
    Function.Bijective (fun z : R => a + b*z) := by
  obtain ⟨u, rfl⟩ := hb
  constructor
  · intro x y he
    exact u.mul_right_inj.mp (add_left_cancel he)
  · intro y
    refine ⟨(↑u⁻¹ : R)*(y-a),?_⟩
    dsimp only
    rw [← mul_assoc, Units.mul_inv, one_mul]
    ring

/-- A two-adic term tabulated on three finite blocks. The last two
blocks have at most 64 and 8 possibilities. Zero-pad the local lifts. -/
theorem dyadic {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    (hi : Fintype.card I ≤ 8) (hj : Fintype.card J ≤ 64) (ht : Fintype.card T ≤ 8)
    (f : I → X → J → T → ℂ) (hf : ∀ i x j t, ‖f i x j t‖ ≤ 1) :
    Split 4096 (fun x y z => ∑ i, f i x y z) := by
  classical
  refine ⟨I × J × T, inferInstance, fun p x => f p.1 x p.2.1 p.2.2,
    fun p y => if p.2.1 = y then 1 else 0, fun p z => if p.2.2 = z then 1 else 0,
    ?_, fun _ _ => hf _ _ _ _, ?_, ?_, ?_⟩
  · simp only [Fintype.card_prod]
    exact Nat.mul_le_mul hi (Nat.mul_le_mul hj ht)
  · intro p y
    dsimp only
    split <;> simp
  · intro p z
    dsimp only
    split <;> simp
  · intro x y z
    simp [Fintype.sum_prod_type,mul_ite]

/-- Scaling the original two congruences and the positive frequency d.
The witness n records h h' = 1 modulo gC. -/
theorem scaled {g C q₀ a b d v h h' n s t : ℤ} (hg : 0 < g) (hc : 0 < C)
    (hq : IsCoprime q₀ C) (hd : 0 < d) (hinv : h*h' = 1+g*C*n)
    (hs : (g*C)*s = (g*q₀)*v*h+a) (ht : (g*C)*t = (g*q₀)*h'+b)
    (he : (g*q₀)^2*v-a*b = (g*C)*d) :
    ∃ A B D : ℤ, a=g*A ∧ b=g*B ∧ d=g*D ∧ 0<D ∧
      A*B+C*D=q₀^2*v ∧ IsCoprime B C ∧
      s*(C*t-B) ≡ D+A*t [ZMOD g] := by
  let A := C*s-q₀*v*h
  let B := C*t-q₀*h'
  let D := C*s*t-s*B-A*t-g*n*q₀^2*v
  have ha : a=g*A := by unfold A; linarith only [hs]
  have hb : b=g*B := by unfold B; linarith only [ht]
  have hr : A*B+C*D=q₀^2*v := by
    unfold D A B
    linear_combination q₀^2*v*hinv
  have hde : d=g*D := by
    apply mul_left_cancel₀ (show g*C ≠ 0 by positivity)
    rw [← he,ha,hb]
    linear_combination -g^2*hr
  refine ⟨A,B,D,ha,hb,hde,?_,hr,?_,?_⟩
  · apply lt_of_not_ge
    intro hle
    rw [hde] at hd
    exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hg.le hle) hd
  · have hh : IsCoprime h' C := by
      exact ⟨h,-g*n,by linarith only [hinv]⟩
    have hp := (hq.mul_left hh).neg_left.add_mul_right_left t
    rwa [show -(q₀*h') + t*C = B by unfold B; ring] at hp
  · apply Int.modEq_iff_dvd.mpr
    exact ⟨-n*q₀^2*v, by unfold D; ring⟩

/-- Converse recovery of the first congruence from the second. -/
theorem first_congruence {C A B D q₀ v h h' n t : ℤ}
    (hq : IsCoprime C q₀) (hinv : h*h' = 1+C*n)
    (ht : C*t = q₀*h'+B) (he : A*B+C*D=q₀^2*v) :
    C ∣ q₀*v*h + A := by
  apply hq.dvd_of_dvd_mul_left
  refine ⟨h*D + A*(h*t-q₀*n), ?_⟩
  linear_combination -h*he - A*h*ht - A*q₀*hinv



/-- Local calculation with either lift coordinate. In the first chart
the coordinate is h. In the second it is the quotient t. -/
theorem odd_lifts {I : Type} [Fintype I] (χ : Quad F) (q A B C D v : F)
    (s t : I → F)
    (h₁ : C ≠ 0 → ∃ e : I ≃ {x : F // x ≠ 0},
      ∀ i, C*s i = q*v*(e i).val + A ∧ C*t i = q/(e i).val + B)
    (h₂ : C = 0 → B ≠ 0 ∧ Function.Bijective t ∧
      ∀ i, s i*(C*t i-B) = D+A*t i) :
    (∑ i, χ.val (s i) * χ.val (t i)) =
      plain χ q (A,B) (C,D) v + ramified χ (A,B) (C,D) v := by
  by_cases hc : C = 0
  · obtain ⟨hb,ht,hst⟩ := h₂ hc
    simp only [plain,ramified,hc,true_or,if_true,sum_const_zero,zero_add]
    apply Fintype.sum_equiv (Equiv.ofBijective t ht)
    intro i
    exact ramified_quotient χ hc hb (hst i)
  · obtain ⟨e,he⟩ := h₁ hc
    simp only [plain,ramified,hc,false_or,if_false,sum_const_zero,add_zero]
    simp_rw [← ite_not _ _ (0:ℂ)]
    rw [← Finset.sum_filter,Finset.sum_subtype _ (p := fun h : F => h ≠ 0) (by simp)]
    exact Fintype.sum_equiv e _ _ (fun i => plain_quotient χ hc (he i).1 (he i).2)

/-- CRT and multiplicative characters, with the coordinate equivalence
and the local factorization placed explicitly among the inputs. -/
theorem crt_expansion {H I : Type} [Fintype H] [Fintype I]
    {J : I → Type} [∀ i, Fintype (J i)]
    (e : H ≃ ∀ i, J i) (f : H → ℂ) (u : ∀ i, J i → ℂ)
    (hf : ∀ h, f h = ∏ i, u i (e h i)) :
    (∑ h, f h) = ∏ i, ∑ j, u i j := by
  classical
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv e _ _ hf

/-- The multiplicative overhead, with an explicit choice of the small
prime threshold. Here s is the set of odd primes dividing g. -/
theorem overhead {ε : ℝ} (hε : 0 < ε) (N : ℕ) (hN : (4:ℝ)^ε⁻¹ ≤ N)
    (s : Finset ℕ) (hs : ∀ p ∈ s, 1 ≤ p) :
    4^s.card ≤ (4:ℝ)^N * (↑(∏ p ∈ s, p) : ℝ)^ε := by
  have he : ∀ p ∈ s, (4:ℝ) ≤ (if p < N then 4 else 1) * (p:ℝ)^ε := by
    intro p hp
    by_cases hn : p < N
    · rw [if_pos hn]
      exact le_mul_of_one_le_right (by norm_num)
        (Real.one_le_rpow (by exact_mod_cast hs p hp) hε.le)
    · rw [if_neg hn,one_mul,← Real.rpow_inv_rpow (by norm_num : (0:ℝ) ≤ 4) hε.ne']
      exact Real.rpow_le_rpow (by positivity) (hN.trans (by exact_mod_cast le_of_not_gt hn)) hε.le
  have hm := Finset.prod_le_prod (fun p (_ : p ∈ s) => by norm_num : ∀ p ∈ s, (0:ℝ) ≤ 4) he
  rw [prod_const,prod_mul_distrib,← prod_filter] at hm
  rw [prod_const] at hm
  have hc : (s.filter (· < N)).card ≤ N := by
    rw [← card_range N]
    exact card_le_card (by intro p hp; simpa using (mem_filter.mp hp).2)
  have hp : ∏ p ∈ s, (p : ℝ)^ε = (↑(∏ p ∈ s, p) : ℝ)^ε := by
    clear hs hm he hc
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi,prod_insert hi,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),ih]
  rw [hp] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hc) (by positivity))

/-- Combine the odd and dyadic parts, absorbing outside primes and
the sign in the bounded function u. This is uniform in the residue maps. -/
theorem assemble {g q : ℕ} (s : Finset ℕ) (hs : ∀ p ∈ s, 1 ≤ p)
    (hg : (∏ p ∈ s, p) ≤ g) (hq : g ≤ q)
    (u : X → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1)
    (D : X → Y → Z → ℂ) (hD : Split 4096 D)
    (P : ℕ → X → Y → Z → ℂ) (hP : ∀ p ∈ s, Split (4*p) (P p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, Split n (fun x y z => u x * D x y z * ∏ p ∈ s, P p x y z) ∧
    (n:ℝ) ≤ (4096 * 4^⌈(4:ℝ)^ε⁻¹⌉₊) * g * (q:ℝ)^ε := by
  have h₀ := atom u (fun _ : Y => 1) (fun _ : Z => 1) hu (by simp) (by simp)
  have h₁ : Split 1 (fun x (_ : Y) (_ : Z) => u x) := by simpa using h₀
  refine ⟨_,(h₁.mul hD).mul (split_prod s P (fun p => 4*p) hP),?_⟩
  rw [prod_mul_distrib,prod_const]
  simp only [one_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hov := overhead hε _ (Nat.le_ceil _) s hs
  have hq' := Real.rpow_le_rpow (by positivity : 0 ≤ (↑(∏ p ∈ s, p) : ℝ))
    (show (↑(∏ p ∈ s, p) : ℝ) ≤ (q:ℝ) by exact_mod_cast hg.trans hq) hε.le
  have hu' := hov.trans (mul_le_mul_of_nonneg_left hq' (by positivity))
  have hmul := mul_le_mul hu' (show (↑(∏ p ∈ s, p) : ℝ) ≤ (g:ℝ) by exact_mod_cast hg)
    (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_left hmul (by norm_num : (0:ℝ) ≤ 4096)).trans
  exact le_of_eq (by ring)


/-- Local quotients from the CRT parametrization. They need not
themselves separate. The two cases specify which coordinate is free. -/
structure LiftFamily (F : Type) [Field F] (q A B C D v : F) where
  I : Type
  fin : Fintype I
  s : I → F
  t : I → F
  away : C ≠ 0 → ∃ e : I ≃ {x : F // x ≠ 0},
    ∀ i, C*s i = q*v*(e i).val + A ∧ C*t i = q/(e i).val + B
  over : C = 0 → B ≠ 0 ∧ Function.Bijective t ∧
      ∀ i, s i*(C*t i-B) = D+A*t i

attribute [local instance] LiftFamily.fin

/-- Reduction maps to an odd residue field of size p. -/
structure Chart (p : ℕ) (X Y Z : Type) where
  F : Type
  field : Field F
  dec : DecidableEq F
  fin : Fintype F
  card : Fintype.card F = p
  χ : Quad F
  q₀ : F
  ab : X → F × F
  cd : Y → F × F
  V : Z → F

attribute [local instance] Chart.field Chart.dec Chart.fin

def Chart.factor {p : ℕ} (r : Chart p X Y Z) (x : X) (y : Y) (z : Z) : ℂ :=
  plain r.χ r.q₀ (r.ab x) (r.cd y) (r.V z) + ramified r.χ (r.ab x) (r.cd y) (r.V z)

theorem Chart.split {p : ℕ} (r : Chart p X Y Z) :
    Split (4*p) r.factor := by
  have h := (odd_split r.χ r.q₀).pull r.ab r.cd r.V
  rw [r.card] at h
  exact h

abbrev Chart.Lifts {p : ℕ} (r : Chart p X Y Z) (x : X) (y : Y) (z : Z) :=
  LiftFamily r.F r.q₀ (r.ab x).1 (r.ab x).2 (r.cd y).1 (r.cd y).2 (r.V z)

def Chart.piece {p : ℕ} (r : Chart p X Y Z) {x : X} {y : Y} {z : Z}
    (l : r.Lifts x y z) (i : l.I) := r.χ.val (l.s i) * r.χ.val (l.t i)

theorem Chart.sum_piece {p : ℕ} (r : Chart p X Y Z) {x : X} {y : Y} {z : Z}
    (l : r.Lifts x y z) : (∑ i, r.piece l i) = r.factor x y z := by
  exact odd_lifts r.χ r.q₀ _ _ _ _ _ l.s l.t l.away l.over

/-- A row after the CRT change of coordinates, with one padded slot for
each possible dyadic lift. The second coordinate ranges over the Cartesian
product of odd local lifts. -/
def coordinates (s : Finset ℕ) (R : ∀ p : s, Chart p.val X Y Z)
    (x : X) (y : Y) (z : Z) (l : ∀ p : s, (R p).Lifts x y z)
    (u : ℂ) (d : Fin 8 → ℂ) : ℂ :=
  ∑ i, ∑ j : ∀ p : s, (l p).I, u * d i * ∏ p : s, (R p).piece (l p) (j p)

/-- Separation on an arbitrary domain (in the application, (7.1)).
Input is a CRT parametrization at each point, with no separation assumed
for the local quotients or their sums. The construction of those
parametrizations from the original Poisson coefficient is separate. -/
theorem from_coordinates {g q : ℕ} (s : Finset ℕ)
    (hs : ∀ p ∈ s, 1 ≤ p) (hg : (∏ p ∈ s, p) ≤ g) (hq : g ≤ q)
    (R : ∀ p : s, Chart p.val X Y Z)
    (u : X → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1)
    (c : Y → Fin 64) (b : Z → Fin 8)
    (d : Fin 8 → X → Fin 64 → Fin 8 → ℂ) (hd : ∀ i x j t, ‖d i x j t‖ ≤ 1)
    (dom : X → Y → Z → Prop) (K : X → Y → Z → ℂ)
    (coords : ∀ x y z, dom x y z → ∃ l : ∀ p : s, (R p).Lifts x y z,
      K x y z = coordinates s R x y z l (u x) (fun i => d i x (c y) (b z)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (G : X → Y → Z → ℂ), Split n G ∧
      (n:ℝ) ≤ (4096 * 4^⌈(4:ℝ)^ε⁻¹⌉₊) * g * (q:ℝ)^ε ∧
      ∀ x y z, dom x y z → K x y z = G x y z := by
  classical
  let P : ℕ → X → Y → Z → ℂ :=
    fun p => if h : p ∈ s then (R ⟨p,h⟩).factor else fun _ _ _ => 0
  have hP : ∀ p ∈ s, Split (4*p) (P p) := by
    intro p hp
    unfold P
    rw [dif_pos hp]
    exact (R ⟨p,hp⟩).split
  have hD := (dyadic (by simp) (by simp) (by simp) d hd).pull id c b
  obtain ⟨n,hG,hn⟩ := assemble s hs hg hq u hu _ hD P hP hε
  refine ⟨n,_,hG,hn,?_⟩
  intro x y z hxyz
  obtain ⟨l,hl⟩ := coords x y z hxyz
  have hprod : (∏ p ∈ s, P p x y z) =
      ∑ j : ∀ p : s, (l p).I, ∏ p : s, (R p).piece (l p) (j p) := by
    rw [← Fintype.prod_sum (fun p i => (R p).piece (l p) i)]
    rw [← Finset.prod_attach s (fun p => P p x y z)]
    apply prod_congr rfl
    intro p _
    simp only [Chart.sum_piece,P,dif_pos p.property]
  dsimp only [id_eq]
  rw [hl,coordinates,hprod,mul_sum _ _ (u x),Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]


/-- Quotients are determined locally. Set m = p^ord_p(C), d = p^ord_p(g),
P = p^ord_p(q), c = C/m and take r equal to q₀ v or q₀. -/
theorem quotient_independence {P m d c r a h k s t : ℤ}
    (hm : m ≠ 0) (hc : IsCoprime P c) (hd : P ∣ r*d)
    (hh : h ≡ k [ZMOD m*d])
    (hs : m*c*s = r*h+a) (ht : m*c*t = r*k+a) :
    s ≡ t [ZMOD P] := by
  obtain ⟨b,hb⟩ := Int.modEq_iff_dvd.mp hh
  have he : c*(t-s) = r*d*b := by
    apply mul_left_cancel₀ hm
    linear_combination ht - hs + r*hb
  apply Int.modEq_iff_dvd.mpr
  apply hc.dvd_of_dvd_mul_left
  rw [he]
  exact dvd_mul_of_dvd_left hd b

/-- The difference of quotients for inverse lifts differing by m times z. -/
theorem quotient_shift {m c r a h z s t : ℤ} (hm : m ≠ 0)
    (hs : m*c*s = r*h+a) (ht : m*c*t = r*(h+m*z)+a) :
    c*t = c*s + r*z := by
  apply mul_left_cancel₀ hm
  linear_combination ht - hs

/-- Consequently the free quotient coordinate is bijective, even
over the dyadic rings where division by a nonunit would be invalid. -/
theorem affine_quotient {R : Type} [CommRing R] (a c r : R)
    (hc : IsUnit c) (hr : IsUnit r) (t : R → R)
    (eq : ∀ z, c*t z = a + r*z) : Function.Bijective t := by
  have hinj : Function.Injective (fun z : R => c*z) := by
    obtain ⟨u,rfl⟩ := hc
    exact fun _ _ h => u.mul_right_inj.mp h
  have hb := lift_permutation a r hr
  constructor
  · intro x y hxy
    apply hb.1
    change a+r*x = a+r*y
    rw [← eq,← eq,hxy]
  · intro y
    obtain ⟨x,hx⟩ := hb.2 (c*y)
    exact ⟨x,hinj ((eq x).trans hx)⟩

/-- The dyadic summand when C is even. The only character input
needed is the quadratic identity at the unit Ct−B. -/
theorem dyadic_lift {R : Type} [CommRing R] (χ : R →* ℂ)
    {A B C D s t : R} (hu : χ (C*t-B) * χ (C*t-B) = 1)
    (hl : s*(C*t-B) = D+A*t) :
    χ s * χ t = χ (t * (D+A*t) * (C*t-B)) := by
  rw [← hl,show t * (s*(C*t-B)) * (C*t-B) = (C*t-B)*(C*t-B)*(s*t) by ring,
    map_mul,map_mul,map_mul,hu,one_mul]

end QuadraticTwists.Separation
