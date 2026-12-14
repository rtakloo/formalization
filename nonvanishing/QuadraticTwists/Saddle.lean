import QuadraticTwists.Projection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The angular inverse and its uniform estimates (§6)

In the notation of R. Takloo-Bighash, C is the angular scale, D is
Δ and T is the signed 2σU. The estimates keep Δ explicit and do not
require the angle to lie in a fixed compact subinterval of (−π/2,π/2).
-/
noncomputable section
namespace QuadraticTwists.Saddle
open Real Set Projection

def arc (C T s : ℝ) := arcsin ((s+T) / C)
def gap (C T s : ℝ) := √(C^2 - (s+T)^2)

structure ArcData (C T D : ℝ) : Prop where
  pc : 0 < C
  pd : 0 < D
  eq : D^2 = C^2 - T^2

variable {C T D s t U x y M N a b q c v σ ν : ℝ}

theorem short (d : ArcData C T D) (hs : 6*C*|s| ≤ D^2) :
    0 < C^2 - (s+T)^2 ∧ D/2 ≤ gap C T s ∧
    |gap C T s - D| ≤ 3*C*|s|/D := by
  have pc := d.pc
  have pd := d.pd
  have h1 : |s| ≤ C := by
    apply le_of_mul_le_mul_left _ (show 0 < 6*C by positivity)
    nlinarith only [d.eq,hs,sq_nonneg C,sq_nonneg T]
  have h2 : |T| ≤ C := by
    rw [abs_le]
    constructor <;> nlinarith [d.eq]
  have h3 : |C^2 - (s+T)^2 - D^2| ≤ 3*C*|s| := by
    rw [d.eq,show C^2 - (s+T)^2 - (C^2-T^2) = -(s+2*T)*s by ring,
        abs_mul,abs_neg]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply (abs_add_le s (2*T)).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [h1,h2]
  have hl := (abs_le.mp h3).1
  have he : 0 < C^2 - (s+T)^2 := by nlinarith only [hl,hs,sq_pos_of_pos pd]
  have g : gap C T s ^ 2 = C^2 - (s+T)^2 := Real.sq_sqrt he.le
  have pg : 0 < gap C T s := Real.sqrt_pos_of_pos he
  refine ⟨he,by nlinarith only [g,hl,hs,pg,pd],?_⟩
  rw [le_div_iff₀ pd]
  apply le_trans (mul_le_mul_of_nonneg_left
    (show D ≤ gap C T s + D by linarith) (abs_nonneg _))
  rw [← abs_of_pos (add_pos pg pd),← abs_mul,mul_comm (_ - _),← sq_sub_sq,g]
  exact h3

theorem inside (pc : 0 < C) (he : 0 < C^2 - (s+T)^2) :
    (s+T)/C ∈ Ioo (-1:ℝ) 1 := by
  rw [mem_Ioo,lt_div_iff₀ pc,div_lt_iff₀ pc]
  constructor <;> nlinarith only [he,pc]

theorem derivative (pc : 0 < C) (he : 0 < C^2 - (s+T)^2) :
    HasDerivAt (arc C T) (1/gap C T s) s := by
  obtain ⟨hl,hr⟩ := inside pc he
  have hd := (Real.hasDerivAt_arcsin hl.ne' hr.ne).comp s
    (((hasDerivAt_id' s).add_const T).div_const C)
  convert hd using 1
  rw [show 1-((s+T)/C)^2 = (C^2 - (s+T)^2)/C^2 by field_simp,
    Real.sqrt_div he.le, Real.sqrt_sq pc.le]
  unfold gap
  have hg := Real.sqrt_pos_of_pos he
  field_simp

theorem jacobian (d : ArcData C T D) (hs : 6*C*|s| ≤ D^2) :
    |1/gap C T s - 1/D| ≤ 6*C*|s|/D^3 := by
  obtain ⟨he,hl,hg⟩ := short d hs
  have pd := d.pd
  have pc := d.pc
  have pg := (half_pos pd).trans_le hl
  rw [div_sub_div _ _ pg.ne' pd.ne',one_mul,mul_one,abs_div,
    abs_of_pos (mul_pos pg pd),abs_sub_comm]
  exact (div_le_div₀ (by positivity) hg (by positivity)
    (mul_le_mul_of_nonneg_right hl pd.le)).trans_eq (by field_simp;ring)

theorem taylor (d : ArcData C T D) (hs : 6*C*|s| ≤ D^2) :
    |arc C T s - (arc C T 0 + s/D)| ≤ 6*C*s^2/D^3 := by
  have pc := d.pc
  have pd := d.pd
  have hm (w : ℝ) (hw : w ∈ Icc (-|s|) |s|) : 6*C*|w| ≤ D^2 :=
    (mul_le_mul_of_nonneg_left (abs_le.mpr hw) (by positivity)).trans hs
  have hd (w : ℝ) (hw : w ∈ Icc (-|s|) |s|) :
      HasDerivWithinAt (fun u => arc C T u - u/D)
        (1/gap C T w - 1/D) (Icc (-|s|) |s|) w :=
    ((derivative pc (short d (hm w hw)).1).sub
      ((hasDerivAt_id' w).div_const D)).hasDerivWithinAt
  have hb (w : ℝ) (hw : w ∈ Icc (-|s|) |s|) :
      ‖1/gap C T w - 1/D‖ ≤ 6*C*|s|/D^3 := by
    rw [Real.norm_eq_abs]
    exact (jacobian d (hm w hw)).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_le.mpr hw) (by positivity)) (by positivity))
  have h := (convex_Icc (-|s|) |s|).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (show (0:ℝ) ∈ Icc (-|s|) |s| from ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩)
    (show s ∈ Icc (-|s|) |s| from ⟨neg_abs_le _,le_abs_self _⟩)
  simp only [zero_div,sub_zero,Real.norm_eq_abs,
    show arc C T s - s/D - arc C T 0 = arc C T s - (arc C T 0+s/D) by ring] at h
  apply h.trans_eq
  rw [div_mul_eq_mul_div,mul_assoc,←sq,sq_abs]

/-- The actual inverse branch on the positive-cosine interval. -/
theorem inverse_arc (d : ArcData C T D) (hs : 6*C*|s| ≤ D^2) :
    C*sin (arc C T s) - T = s ∧ C*cos (arc C T s) = gap C T s := by
  have pc := d.pc
  have he := (short d hs).1
  obtain ⟨hl,hr⟩ := inside pc he
  unfold arc gap
  constructor
  · rw [sin_arcsin hl.le hr.le]
    field_simp
  · rw [cos_arcsin,show 1-((s+T)/C)^2 = (C^2 - (s+T)^2)/C^2 by field_simp,
      Real.sqrt_div he.le,Real.sqrt_sq pc.le]
    field_simp


variable {L Z : ℝ}
/-- A scale L=4π√(MN)/(cq) common to the three lengths. -/
structure Geometry (C U D L x y : ℝ) : Prop where
  pL : 0 < L
  px : 0 < x
  py : 0 < y
  angular : C = L*√(x+y)
  radial : 2*U = L*√x
  disc : D = L*√y

theorem arcData (g : Geometry C U D L x y) (sg : σ = 1 ∨ σ = -1) :
    ArcData C (2*σ*U) D := by
  have pl := g.pL
  have px := g.px
  have py := g.py
  refine ⟨by rw [g.angular];positivity,by rw [g.disc];positivity,?_⟩
  rw [show 2*σ*U = σ*(2*U) by ring,g.radial,g.angular,g.disc,
    mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt py.le,Real.sq_sqrt px.le,
    Real.sq_sqrt (add_nonneg px.le py.le)]
  rcases sg with rfl|rfl <;> ring

theorem saddle_angle (g : Geometry C U D L x y) (sg : σ = 1 ∨ σ = -1) :
    arc C (2*σ*U) 0 = σ * phase x y := by
  have d := arcData g sg
  have h0 : 6*C*|(0:ℝ)| ≤ D^2 := by simp [sq_nonneg]
  have h := inverse_arc d h0
  have ha := inside d.pc (short d h0).1
  have hg : gap C (2*σ*U) 0 = D := by
    rw [gap,zero_add,← d.eq,Real.sqrt_sq d.pd.le]
  have pc := d.pc
  have pd := d.pd
  have hx := g.px
  have hy := g.py
  have pl := g.pL
  rw [phase_eq hx,arc,Real.arcsin_eq_arctan ha,← Real.cos_arcsin]
  change arctan ((0+2*σ*U)/C / cos (arc C (2*σ*U) 0)) = _
  have hcos : cos (arc C (2*σ*U) 0) = D/C :=
    (eq_div_iff pc.ne').mpr ((mul_comm _ _).trans (h.2.trans hg))
  rw [hcos,zero_add,div_div_div_cancel_right₀ pc.ne',
    show 2*σ*U = σ*(2*U) by ring,g.radial,g.disc,Real.sqrt_div hx.le]
  rw [show σ*(L*√x)/(L*√y) = σ*(√x/√y) by field_simp; ring]
  rcases sg with rfl|rfl <;> simp

theorem prefactor (g : Geometry C U D L x y) (hn : 0 < ν) (hp : 0 < M*N)
    (pc : 0 < c) (pq : 0 < q) (hL : L = 4*π*√(M*N)/(c*q)) :
    √(M*N)/π * (2*π/D) * √(π*D/(U*ν)) =
      c*q/(√(2*π*ν)*(x*y)^(1/4:ℝ)) := by
  have hx := g.px
  have hy := g.py
  have pl := g.pL
  have pd : 0 < D := by rw [g.disc];positivity
  have pu : 0 < U := by linarith [g.radial,show 0 < L*√x by positivity]
  have h4 : ((x*y)^(1/4:ℝ))^2 = √x*√y := by
    rw [← Real.rpow_mul_natCast (by positivity),← Real.sqrt_mul hx.le,Real.sqrt_eq_rpow]
    norm_num
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,div_pow,div_pow,Real.sq_sqrt (by positivity),
    div_pow,mul_pow (√(2*π*ν)),h4,Real.sq_sqrt (by positivity)]
  rw [show U = L*√x/2 by linarith [g.radial],g.disc]
  have hS : √(M*N) = L*(c*q)/(4*π) := by rw [hL];field_simp
  rw [Real.sq_sqrt (by positivity : 0 ≤ 2*π*ν),← Real.sq_sqrt hp.le,hS]
  field_simp
  ring


def freq (a M c q : ℝ) := 2*π*a*M/(c*q)
def z0 (A B : ℝ) := log (B/A)/2

/-- The frequency cut and discriminant at positive product, for either
sign of the underlying pair. -/
theorem geometry (pc : 0 < c) (pq : 0 < q) (pm : 0 < M) (pn : 0 < N)
    (pv : 0 < v) (px : 0 < a*b) (py : 0 < v*q^2-a*b) :
    let L := 4*π*√(M*N)/(c*q)
    Geometry (4*π*√(v*M*N)/c) (√(freq a M c q * freq b N c q))
      (L*√(v*q^2-a*b)) L (a*b) (v*q^2-a*b) := by
  dsimp
  refine ⟨by positivity,px,py,?_,?_,rfl⟩
  · rw [add_sub_cancel, Real.sqrt_mul (by positivity : 0 ≤ v), Real.sqrt_sq pq.le,
      mul_assoc v M N,Real.sqrt_mul pv.le]
    field_simp
    ring
  · have prod : freq a M c q * freq b N c q =
      (2*π/(c*q))^2 * (M*N) * (a*b) := by unfold freq; ring
    rw [prod,Real.sqrt_mul (by positivity),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
    ring

theorem centered {A B : ℝ} (hab : 0 < A*B) (sa : σ*A > 0) (sg : σ = 1 ∨ σ = -1) :
    A*exp (z0 A B) = σ*√(A*B) ∧ B*exp (-z0 A B) = σ*√(A*B) := by
  have pa : A ≠ 0 := left_ne_zero_of_mul hab.ne'
  have h : 0 < B/A := by
    rw [show B/A = (A*B)/A^2 by field_simp;ring]; positivity
  have hs : σ^2 = 1 := by rcases sg with rfl|rfl <;> norm_num
  have he : exp (z0 A B) = √(B/A) := by rw [z0,exp_half,exp_log h]
  have first : σ*A*√(B/A) = √(A*B) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,hs,sq_sqrt h.le,sq_sqrt hab.le]
    field_simp; ring
  have e1 : A*exp (z0 A B) = σ*√(A*B) := by
    rw [he,← first]
    linarith only [congrArg (fun s => s*A*√(B/A)) hs]
  refine ⟨e1,?_⟩
  rw [exp_neg,he,← e1,he,← div_eq_mul_inv]
  rw [div_eq_iff (by positivity),mul_assoc,←sq,sq_sqrt h.le]
  field_simp

theorem quadratic_phase {A B : ℝ} (hab : 0 < A*B) (sa : σ*A > 0)
    (sg : σ = 1 ∨ σ = -1) (z : ℝ) :
    A*exp z + B*exp (-z) =
      2*σ*√(A*B) + σ*√(A*B)*(2*sinh ((z-z0 A B)/2))^2 := by
  obtain ⟨a1,b1⟩ := centered hab sa sg
  calc
    _ = 2*σ*√(A*B)*cosh (z-z0 A B) := by
      rw [Real.cosh_eq]
      conv_lhs =>
        rw [show z = z0 A B + (z-z0 A B) by ring,show -(z0 A B + (z-z0 A B)) =
          -z0 A B + -(z-z0 A B) by ring,exp_add,exp_add,←mul_assoc,←mul_assoc,a1,b1]
      ring
    _ = _ := by
      have he := cosh_two_mul ((z-z0 A B)/2)
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
      rw [he,cosh_sq]
      ring

theorem stationary_arguments (g : Geometry C U D L x y)
    (hL : L = 4*π*√(M*N)/(c*q))
    (pm : 0 < M) (pn : 0 < N) (pc : 0 < c) (pq : 0 < q) (hx : 0 < a*b) :
    M*(ν/D)*exp (z0 (freq a M c q) (freq b N c q)) =
      ν*c*q/(4*π*√y)*√(b/a) ∧
    N*(ν/D)*exp (-z0 (freq a M c q) (freq b N c q)) =
      ν*c*q/(4*π*√y)*√(a/b) := by
  have pa : a ≠ 0 := left_ne_zero_of_mul hx.ne'
  have pb : b ≠ 0 := right_ne_zero_of_mul hx.ne'
  have hy := g.py
  have h : 0 < b/a := by rw [show b/a = (a*b)/a^2 by field_simp;ring];positivity
  have h' : 0 < a/b := by rw [show a/b = (a*b)/b^2 by field_simp;ring];positivity
  have he : freq b N c q / freq a M c q = b/a * (N/M) := by
    unfold freq;field_simp;ring
  have he' : (b/a * (N/M))⁻¹ = a/b * (M/N) := by rw [mul_inv,inv_div,inv_div]
  unfold z0
  rw [he,g.disc,hL,exp_half,exp_log (by positivity),← neg_div,← log_inv,exp_half,
    he',exp_log (by positivity),sqrt_mul h.le,sqrt_mul h'.le,sqrt_div pn.le,sqrt_div pm.le,sqrt_mul pm.le]
  constructor
  · have H : √M*√M = M := Real.mul_self_sqrt pm.le
    field_simp
    conv_lhs => rw [← H]
    ring
  · have H : √N*√N = N := Real.mul_self_sqrt pn.le
    field_simp
    conv_lhs => rw [← H]
    ring


def wave (t : ℝ) := Complex.exp (t * Complex.I)

theorem wave_norm (t : ℝ) : ‖wave t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem wave_diff (a b : ℝ) : ‖wave a - wave b‖ ≤ |a-b| := by
  have hd (x : ℝ) (_ : x ∈ (Set.univ : Set ℝ)) :
      HasDerivWithinAt wave (wave x * Complex.I) Set.univ x := by
    have h := (((hasDerivAt_id' x).ofReal_comp).mul_const Complex.I).cexp
    exact (by simpa [wave] using h : HasDerivAt wave (wave x * Complex.I) x).hasDerivWithinAt
  have hb (x : ℝ) (_ : x ∈ (Set.univ : Set ℝ)) :
      ‖wave x * Complex.I‖ ≤ 1 := by rw [norm_mul,wave_norm,Complex.norm_I,one_mul]
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb (Set.mem_univ b) (Set.mem_univ a)
  simpa using h


theorem three_terms {j k : ℝ} (hj : |j| ≤ 1) (hk : |k| ≤ 1) (a b f g : ℝ) :
    ‖(a:ℂ)*j*wave f - (b:ℂ)*k*wave g‖ ≤ |a-b| + |b| * |j-k| + |b| * |f-g| := by
  rw [show (a:ℂ)*j*wave f - (b:ℂ)*k*wave g =
    ((↑(a-b : ℝ) * (j:ℂ) * wave f + (b:ℂ)*↑(j-k : ℝ)*wave f) +
     (b:ℂ)*k*(wave f-wave g)) by push_cast;ring]
  apply (norm_add_le _ _).trans
  apply add_le_add ((norm_add_le _ _).trans _) _
  · simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,wave_norm,mul_one]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hj) le_rfl
  · simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hk)
      (wave_diff f g) (norm_nonneg _) (abs_nonneg _)

def integrand (κ : ℝ → ℝ) (ν C T s : ℝ) : ℂ :=
  ((1/gap C T s : ℝ):ℂ) * κ (gap C T s/ν) * wave (-ν * arc C T s)

def linearized (κ : ℝ → ℝ) (ν C T D s : ℝ) : ℂ :=
  ((1/D : ℝ):ℂ) * κ (D/ν) * wave (-ν * (arc C T 0 + s/D))

def cost (C D ν L : ℝ) :=
  6*C/D^3 + 3*L*C/(D^2*ν) + 6*ν*C/D^4

/-- Uniform majorant before integration against the Fourier transform. -/
theorem pointwise_error (d : ArcData C T D) (hs : 6*C*|s| ≤ D^2)
    (pn : 0 < ν) (hl : 0 ≤ L) (κ : ℝ → ℝ)
    (hb : ∀ x, |κ x| ≤ 1) (hκ : ∀ x y, |κ x - κ y| ≤ L*|x-y|) :
    ‖integrand κ ν C T s - linearized κ ν C T D s‖ ≤ cost C D ν L * (|s| + s^2) := by
  have pc := d.pc
  have pd := d.pd
  have e₂ : |κ (gap C T s/ν) - κ (D/ν)| ≤ L*(3*C*|s|/D/ν) := by
    apply (hκ _ _).trans
    rw [← sub_div,abs_div,abs_of_pos pn]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (short d hs).2.2 pn.le) hl
  have e₃ : |-ν*arc C T s - -ν*(arc C T 0 + s/D)| ≤ ν*(6*C*s^2/D^3) := by
    rw [← mul_sub,abs_mul,abs_neg,abs_of_pos pn]
    exact mul_le_mul_of_nonneg_left (taylor d hs) pn.le
  apply (three_terms (hb _) (hb _) _ _ _ _).trans
  rw [abs_of_pos (by positivity : 0 < 1 / D)]
  apply (add_le_add (add_le_add (jacobian d hs) (mul_le_mul_of_nonneg_left e₂ (by positivity)))
    (mul_le_mul_of_nonneg_left e₃ (by positivity))).trans
  unfold cost
  have he : 6*C*|s|/D^3 + 1/D*(L*(3*C*|s|/D/ν)) + 1/D*(ν*(6*C*s^2/D^3)) =
      (6*C/D^3 + 3*L*C/(D^2*ν))*|s| + 6*ν*C/D^4*s^2 := by ring
  rw [he]
  conv_rhs => rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg s))
    (by positivity)) (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg s))
    (by positivity))

open MeasureTheory
/-- Absolute integration of the short-interval error. The hypothesis on
the transform is only its first two absolute moments. -/
theorem integrated_error (d : ArcData C T D) {R : ℝ} (hs : 6*C*R ≤ D^2)
    (pn : 0 < ν) (hl : 0 ≤ L) (κ : ℝ → ℝ)
    (hb : ∀ x, |κ x| ≤ 1) (hκ : ∀ x y, |κ x - κ y| ≤ L*|x-y|)
    (W : ℝ → ℂ) (m : ℝ)
    (hi : IntegrableOn (fun s : ℝ => (|s| + s^2)*‖W s‖) (Icc (-R) R))
    (hm : (∫ s in Icc (-R) R, (|s| + s^2)*‖W s‖) ≤ m) :
    ‖∫ s in Icc (-R) R, (integrand κ ν C T s - linearized κ ν C T D s) * W s‖ ≤
      cost C D ν L * m := by
  have pc := d.pc
  have pd := d.pd
  have hz : 0 ≤ cost C D ν L := by unfold cost; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left hm hz)
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (pointwise_error d ((mul_le_mul_of_nonneg_left (abs_le.mpr ht) (by positivity)).trans hs)
      pn hl κ hb hκ) (norm_nonneg _)


theorem wave_add (a b : ℝ) : wave (a+b) = wave a * wave b := by
  rw [wave,Complex.ofReal_add,add_mul,Complex.exp_add]; rfl

/-- Fourier convention in §6. Only the bare inversion formula is
required of the pair (W,W₁). -/
def InversePair (W W₁ : ℝ → ℂ) :=
  ∀ w : ℝ, (∫ s : ℝ, wave (-w*s) * W s) = ((2*π:ℝ):ℂ)*W₁ w

theorem angular_main (g : Geometry C U D L x y) (sg : σ = 1 ∨ σ = -1)
    {W W₁ : ℝ → ℂ} (inv : InversePair W W₁) (κ : ℝ → ℝ)
    (hk : W₁ (ν/D) = 0 ∨ κ (D/ν) = 1) :
    (∫ s : ℝ, linearized κ ν C (2*σ*U) D s * W s) =
      ((2*π/D:ℝ):ℂ) * wave (-σ*ν*phase x y) * W₁ (ν/D) := by
  have he : (fun s => linearized κ ν C (2*σ*U) D s * W s) =
      (fun s => (((1/D:ℝ):ℂ) * κ (D/ν) * wave (-σ*ν*phase x y)) *
        (wave (-(ν/D)*s) * W s)) := by
    funext s
    rw [linearized,saddle_angle g sg,show -ν*(σ*phase x y+s/D) =
      -σ*ν*phase x y + -(ν/D)*s by ring,wave_add]
    ring
  rw [he,integral_const_mul,inv]
  rcases hk with hk|hk
  · simp [hk]
  · rw [hk]
    push_cast
    ring

/-- The radial Gaussian phase and the angular phase combine with the
geometric factors to give precisely the coefficient of Lemma 6.1. -/
theorem principal (g : Geometry C U D L x y) (hn : 0 < ν) (hp : 0 < M*N)
    (pc : 0 < c) (pq : 0 < q) (hL : L = 4*π*√(M*N)/(c*q)) (W₀ : ℂ) :
    ((√(M*N)/π:ℝ):ℂ) * (((2*π/D:ℝ):ℂ) * wave (-σ*ν*phase x y) *
      (wave (-σ*π/4) * ((√(π*D/(U*ν)):ℝ):ℂ)*W₀)) =
    ((c*q/(√(2*π*ν)*(x*y)^(1/4:ℝ)):ℝ):ℂ) *
      wave (-σ*(ν*phase x y + π/4)) * W₀ := by
  rw [← prefactor g hn hp pc pq hL,show -σ*(ν*phase x y + π/4) =
      -σ*ν*phase x y + -σ*π/4 by ring,wave_add]
  push_cast
  ring

/-- A sufficient margin for the whole short interval, obtained from
one point of the angular cutoff. -/
theorem margin {R t : ℝ} (pc : 0 < C) (_pr : 0 ≤ R) (rc : R ≤ C)
    (ht : |C*sin t - T| ≤ R) (large : 9*C*R ≤ (C*cos t)^2) :
    6*C*R ≤ C^2 - T^2 := by
  have hc : |C*sin t| ≤ C := by
    rw [abs_mul,abs_of_pos pc]
    exact mul_le_of_le_one_right pc.le (abs_sin_le_one t)
  have hb : |T| ≤ C+R := by
    have ha := abs_sub_abs_le_abs_sub (C*sin t) T
    have hd := abs_sub_abs_le_abs_sub T (C*sin t)
    rw [abs_sub_comm T] at hd
    linarith only [hd,ht,hc]
  have h : |(C*sin t)^2-T^2| ≤ 3*C*R := by
    rw [sq_sub_sq,abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) ht (abs_nonneg _) (by positivity)
  have ht' := (abs_le.mp h).1
  have htrig := congrArg (fun m => C^2*m) (sin_sq_add_cos_sq t)
  dsimp at htrig
  linarith only [ht',htrig,large]


/-- Replacing the Gaussian multiplier by one costs a second absolute
Fourier moment times the reciprocal of the radial parameter. -/
theorem gaussian_error (pu : 0 < U) {w : ℝ} (pw : 0 < w)
    (sg : σ = 1 ∨ σ = -1) (F : ℝ → ℂ) (hi : Integrable F)
    (h₂ : Integrable (fun x : ℝ => ‖F x‖*x^2)) :
    ‖(∫ x : ℝ, F x * wave (σ*x^2/(4*U*w))) - ∫ x : ℝ, F x‖ ≤
      (1/(4*U*w)) * ∫ x : ℝ, ‖F x‖*x^2 := by
  have hG : Integrable (fun x : ℝ => F x * wave (σ*x^2/(4*U*w))) := by
    refine hi.norm.mono' ?_ ?_
    · have hc : Continuous (fun x : ℝ => wave (σ*x^2/(4*U*w))) := by unfold wave;fun_prop
      exact hi.aestronglyMeasurable.mul hc.aestronglyMeasurable
    · filter_upwards with x
      simp [wave_norm]
  rw [← integral_sub hG hi,← integral_const_mul]
  apply norm_integral_le_of_norm_le (h₂.const_mul _)
  filter_upwards with x
  have hw := wave_diff (σ*x^2/(4*U*w)) 0
  rw [show wave 0 = 1 by simp [wave],sub_zero,abs_div,abs_mul,
      show |σ| = 1 by rcases sg with rfl|rfl <;> norm_num,one_mul,abs_of_nonneg (sq_nonneg x),
      abs_of_pos (by positivity : 0 < 4*U*w)] at hw
  rw [show F x * wave (σ*x^2/(4*U*w)) - F x =
    F x * (wave (σ*x^2/(4*U*w)) - 1) by ring,norm_mul]
  exact (mul_le_mul_of_nonneg_left hw (norm_nonneg (F x))).trans_eq (by ring)

/-- Replacement of the short angular integral by its linearized Fourier
inversion term. Only the linearized Fourier tail occurs on the right. -/
theorem angular_error (g : Geometry C U D L x y) (sg : σ = 1 ∨ σ = -1)
    {R B E : ℝ} (hs : 6*C*R ≤ D^2) (pn : 0 < ν) (hb : 0 ≤ B)
    {W W₁ : ℝ → ℂ} (inv : InversePair W W₁) (κ : ℝ → ℝ)
    (hk : W₁ (ν/D) = 0 ∨ κ (D/ν) = 1)
    (hk' : ∀ x, |κ x| ≤ 1) (hκ : ∀ x y, |κ x - κ y| ≤ B*|x-y|)
    (m : ℝ) (hi : IntegrableOn (fun s : ℝ => (|s| + s^2)*‖W s‖) (Icc (-R) R))
    (hm : (∫ s in Icc (-R) R, (|s| + s^2)*‖W s‖) ≤ m)
    (h₁ : IntegrableOn (fun s => integrand κ ν C (2*σ*U) s * W s) (Icc (-R) R))
    (h₂ : IntegrableOn (fun s => linearized κ ν C (2*σ*U) D s * W s) (Icc (-R) R))
    (tail : ‖(∫ s in Icc (-R) R, linearized κ ν C (2*σ*U) D s * W s) -
      ∫ s : ℝ, linearized κ ν C (2*σ*U) D s * W s‖ ≤ E) :
    ‖(∫ s in Icc (-R) R, integrand κ ν C (2*σ*U) s * W s) -
      ((2*π/D:ℝ):ℂ) * wave (-σ*ν*phase x y) * W₁ (ν/D)‖ ≤ cost C D ν B * m + E := by
  have hdiff := integrated_error (arcData g sg) hs pn hb κ hk' hκ W m hi hm
  rw [← angular_main g sg inv κ hk]
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _
    (∫ s in Icc (-R) R, linearized κ ν C (2*σ*U) D s * W s) _)
  apply add_le_add _ tail
  rw [← integral_sub h₁ h₂]
  simpa only [sub_mul] using hdiff

/-- Relative dyadic scale error with explicit constants. The lower bound
on Δ controls 1/U and the upper bound controls C/K². -/
theorem relative_cost (g : Geometry C U D L x y) {K B : ℝ} (pk : 0 < K)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (pb : 0 < B) (lo : K ≤ B*D) (up : D ≤ B*K) :
    1/U + C/K^2 ≤ 3*B*√(x+y)/K := by
  have px := g.px
  have py := g.py
  have pl := g.pL
  have pu : 0 < U := by linarith [g.radial,show 0 < L*√x by positivity]
  have sx := Real.one_le_sqrt.mpr hx
  have sy := Real.one_le_sqrt.mpr hy
  have hc : C ≤ B*K*√(x+y) := by
    rw [g.angular]
    exact mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_right pl.le sy).trans ((le_of_eq g.disc.symm).trans up))
        (by positivity)
  have hu : K ≤ 2*B*U*√(x+y) := by
    apply lo.trans
    rw [g.disc,show 2*B*U = B*(2*U) by ring,g.radial]
    have hy' : √y ≤ √(x+y) := Real.sqrt_le_sqrt (by linarith)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hy'.trans (le_mul_of_one_le_left (by positivity) sx)) pl.le) pb.le).trans_eq (by ring)
  have hu' : 1/U ≤ 2*B*√(x+y)/K := by
    rw [div_le_div_iff₀ pu pk]; linarith only [hu]
  have hc' : C/K^2 ≤ B*√(x+y)/K := by
    rw [div_le_div_iff₀ (by positivity) pk]
    linarith only [mul_le_mul_of_nonneg_right hc pk.le]
  exact (add_le_add hu' hc').trans_eq (by ring)


/-- A pairwise bound before summing the endpoint singularities. -/
theorem endpoint_pair (hx : 0 < x) (hy : 0 < y) :
    2 / (x*y)^(1/4:ℝ) ≤ 1/√x + 1/√y := by
  have he : ((x*y)^(1/4:ℝ))^2 = √x*√y := by
    rw [← Real.rpow_mul_natCast (by positivity),← Real.sqrt_mul hx.le,Real.sqrt_eq_rpow]
    norm_num
  have hp : 0 < (x*y)^(1/4:ℝ) := by positivity
  have hf : 2 * (x*y)^(1/4:ℝ) ≤ √x + √y := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [mul_pow,he]
    nlinarith only [sq_nonneg (√x - √y)]
  rw [div_add_div _ _ (by positivity) (by positivity),← he]
  rw [div_le_div_iff₀ hp (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hf hp.le]

theorem endpoint_telescoping (n : ℕ) :
    1/√(n+1:ℝ) ≤ 2*(√(n+1:ℝ) - √(n:ℝ)) := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity),
    Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n),sq_nonneg (√(n+1:ℝ) - √(n:ℝ))]

open Finset
theorem root_sum (n : ℕ) :
    ∑ i ∈ range n, 1/√(i+1:ℝ) ≤ 2*√(n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [ih,endpoint_telescoping n]

/-- For integer T = n+1 this is the endpoint estimate in the final
coefficient summation in §6. The case T=1 gives an empty sum. -/
theorem endpoint_sum (n : ℕ) :
    ∑ i ∈ range n, 1 / (((i:ℝ)+1)*(n-(i:ℝ)))^(1/4:ℝ) ≤ 2*√((n:ℝ)+1) := by
  have h : ∑ i ∈ range n, 2 / (((i:ℝ)+1)*(n-(i:ℝ)))^(1/4:ℝ) ≤
      ∑ i ∈ range n, (1/√(i+1:ℝ) + 1/√(((n-1-i : ℕ):ℝ)+1)) := by
    apply sum_le_sum
    intro i hi
    have ht := mem_range.mp hi
    have he : ((n-1-i : ℕ):ℝ)+1 = n-(i:ℝ) := by
      rw [Nat.cast_sub (by omega : i ≤ n-1),Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast
      ring
    rw [he]
    exact endpoint_pair (by positivity) (sub_pos.mpr (by exact_mod_cast ht))
  have hr := Finset.sum_range_reflect (fun i : ℕ => 1/√(i+1:ℝ)) n
  have hrev : ∑ i ∈ range n, 1/√(((n-1-i : ℕ):ℝ)+1) = ∑ i ∈ range n, 1/√(i+1:ℝ) := by
    simpa [Nat.sub_sub,add_comm] using hr
  rw [sum_add_distrib,hrev] at h
  have h₂ : ∀ z : ℝ, 2/z = 2 * (1/z) := by intro z; ring
  simp_rw [h₂] at h
  rw [← mul_sum] at h
  linarith only [h, root_sum n, Real.sqrt_le_sqrt (show (n:ℝ) ≤ n+1 by linarith)]

end QuadraticTwists.Saddle

