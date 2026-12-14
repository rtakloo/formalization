import QuadraticTwists.Rank

/-!
# Matching the residue coefficients in §21.1

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms
in a single weight*. The calculation holds for any two C³ test functions
with common parity. A standard Leibniz rule is stated explicitly. The
arithmetic coefficient limits (21.4)–(21.5) are a separate problem.
-/
noncomputable section
open Filter Topology MeasureTheory Real
open scoped ContDiff
namespace QuadraticTwists.Residue
open Rank

/-- Change of basis at p with shifts b,d, with both signs from z included. -/
theorem local_matrix (p b d u v x y : ℝ) (hp : 1 < p) :
    let s := -p/(p-1)
    let U := u - 2/p * (s*v)
    let X := x - 2/p * (s*y)
    U*X + (b+d)/p * (U*(s*y)+X*(s*v)) + (p+b^2+b*d+d^2)/p^2 * (s*v)*(s*y) =
    u*x + (2-b-d)/(p-1)*(u*y+x*v) +
      ((p+b^2+b*d+d^2-4*(b+d)+4)/(p-1)^2)*v*y := by
  dsimp
  have hp' : p ≠ 0 := by linarith
  let s := -p/(p-1)
  have h (t v : ℝ) : t/p*(s*v) = -(t*v)/(p-1) := by
    unfold s
    field_simp [hp',show p-1 ≠ 0 by linarith]
    ring
  have h' (t v y : ℝ) : t/p^2*(s*v)*(s*y) = (t*v*y)/(p-1)^2 := by
    unfold s
    field_simp [hp',show p-1 ≠ 0 by linarith]
    ring
  rw [h',h,h,mul_add ((b+d)/p)]
  rw [mul_left_comm ((b+d)/p) _ (s*y), mul_left_comm ((b+d)/p) _ (s*v), h, h]
  generalize hm : p-1 = m
  ring

theorem diagonal_remainder (p b d : ℝ) (hp : 1 < p) :
    (p+b^2+b*d+d^2-4*(b+d)+4)/(p-1)^2 =
      1/(p-1) + ((1-b)+(1-d)+(1-b)^2+(1-b)*(1-d)+(1-d)^2)/(p-1)^2 := by
  field_simp [show p-1 ≠ 0 by linarith]
  ring

theorem local_first (p b u v : ℝ) (hp : 1 < p) :
    (u - 2/p * (-p/(p-1)*v)) + b/p * (-p/(p-1)*v) =
    u + (1/(p-1)+(1-b)/(p-1))*v := by
  field_simp [show p ≠ 0 by linarith, show p-1 ≠ 0 by linarith]
  ring



/-- C¹ data. -/
structure C1 (f g : ℝ → ℝ) : Prop where
  deriv : ∀ x, HasDerivAt f (g x) x
  cont : Continuous g

theorem C1.continuous {f g : ℝ → ℝ} (h : C1 f g) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h.deriv x).continuousAt

/-- The ordinary differentiation rule with a variable lower limit. This
is independent of the convolution and of all the moment hypotheses. -/
def Leibniz : Prop :=
  ∀ (F d : ℝ → ℝ → ℝ) (l l' : ℝ → ℝ) (b : ℝ),
    Continuous F.uncurry → Continuous d.uncurry →
    (∀ x y, HasDerivAt (fun t => F t y) (d x y) x) →
    (∀ x, HasDerivAt l (l' x) x) → ∀ x,
    HasDerivAt (fun t => ∫ y in l t..b, F t y)
      ((∫ y in l x..b, d x y) - l' x * F x (l x)) x

def D (f g : ℝ → ℝ) (u v : ℝ) := ∫ y in u..1, f (y-u)*g (y-v)
def dot (f g : ℝ → ℝ) := ∫ y in (0:ℝ)..1, f y * g y

def dx (H : ℝ → ℝ → ℝ) (u v : ℝ) := - deriv (fun z => H z v) u
def dy (H : ℝ → ℝ → ℝ) (u v : ℝ) := - deriv (H u) v

variable {f f' g g' : ℝ → ℝ}

theorem dxD (rule : Leibniz) (hf : C1 f f') (hg : Continuous g) :
    dx (D f g) = fun u v => f 0 * g (u-v) + D f' g u v := by
  funext u v
  have fc := hf.continuous
  have fc' := hf.cont
  have h := rule (fun t y => f (y-t)*g (y-v)) (fun t y => -(f' (y-t)*g (y-v)))
    (fun x => x) (fun _ => 1) 1 (by unfold Function.uncurry; fun_prop)
    (by unfold Function.uncurry; fun_prop) (by
      intro x y
      simpa using (((hf.deriv (y-x)).comp x ((hasDerivAt_id' x).const_sub y)).mul_const (g (y-v))))
    (fun x => hasDerivAt_id x) u
  unfold dx D
  rw [h.deriv]
  simp [intervalIntegral.integral_neg]

theorem dyD (rule : Leibniz) (hf : Continuous f) (hg : C1 g g') :
    dy (D f g) = D f g' := by
  funext u v
  have gc := hg.continuous
  have gc' := hg.cont
  have h := rule (fun t y => f (y-u)*g (y-t)) (fun t y => -(f (y-u)*g' (y-t)))
    (fun _ => u) (fun _ => 0) 1 (by unfold Function.uncurry; fun_prop)
    (by unfold Function.uncurry; fun_prop) (by
      intro x y
      simpa using (((hg.deriv (y-x)).comp x ((hasDerivAt_id' x).const_sub y)).const_mul (f (y-u))))
    (fun x => hasDerivAt_const x u) v
  unfold dy D
  rw [h.deriv]
  simp [intervalIntegral.integral_neg]

theorem at_zero (f g : ℝ → ℝ) : D f g 0 0 = dot f g := by simp [D,dot]

theorem dxxD (rule : Leibniz) {f'' : ℝ → ℝ} (hf : C1 f f') (hf' : C1 f' f'')
    (hg : C1 g g') : dx (dx (D f g)) 0 0 = f' 0*g 0 - f 0*g' 0 + dot f'' g := by
  have hh : HasDerivAt (fun x => f 0 * g (x-0)) (f 0 * g' 0) 0 := by
    simpa only [sub_zero] using (hg.deriv 0).const_mul (f 0)
  have dg : DifferentiableAt ℝ (fun x => D f' g x 0) 0 := by
    have hfc := hf'.continuous
    have hfc' := hf'.cont
    have hgc := hg.continuous
    exact (rule (fun t y => f' (y-t)*g (y-0)) (fun t y => -(f'' (y-t)*g (y-0)))
      (fun x => x) (fun _ => 1) 1 (by unfold Function.uncurry; fun_prop)
      (by unfold Function.uncurry; fun_prop) (by
        intro x y
        simpa using (((hf'.deriv (y-x)).comp x ((hasDerivAt_id' x).const_sub y)).mul_const (g (y-0))))
      (fun x => hasDerivAt_id x) 0).differentiableAt
  have he := (hh.add dg.hasDerivAt).deriv
  have hv := congrFun (congrFun (dxD rule hf' hg.continuous) 0) 0
  rw [dxD rule hf hg.continuous]
  unfold dx at hv ⊢
  rw [he]
  simp only [sub_zero,mul_one,at_zero] at hv ⊢
  linarith


theorem ibp (hf : C1 f f') (hg : C1 g g') :
    dot f' g + dot f g' = f 1*g 1 - f 0*g 0 := by
  unfold dot
  have hi := (hf.cont.mul hg.continuous).intervalIntegrable (μ := volume) 0 1
  have hj := (hf.continuous.mul hg.cont).intervalIntegrable (μ := volume) 0 1
  rw [← intervalIntegral.integral_add hi hj]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => (hf.deriv x).mul (hg.deriv x)) (hi.add hj)

structure Jet where
  v : ℝ → ℝ
  d : ℝ → ℝ
  e : ℝ → ℝ
  t : ℝ → ℝ
  hv : C1 v d
  hd : C1 d e
  he : C1 e t

/-- Only the values at zero forced by common parity are needed. -/
def Same (R S : Jet) :=
  (R.d 0 = 0 ∧ S.d 0 = 0 ∧ S.t 0 = 0) ∨
  (R.v 0 = 0 ∧ S.v 0 = 0 ∧ S.e 0 = 0)

def matchTerms (H : ℝ → ℝ → ℝ) (u h j v l k : ℝ) :=
  H 0 0 * (u*v) + (dx H 0 0 + dy H 0 0)*(u*l + h*v) +
  dx (dy H) 0 0 * (u*k + j*v) +
  (dx (dx H) 0 0 + 2 * dx (dy H) 0 0 + dy (dy H) 0 0) * (h*l) +
  (dx (dx (dy H)) 0 0 + dx (dy (dy H)) 0 0) * (h*k + j*l) +
  dx (dx (dy (dy H))) 0 0 * (j*k)

variable (R S : Jet)

theorem match_eq (rule : Leibniz) (hp : Same R S) (u h j v l k : ℝ) :
    matchTerms (D R.v S.v) u h j v l k =
    dot R.v S.v * (u*v) + R.v 1*S.v 1*(u*l+h*v) +
    dot R.d S.d * (u*k+j*v) + (R.d 1*S.v 1 + R.v 1*S.d 1)*(h*l) +
      R.d 1*S.d 1*(h*k+j*l) + dot R.e S.e*(j*k) := by
  unfold matchTerms
  rw [dyD rule R.hv.continuous S.hv,dyD rule R.hv.continuous S.hd,
      dxxD rule R.hv R.hd S.hv,dxxD rule R.hv R.hd S.hd,dxxD rule R.hv R.hd S.he,
      dxD rule R.hv S.hv.continuous, dxD rule R.hv S.hd.continuous, dxD rule R.hv S.he.continuous]
  simp only [sub_zero,at_zero]
  have h₁ := ibp R.hv S.hv
  have h₂ := ibp R.hv S.hd
  have h₃ := ibp R.hd S.hv
  have h₄ := ibp R.hd S.hd
  rw [show dot R.d S.v = R.v 1*S.v 1 - R.v 0*S.v 0 - dot R.v S.d by linarith only [h₁],
      show dot R.e S.v = R.d 1*S.v 1 - R.d 0*S.v 0 - dot R.d S.d by linarith only [h₃],
      show dot R.v S.e = R.v 1*S.d 1 - R.v 0*S.d 0 - dot R.d S.d by linarith only [h₂],
      show dot R.e S.d = R.d 1*S.d 1 - R.d 0*S.d 0 - dot R.d S.e by linarith only [h₄]]
  rcases hp with ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> rw [a,b,c] <;> ring


/-- The integrand of the excess covariance after expansion. -/
theorem expand (u j v k : ℝ) :
    (∫ y in (0:ℝ)..1, (u*R.v y - j*R.e y) * (v*S.v y - k*S.e y)) =
      (u*v)*dot R.v S.v - (j*v)*dot R.e S.v -
      (u*k)*dot R.v S.e + (j*k)*dot R.e S.e := by
  have i (u : ℝ) {f g : ℝ → ℝ} (h : Continuous f) (h' : Continuous g) :
      IntervalIntegrable (fun y => u*(f y*g y)) volume 0 1 :=
    (continuous_const.mul (h.mul h')).intervalIntegrable _ _
  have h₁ := i (u*v) R.hv.continuous S.hv.continuous
  have h₂ := i (j*v) R.he.continuous S.hv.continuous
  have h₃ := i (u*k) R.hv.continuous S.he.continuous
  have h₄ := i (j*k) R.he.continuous S.he.continuous
  have he (y : ℝ) : (u*R.v y - j*R.e y) * (v*S.v y - k*S.e y) =
      (u*v)*(R.v y*S.v y) - (j*v)*(R.e y*S.v y) -
      (u*k)*(R.v y*S.e y) + (j*k)*(R.e y*S.e y) := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_add ((h₁.sub h₂).sub h₃) h₄,
    intervalIntegral.integral_sub (h₁.sub h₂) h₃, intervalIntegral.integral_sub h₁ h₂]
  simp only [dot,intervalIntegral.integral_const_mul]

def weight (a : ℝ) (g : ℝ → ℝ) (x : ℝ) := R.v 1*J a g x + R.d 1*J a (J a g) x
def source (a : ℝ) (g : ℝ → ℝ) (x : ℝ) := R.v 1*g x + R.d 1*J a g x
def profile (a : ℝ) (g : ℝ → ℝ) (x y : ℝ) :=
  g x*R.v y - J a (J a g) x*R.e y


variable {a : ℝ}

theorem w_deriv (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt (weight R a f) (-source R a f x) x := by
  have hj := (j_smooth hf a).continuous
  convert ((j_deriv hf.continuous a x).const_mul (R.v 1)).add
    ((j_deriv hj a x).const_mul (R.d 1)) using 1
  unfold source
  ring

theorem w_cont (a : ℝ) (hf : ContDiff ℝ ∞ f) : Continuous (weight R a f) :=
  continuous_iff_continuousAt.mpr fun x => (w_deriv R hf x).continuousAt

theorem src_cont (a : ℝ) (hf : ContDiff ℝ ∞ f) : Continuous (source R a f) :=
  (continuous_const.mul hf.continuous).add (continuous_const.mul (j_smooth hf a).continuous)

theorem prof_cont (a : ℝ) (hf : ContDiff ℝ ∞ f) : Continuous (profile R a f).uncurry :=
  ((hf.continuous.comp continuous_fst).mul (R.hv.continuous.comp continuous_snd)).sub
    (((j_smooth (j_smooth hf a) a).continuous.comp continuous_fst).mul
      (R.he.continuous.comp continuous_snd))

theorem first (a : ℝ) (hf : ContDiff ℝ ∞ f) :
    (∫ x in (0:ℝ)..a, source R a f x) = weight R a f 0 := by
  have hd (x : ℝ) (_ : x ∈ Set.uIcc 0 a) :
      HasDerivAt (fun x => -weight R a f x) (source R a f x) x := by
    simpa only [neg_neg] using (w_deriv R hf x).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((src_cont R a hf).intervalIntegrable _ _)]
  simp [weight,J]

def boundary (a : ℝ) (f g : ℝ → ℝ) (x : ℝ) :=
  source R a f x * weight S a g x + weight R a f x * source S a g x

theorem match_pointwise (rule : Leibniz) (hp : Same R S) (a : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    matchTerms (D R.v S.v) (f x) (J a f x) (J a (J a f) x)
        (g x) (J a g x) (J a (J a g) x) =
    boundary R S a f g x + (∫ y in (0:ℝ)..1, profile R a f x y * profile S a g x y) := by
  unfold boundary source weight profile
  rw [match_eq R S rule hp,expand]
  have h₁ := ibp R.hv S.hd
  have h₂ := ibp R.hd S.hv
  rw [show dot R.v S.e = R.v 1*S.d 1 - R.v 0*S.d 0 - dot R.d S.d by linarith only [h₁],
      show dot R.e S.v = R.d 1*S.v 1 - R.d 0*S.v 0 - dot R.d S.d by linarith only [h₂]]
  rcases hp with ⟨u,v,_⟩ | ⟨u,v,_⟩ <;> rw [u,v] <;> ring

/-- The last step of Proposition 21.2, from the matched coefficients in
(21.5) to the full mixed profile moment. -/
theorem mixed (rule : Leibniz) (hp : Same R S) (a : ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (∫ x in (0:ℝ)..a, matchTerms (D R.v S.v) (f x) (J a f x) (J a (J a f) x)
        (g x) (J a g x) (J a (J a g) x)) =
    weight R a f 0 * weight S a g 0 + Rank.inner a (profile R a f) (profile S a g) := by
  have hd (x : ℝ) (_ : x ∈ Set.uIcc 0 a) :
      HasDerivAt (fun x => -(weight R a f x * weight S a g x)) (boundary R S a f g x) x := by
    convert ((w_deriv R hf x).mul (w_deriv S hg x)).neg using 1
    unfold boundary
    ring
  have hi : Continuous (boundary R S a f g) :=
    ((src_cont R a hf).mul (w_cont S a hg)).add ((w_cont R a hf).mul (src_cont S a hg))
  have he := Rank.cross_cont (prof_cont R a hf) (prof_cont S a hg)
  have hu := hi.intervalIntegrable (μ := volume) 0 a
  simp_rw [match_pointwise R S rule hp]
  rw [intervalIntegral.integral_add hu (he.intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hu]
  simp [show weight R a f a = 0 by simp [weight,J],Rank.inner]

end QuadraticTwists.Residue

namespace QuadraticTwists.Residue
open Rank Rank.Twists Arithmetic Arithmetic.Instance

/-- Coefficients in the symmetric bidegree (2,2) basis. -/
structure Bi where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

def Bi.eval (B : Bi) (s t : ℝ) :=
  B.a + B.b*(s+t) + B.c*(s^2+t^2) + B.d*(s*t) + B.e*(s^2*t+s*t^2) + B.f*(s^2*t^2)

def product (u h j v l k : ℝ) : Bi :=
  ⟨u*v,u*l+h*v,h*l,u*k+j*v+2*h*l,h*k+j*l,j*k⟩

theorem polynomial (u h j v l k s t : ℝ) :
    (product u h j v l k).eval s t =
      (u+(s+t)*h+s*t*j)*(v+(s+t)*l+s*t*k) := by
  unfold Bi.eval product
  dsimp
  ring

/-- On each monomial s^i t^j the residue pairing takes the value
(-∂u)^i(-∂v)^j H(0,0). -/
def Bi.pair (B : Bi) (H : ℝ → ℝ → ℝ) :=
  B.a * H 0 0 + B.b * (dx H 0 0 + dy H 0 0) + B.c * (dx (dx H) 0 0 + dy (dy H) 0 0)
    + B.d * dx (dy H) 0 0 + B.e * (dx (dx (dy H)) 0 0 + dx (dy (dy H)) 0 0)
    + B.f * dx (dx (dy (dy H))) 0 0

theorem pairing (u h j v l k : ℝ) (H : ℝ → ℝ → ℝ) :
    (product u h j v l k).pair H = matchTerms H u h j v l k := by
  unfold Bi.pair product matchTerms
  dsimp
  ring

theorem powerC (j : ℕ) (c : ℝ) :
    C1 (fun x : ℝ => c*x^j) (fun x => c*j*x^(j-1)) := by
  refine ⟨?_,by fun_prop⟩
  intro x
  convert (((hasDerivAt_id' x).pow j).const_mul c) using 1
  ring

def mono (j : ℕ) : Jet where
  v x := x^j
  d x := j * x^(j-1)
  e x := j * ((j-1:ℕ):ℝ) * x^(j-2)
  t x := j * ((j-1:ℕ):ℝ) * ((j-2:ℕ):ℝ) * x^(j-3)
  hv := by simpa only [one_mul] using powerC j 1
  hd := by simpa only [Nat.sub_sub] using powerC (j-1) j
  he := by simpa only [Nat.sub_sub] using powerC (j-2) ((j:ℝ) * ((j-1:ℕ):ℝ))

theorem parity {n i j : ℕ} (hi : i ∈ indices n) (hj : j ∈ indices n) :
    Same (mono i) (mono j) := by
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  by_cases he : n%2=0
  · have e (k : ℕ) (hk : k % 2 = 0) : (mono k).d 0 = 0 := by
      by_cases h : k = 0
      · simp [mono,h]
      simp [mono,zero_pow (show k-1 ≠ 0 by omega)]
    refine Or.inl ⟨e _ (by omega),e _ (by omega),?_⟩
    by_cases h : j ≤ 2
    · interval_cases j <;> simp [mono]
    simp [mono,zero_pow (show j-3 ≠ 0 by omega)]
  · right
    refine ⟨zero_pow (by omega),zero_pow (by omega),?_⟩
    by_cases h : j = 1
    · simp [mono,h]
    simp [mono,zero_pow (show j-2 ≠ 0 by omega)]

variable (X : ℕ → Arithmetic.Instance) (μ : ∀ k, Law (X k).F.d)

def action (a : ℝ) (j i : ℕ) (g f : ℝ → ℝ) :=
  ∫ x in (0:ℝ)..a, (product (g x) (J a g x) (J a (J a g) x)
    (f x) (J a f x) (J a (J a f) x)).pair (D (mono j).v (mono i).v)

theorem identify (rule : Leibniz) {n i j : ℕ} (hi : i ∈ indices n) (hj : j ∈ indices n)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a : ℝ) :
    action a i j f g =
      (J a f 0 + i * J a (J a f) 0) * (J a g 0 + j * J a (J a g) 0) +
       Rank.inner a (Form a f i) (Form a g j) := by
  simp only [action,pairing]
  rw [mixed (mono i) (mono j) rule (parity hi hj) a hf hg]
  simp [weight,mono]
  rfl

/-- Remaining analytic input after calculating the local matrix. Each
limit here still needs the trace estimates and coefficient limits. -/
structure CoefficientLimits (n : ℕ) (a : ℝ) (b : ℕ → ℝ)
    (M : (ℝ → ℝ) → (family X μ).Stat) : Prop where
  first : ∀ j ∈ indices n, ∀ g, Test a g →
    Tendsto ((family X μ).mean (statistic X μ M j g)) atTop
      (𝓝 (∫ x in (0:ℝ)..a, g x + j * J a g x))
  second : ∀ j ∈ indices n, ∀ g, Test a g → ∀ i ∈ indices n, ∀ f, Test a f →
    Tendsto (Mix (family X μ) (statistic X μ M j g) (statistic X μ M i f)) atTop
      (𝓝 (action a j i g f))
  typical : ∀ g, Test a g → ∃ C : ℕ → ℝ,
    Tendsto (fun k => b k * C k) atTop (𝓝 0) ∧
    Tendsto ((family X μ).mass (fun k => {i | C k < |M g k i|})) atTop (𝓝 0)

theorem estimates (rule : Leibniz) {n : ℕ} {a : ℝ} {b : ℕ → ℝ}
    {M : (ℝ → ℝ) → (family X μ).Stat} (h : CoefficientLimits X μ n a b M) :
    Estimates X μ n a b M := by
  refine ⟨?_,?_,h.typical⟩
  · intro j hj g hg
    have he := first (mono j) a hg.1
    simp only [source,weight,mono,one_pow,mul_one,one_mul] at he
    rw [← he]
    exact h.first j hj g hg
  · intro j hj g hg i hi f hf
    rw [← identify rule hj hi hg.1 hf.1 a]
    exact h.second j hj g hg i hi f hf

end QuadraticTwists.Residue

namespace QuadraticTwists.Residue
open Rank Rank.Twists Arithmetic Arithmetic.Instance

def length (δ : ℝ) := (1-2*δ)/(3*(1+δ))

/-- The threshold and length in Theorem 21.1. The conductor, growth and
root-number conditions of the paper are used to establish CoefficientLimits.
The implication itself works on any sequence admitting those limits. -/
theorem conditional_rank (X : ℕ → Arithmetic.Instance) (μ : ∀ k, Law (X k).F.d)
    (L : Legendre) (rule : Leibniz) (n : ℕ) (b : ℕ → ℝ) {δ : ℝ}
    (hd : 0 ≤ δ) (hd' : δ < 1/2)
    (h : ∀ a : ℝ, 0 < a → a < length δ →
      ∃ M, CoefficientLimits X μ n a (fun k => (X k).scale (b k)) M) :
    L.S n (length δ) / (1+L.S n (length δ)) ≤
      liminf ((family X μ).mass (event X μ n (fun k => (X k).scale (b k)))) atTop ∧
    limsup ((family X μ).mass (tail X μ n)) atTop ≤ 1/(1+L.S n (length δ)) := by
  have ha : 0 < length δ := div_pos (by linarith) (by positivity)
  refine density_tail X μ L ha _ ?_ ?_
  · refine Eventually.of_forall fun k => ?_
    have hK : 1 ≤ ((X k).F.halfWeight : ℝ) := by
      exact_mod_cast (X k).F.weight_pos
    have hl := Real.log_pos (show 1 < 2 * ((X k).F.halfWeight : ℝ) by linarith)
    exact mul_pos (Real.rpow_pos_of_pos hl _) (Real.exp_pos _)
  · intro a hp hlt
    obtain ⟨M,he⟩ := h a hp hlt
    exact ⟨M,estimates X μ rule he⟩

end QuadraticTwists.Residue
