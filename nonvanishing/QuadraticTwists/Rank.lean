import QuadraticTwists.Derivative

/-!
# Optimizing over derivative orders, §21.2 of R. Takloo-Bighash

The kernels associated to finitely many monomial tests generate every
smooth parity profile. Legendre orthogonality then gives the optimized
proportion, assuming the unoptimized mixed moments and the estimate on
the complement of the detection event. We work with normalized measures.
-/
noncomputable section
open Filter Topology MeasureTheory Real
open scoped ContDiff
namespace QuadraticTwists.Rank
open Moments

abbrev Kernel := ℝ → ℝ → ℝ

def indices (n : ℕ) := (Finset.range (n+1)).filter (fun j => j % 2 = n % 2)

def J (a : ℝ) (g : ℝ → ℝ) (x : ℝ) := ∫ y in x..a, g y

theorem j_deriv {g : ℝ → ℝ} (hg : Continuous g) (a x : ℝ) :
    HasDerivAt (J a g) (-g x) x :=
  intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable _ _)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

theorem j_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (a : ℝ) :
    ContDiff ℝ ∞ (J a g) := by
  apply contDiff_infty_iff_deriv.mpr
  exact ⟨fun x => (j_deriv hg.continuous a x).differentiableAt, by
    rw [show deriv (J a g) = fun x => -g x by
      exact funext fun x => (j_deriv hg.continuous a x).deriv]
    exact hg.neg⟩

theorem j_zero {a c : ℝ} (hc : c ≤ a) {g : ℝ → ℝ} (h : ∀ x, c ≤ x → g x = 0)
    (x : ℝ) (hx : c ≤ x) : J a g x = 0 := by
  unfold J
  apply intervalIntegral.integral_zero_ae
  exact Eventually.of_forall fun t ht => h t ((le_min hx hc).trans ht.1.le)

def Form (a : ℝ) (g : ℝ → ℝ) (j : ℕ) : Kernel := fun x y =>
  g x * y^j - J a (J a g) x * ((j:ℝ) * ((j-1:ℕ):ℝ) * y^(j-2))

def Mean (a : ℝ) (F : Kernel) := ∫ x in (0:ℝ)..a, F x (1+x)
def inner (a : ℝ) (F G : Kernel) := ∫ x in (0:ℝ)..a, ∫ y in (0:ℝ)..1, F x y * G x y

/-- The boundary evaluation in §21.2, on one monomial. -/
theorem boundary (a : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (j : ℕ) :
    Mean a (Form a g j) = J a g 0 + j * J a (J a g) 0 := by
  let v := J a g
  let w := J a v
  have hv : Continuous v := (j_smooth hg a).continuous
  have hw : Continuous w := (j_smooth (j_smooth hg a) a).continuous
  let B := fun x : ℝ => -v x * (1+x)^j - w x * ((j:ℝ) * (1+x)^(j-1))
  have hd (x : ℝ) (_ : x ∈ Set.uIcc 0 a) :
      HasDerivAt B (Form a g j x (1+x)) x := by
    have hx := (hasDerivAt_id' x).const_add 1
    have h := ((j_deriv hg.continuous a x).neg.mul (hx.pow j)).sub
      ((j_deriv hv a x).mul ((hx.pow (j-1)).const_mul (j:ℝ)))
    convert h using 1
    unfold Form v
    rw [Nat.sub_sub]
    ring
  have hi : Continuous (fun x => Form a g j x (1+x)) := by
    have hg' := hg.continuous
    change Continuous fun x : ℝ => g x * (1+x)^j - w x * ((j:ℝ) * ((j-1:ℕ):ℝ) * (1+x)^(j-2))
    fun_prop
  unfold Mean
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.intervalIntegrable _ _)]
  simp [B,w,v,J]
  ring

variable {n j : ℕ} {a b : ℝ}

def Test (a : ℝ) (g : ℝ → ℝ) := ContDiff ℝ ∞ g ∧ ∃ c, c < a ∧ ∀ x, c ≤ x → g x = 0

inductive Reach (n : ℕ) (a : ℝ) : Kernel → Prop
| zero : Reach n a (fun _ _ => 0)
| term {j : ℕ} (hj : j ∈ indices n) {g} (hg : Test a g) : Reach n a (Form a g j)
| add {F G} (h : Reach n a F) (k : Reach n a G) : Reach n a (fun x y => F x y + G x y)

/-- Descending elimination of the term containing the second derivative in y. -/
theorem triangular (hj : j ∈ indices n) {g : ℝ → ℝ} (hg : Test a g) :
    Reach n a (fun x y => g x * y^j) := by
  induction j using Nat.strong_induction_on generalizing g with
  | h j ih =>
    have ht := Reach.term hj hg
    by_cases h : j < 2
    · unfold Form at ht
      interval_cases j <;> simpa using ht
    have hm : j - 2 ∈ indices n := by
      simp only [indices,Finset.mem_filter,Finset.mem_range] at hj ⊢
      omega
    let G := fun x => J a (J a g) x * ((j:ℝ) * ((j-1:ℕ):ℝ))
    have hG : Test a G := by
      obtain ⟨hg',c,hc,hg0⟩ := hg
      refine ⟨(j_smooth (j_smooth hg' a) a).mul contDiff_const,c,hc,fun x hx => ?_⟩
      unfold G
      rw [j_zero hc.le (j_zero hc.le hg0) x hx, zero_mul]
    have he := ht.add (ih (j-2) (by omega) hm hG)
    convert he using 1
    funext x y
    unfold Form G
    ring

theorem reachable_sum {I : Finset ℕ} {F : ℕ → Kernel}
    (h : ∀ i ∈ I, Reach n a (F i)) :
    Reach n a (fun x y => ∑ i ∈ I, F i x y) := by
  induction I using Finset.induction_on with
  | empty => simpa using Reach.zero (n := n) (a := a)
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))


/-- Classical input, restricted to degrees of the same parity. Here P j
denotes the Legendre polynomial with P j 1 = 1. Only smoothness, the
monomial expansion and standard orthogonality on a half-interval enter. -/
structure Legendre where
  P : ℕ → ℝ → ℝ
  smooth : ∀ j, ContDiff ℝ ∞ (P j)
  span : ∀ n, ∀ j ∈ indices n, ∃ u : ℕ → ℝ, ∀ y, P j y = ∑ i ∈ indices n, u i * y^i
  orthogonal : ∀ n, ∀ i ∈ indices n, ∀ j ∈ indices n,
    (∫ y in (0:ℝ)..1, P i y * P j y) = if i = j then 1/(2*(j:ℝ)+1) else 0

namespace Legendre
variable (L : Legendre)

def K (n : ℕ) (x y : ℝ) :=
  ∑ j ∈ indices n, ((2*(j:ℝ)+1)*L.P j (1+x)) * L.P j y

def D (n : ℕ) (x : ℝ) := ∑ j ∈ indices n, (2*(j:ℝ)+1) * (L.P j (1+x))^2
def S (n : ℕ) (a : ℝ) := ∫ x in (0:ℝ)..a, L.D n x

theorem D_cont (n : ℕ) : Continuous (L.D n) := by
  apply continuous_finset_sum
  intro i _
  exact continuous_const.mul (((L.smooth i).continuous.comp (continuous_const.add continuous_id)).pow _)

theorem D_nonneg (n : ℕ) (x : ℝ) : 0 ≤ L.D n x :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem S_cont (n : ℕ) : Continuous (L.S n) := by
  exact continuous_iff_continuousAt.mpr fun a =>
    (intervalIntegral.integral_hasDerivAt_right ((L.D_cont n).intervalIntegrable 0 a)
      (L.D_cont n).stronglyMeasurable.stronglyMeasurableAtFilter
      (L.D_cont n).continuousAt).continuousAt

theorem S_nonneg (n : ℕ) (ha : 0 ≤ a) : 0 ≤ L.S n a :=
  intervalIntegral.integral_nonneg_of_forall ha (L.D_nonneg n)

theorem diagonal (n : ℕ) (x : ℝ) : L.K n x (1+x) = L.D n x := by
  unfold K D
  exact Finset.sum_congr rfl fun i _ => by ring

theorem K_cont (n : ℕ) (x : ℝ) : Continuous (L.K n x) := by
  apply continuous_finset_sum
  intro j _
  exact continuous_const.mul (L.smooth j).continuous

theorem reproduce (hj : j ∈ indices n) (x : ℝ) :
    (∫ y in (0:ℝ)..1, L.K n x y * L.P j y) = L.P j (1+x) := by
  have hi (i : ℕ) (_ : i ∈ indices n) : IntervalIntegrable
      (fun y => ((2*(i:ℝ)+1)*L.P i (1+x)) * L.P i y * L.P j y) volume 0 1 :=
    ((continuous_const.mul (L.smooth i).continuous).mul (L.smooth j).continuous).intervalIntegrable 0 1
  simp only [K,Finset.sum_mul]
  rw [intervalIntegral.integral_finset_sum hi,Finset.sum_eq_single_of_mem j hj]
  · simp_rw [mul_assoc,intervalIntegral.integral_const_mul,L.orthogonal n j hj j hj]
    field_simp
  · intro i h hi'
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul, L.orthogonal n i h j hj, if_neg hi']
    ring

theorem K_norm (n : ℕ) (x : ℝ) :
    (∫ y in (0:ℝ)..1, L.K n x y * L.K n x y) = L.D n x := by
  have hi (i : ℕ) (_ : i ∈ indices n) : IntervalIntegrable
      (fun y => ((2*(i:ℝ)+1)*L.P i (1+x)) * L.P i y * L.K n x y) volume 0 1 :=
    ((continuous_const.mul (L.smooth i).continuous).mul (L.K_cont n x)).intervalIntegrable 0 1
  conv_lhs => arg 1; ext y; lhs; unfold K
  simp only [Finset.sum_mul]
  rw [intervalIntegral.integral_finset_sum hi]
  apply Finset.sum_congr rfl
  intro i h
  simp_rw [mul_assoc, mul_comm (L.P i _) (L.K n x _), intervalIntegral.integral_const_mul,
    L.reproduce h]
  ring

def cut (a b x : ℝ) := smoothTransition ((a+b-2*x)/(a-b))

theorem cut_smooth (a b : ℝ) : ContDiff ℝ ∞ (cut a b) :=
  smoothTransition.contDiff.comp
    (f := fun x => (a+b-2*x)/(a-b)) ((contDiff_const.sub (contDiff_const.mul contDiff_id)).div_const _)

theorem cut_left (h : b < a) {x : ℝ} (hx : x ≤ b) : cut a b x = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith)).mpr (by linarith))

theorem cut_right (h : b < a) {x : ℝ} (hx : (a+b)/2 ≤ x) : cut a b x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem realize (n : ℕ) (h : b < a) : Reach n a (fun x y => cut a b x * L.K n x y) := by
  simp only [K,Finset.mul_sum]
  apply reachable_sum (F := fun j x y => cut a b x * ((2*(j:ℝ)+1)*L.P j (1+x) * L.P j y))
  intro j hj
  obtain ⟨u,hu⟩ := L.span n j hj
  conv => arg 3; ext x y; rhs; rhs; rw [hu]
  simp only [Finset.mul_sum]
  apply reachable_sum (F := fun i x y => cut a b x * ((2*(j:ℝ)+1)*L.P j (1+x) * (u i * y^i)))
  intro i hi
  let g := fun x => cut a b x * ((2*(j:ℝ)+1)*L.P j (1+x) * u i)
  have hg : Test a g := by
    refine ⟨(cut_smooth _ _).mul ((contDiff_const.mul
      ((L.smooth j).comp (f := fun x : ℝ => 1+x) (contDiff_const.add contDiff_id))).mul
        contDiff_const),(a+b)/2,by linarith,fun x hx => ?_⟩
    unfold g
    rw [cut_right h hx,zero_mul]
  convert triangular hi hg using 1
  funext x y
  unfold g
  ring


theorem optimized (n : ℕ) (hb : 0 < b) (h : b < a) :
    ∃ F, Reach n a F ∧ L.S n b ≤ Mean a F ∧ inner a F F ≤ Mean a F := by
  refine ⟨_,L.realize n h,?_⟩
  have ha := hb.trans h
  have hi := (cut_smooth a b).continuous.mul (L.D_cont n)
  have he := ((cut_smooth a b).continuous.pow 2).mul (L.D_cont n)
  have ei (x : ℝ) :
      (∫ y in (0:ℝ)..1, cut a b x * L.K n x y * (cut a b x * L.K n x y)) =
        cut a b x ^ 2 * L.D n x := by
    rw [← L.K_norm n x, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp
    ring
  simp only [Mean,inner,diagonal,ei]
  constructor
  · rw [← intervalIntegral.integral_add_adjacent_intervals
         (hi.intervalIntegrable 0 b) (hi.intervalIntegrable b a)]
    have eq : L.S n b = ∫ x in (0:ℝ)..b, cut a b x * L.D n x := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hb.le]
      intro x hx
      simp [cut_left h hx.2]
    rw [eq]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall h.le
      (fun x => mul_nonneg (smoothTransition.nonneg _) (L.D_nonneg _ _)))
  · apply intervalIntegral.integral_mono_on ha.le (he.intervalIntegrable 0 a) (hi.intervalIntegrable 0 a)
    intro x _
    apply mul_le_mul_of_nonneg_right _ (L.D_nonneg n x)
    exact pow_le_of_le_one (smoothTransition.nonneg _) (smoothTransition.le_one _) (by decide)

end Legendre

theorem reach_cont {F : Kernel} (h : Reach n a F) : Continuous F.uncurry := by
  induction h with
  | zero => exact continuous_const
  | @term j _ g h =>
    have hg := h.1.continuous
    have hJ := (j_smooth (j_smooth h.1 a) a).continuous
    unfold Function.uncurry Form
    fun_prop
  | add _ _ hf hg => exact hf.add hg

def Cov (a : ℝ) (F G : Kernel) := Mean a F * Mean a G + inner a F G

theorem mean_add {F G : Kernel} (hf : Continuous F.uncurry) (hg : Continuous G.uncurry) :
    Mean a (fun x y => F x y + G x y) = Mean a F + Mean a G := by
  have ht : Continuous (fun x : ℝ => (x, 1+x)) := by fun_prop
  exact intervalIntegral.integral_add ((hf.comp ht).intervalIntegrable 0 a)
    ((hg.comp ht).intervalIntegrable 0 a)

theorem cross_cont {F G : Kernel} (hf : Continuous F.uncurry) (hg : Continuous G.uncurry) :
    Continuous (fun x => ∫ y in (0:ℝ)..1, F x y * G x y) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y => F x y * G x y) (hf.mul hg) _ _

theorem cov_add {F G H : Kernel} (hf : Continuous F.uncurry) (hg : Continuous G.uncurry)
    (hh : Continuous H.uncurry) :
    Cov a (fun x y => F x y + G x y) H = Cov a F H + Cov a G H := by
  have hi (x : ℝ) : (∫ y in (0:ℝ)..1, (F x y + G x y) * H x y) =
      (∫ y in (0:ℝ)..1, F x y * H x y) + ∫ y in (0:ℝ)..1, G x y * H x y := by
    simp only [add_mul]
    have hv : Continuous (fun y : ℝ => (x,y)) := by fun_prop
    exact intervalIntegral.integral_add (((hf.mul hh).comp hv).intervalIntegrable 0 1)
      (((hg.mul hh).comp hv).intervalIntegrable 0 1)
  simp only [Cov,mean_add hf hg,inner,hi]
  rw [intervalIntegral.integral_add ((cross_cont hf hh).intervalIntegrable 0 a)
    ((cross_cont hg hh).intervalIntegrable 0 a)]
  ring


variable {T : Family} {E : T.Event} {Y : ℕ → (ℝ → ℝ) → T.Stat}

def Mix (T : Family) (V W : T.Stat) := T.mean (fun k i => V k i * W k i)

/-- Manuscript-specific input. The quantities Y j g refer to the fixed
statistics corresponding to y^j in Proposition 21.2. We use the signed
failure estimate for each monomial before taking finite combinations. -/
structure Data (T : Family) (E : T.Event) (n : ℕ) (a : ℝ)
    (Y : ℕ → (ℝ → ℝ) → T.Stat) : Prop where
  first : ∀ j ∈ indices n, ∀ g, Test a g →
    Tendsto (T.mean (Y j g)) atTop (𝓝 (J a g 0 + j * J a (J a g) 0))
  fail : ∀ j ∈ indices n, ∀ g, Test a g →
    Tendsto (T.leakage E (Y j g)) atTop (𝓝 0)
  mixed : ∀ j ∈ indices n, ∀ g, Test a g → ∀ i ∈ indices n, ∀ f, Test a f →
    Tendsto (Mix T (Y j g) (Y i f)) atTop
      (𝓝 ((J a g 0 + j * J a (J a g) 0) * (J a f 0 + i * J a (J a f) 0) +
        inner a (Form a g j) (Form a f i)))

inductive Sum (n : ℕ) (a : ℝ) (T : Family) (Y : ℕ → (ℝ → ℝ) → T.Stat) :
    Kernel → T.Stat → Prop
| zero : Sum n a T Y (fun _ _ => 0) (fun _ _ => 0)
| term {j : ℕ} (hj : j ∈ indices n) {g} (hg : Test a g) : Sum n a T Y (Form a g j) (Y j g)
| add {F G V W} (h : Sum n a T Y F V) (k : Sum n a T Y G W) :
    Sum n a T Y (fun x y => F x y + G x y) (fun k i => V k i + W k i)

variable {F G : Kernel} {V W : T.Stat}

theorem make_sum (T : Family) (Y : ℕ → (ℝ → ℝ) → T.Stat) (hf : Reach n a F) :
    ∃ V, Sum n a T Y F V := by
  induction hf with
  | zero => exact ⟨_, Sum.zero⟩
  | term hj hg => exact ⟨_, Sum.term hj hg⟩
  | add _ _ hf hg =>
    obtain ⟨_,hv⟩ := hf
    obtain ⟨_,hw⟩ := hg
    exact ⟨_,hv.add hw⟩

theorem Sum.cont (hf : Sum n a T Y F V) : Continuous F.uncurry := by
  apply reach_cont (n := n) (a := a)
  induction hf with
  | zero => exact .zero
  | term hj hg => exact .term hj hg
  | add _ _ hf hg => exact hf.add hg

theorem Sum.first (d : Data T E n a Y) (hf : Sum n a T Y F V) :
    Tendsto (T.mean V) atTop (𝓝 (Mean a F)) ∧ Tendsto (T.leakage E V) atTop (𝓝 0) := by
  induction hf with
  | zero =>
    have hz : T.mean (fun _ _ => 0) = fun _ => 0 := by funext k; simp [Family.mean]
    simp [Mean,hz,Family.leakage]
  | @term j hj g hg =>
    rw [boundary a hg.1]
    exact ⟨d.first j hj g hg,d.fail j hj g hg⟩
  | @add F G V W hf hg ih ik =>
    have m : T.mean (fun k i => V k i + W k i) = fun k => T.mean V k + T.mean W k := by
      funext k
      simp [Family.mean,mul_add,Finset.sum_add_distrib]
    have l : T.leakage E (fun k i => V k i + W k i) =
        fun k => T.leakage E V k + T.leakage E W k := by
      funext k
      unfold Family.leakage Family.mean
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by dsimp; split <;> simp [mul_add]
    rw [mean_add hf.cont hg.cont,m,l]
    exact ⟨ih.1.add ik.1, by simpa using ih.2.add ik.2⟩

def Cross (T : Family) (a : ℝ) (F G : Kernel) (V W : T.Stat) :=
  Tendsto (Mix T V W) atTop (𝓝 (Cov a F G))

theorem Cross.symm (h : Cross T a F G V W) : Cross T a G F W V := by
  have he : Mix T W V = Mix T V W := by simp only [Mix,mul_comm]
  have hi : Cov a G F = Cov a F G := by simp only [Cov,inner,mul_comm]
  unfold Cross
  rw [he,hi]
  exact h

theorem cross_zero (G : Kernel) (W : T.Stat) : Cross T a (fun _ _ => 0) G (fun _ _ => 0) W := by
  have hz : T.mean (fun _ _ => 0) = fun _ => 0 := by funext k; simp [Family.mean]
  simp [Cross,Cov,inner,Mean,Mix,hz]

theorem cross_add {H : Kernel} {U : T.Stat} (hf : Sum n a T Y F V) (hg : Sum n a T Y G W)
    (hh : Sum n a T Y H U) (h : Cross T a F H V U) (k : Cross T a G H W U) :
    Cross T a (fun x y => F x y + G x y) H (fun k i => V k i + W k i) U := by
  have hm : Mix T (fun k i => V k i + W k i) U = fun k => Mix T V U k + Mix T W U k := by
    funext k
    simp [Mix,Family.mean,add_mul,mul_add,Finset.sum_add_distrib]
  unfold Cross at *
  rw [cov_add hf.cont hg.cont hh.cont,hm]
  exact h.add k

theorem Sum.cross (d : Data T E n a Y) (hf : Sum n a T Y F V) (hg : Sum n a T Y G W) :
    Cross T a F G V W := by
  induction hf with
  | zero => exact cross_zero _ _
  | add h k hi ki => exact cross_add h k hg hi ki
  | @term j hj g h =>
    induction hg with
    | zero => exact (cross_zero _ _).symm
    | @term i hi f hf' =>
      unfold Cross Cov
      rw [boundary a h.1, boundary a hf'.1]
      exact d.mixed j hj g h i hi f hf'
    | add p q hp hq => exact (cross_add p q (.term hj h) hp.symm hq.symm).symm

theorem to_bounds (d : Data T E n a Y) (hf : Reach n a F) :
    T.Bounds E (Mean a F) ((Mean a F)^2 + inner a F F) := by
  obtain ⟨V,h⟩ := make_sum T Y hf
  obtain ⟨hp,hk⟩ := h.first d
  refine ⟨V,T.second V,hp,hk,?_,Eventually.of_forall fun _ => le_rfl⟩
  simpa only [Cross,Cov,Mix,Family.second,sq] using h.cross d h


/-- At the endpoint we require only data for smooth tests of smaller
length. No convergence toward an optimized quotient is assumed. -/
theorem proportion (L : Legendre) {A : ℝ} (hA : 0 < A)
    (d : ∀ a : ℝ, 0 < a → a < A → ∃ Y, Data T E n a Y) :
    Lower (T.mass E) (L.S n A / (1 + L.S n A)) := by
  have hn := L.S_nonneg n hA.le
  have hs := (L.S_cont n).continuousAt.tendsto (x := A)
  apply lower_of_limit ((hs.div (hs.const_add 1) (by positivity)).mono_left
    (nhdsWithin_le_nhds : 𝓝[<] A ≤ 𝓝 A))
  filter_upwards [Ioo_mem_nhdsLT hA] with b hb
  let a := (A+b)/2
  obtain ⟨hb0,hbA⟩ := hb
  have ha : b < a := by unfold a; linarith
  obtain ⟨Y,hY⟩ := d a (hb0.trans ha) (by unfold a; linarith)
  obtain ⟨F,hf,hm,he⟩ := L.optimized n hb0 ha
  have hm0 := (L.S_nonneg n hb0.le).trans hm
  let m := Mean a F
  have hp : 0 < 1 + m := by change 0 ≤ m at hm0; positivity
  have hu : 0 < 1 + L.S n b := by linarith [L.S_nonneg n hb0.le]
  have hr : L.S n b / (1+L.S n b) ≤ 2 * (1/(1+m))*m - (1/(1+m))^2*(m^2+inner a F F) := by
    calc
      _ ≤ m / (1+m) := by
        rw [div_le_div_iff₀ hu hp]
        change L.S n b ≤ m at hm
        linarith
      _ = 2*(1/(1+m))*m - (1/(1+m))^2*(m^2+m) := by field_simp; ring
      _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left (add_le_add_left he _) (sq_nonneg _)) _
  exact fun p h => T.from_moments E (to_bounds hY hf) (1/(1+m)) p (h.trans_le hr)

theorem upper {A : ℝ} (L : Legendre) (hA : 0 < A)
    (d : ∀ a : ℝ, 0 < a → a < A → ∃ Y, Data T E n a Y)
    (ht : Tendsto T.total atTop (𝓝 1)) (R : T.Event)
    (hdis : ∀ᶠ k in atTop, ∀ i, i ∈ R k → i ∉ E k) :
    ∀ p, 1 / (1 + L.S n A) < p → ∀ᶠ k in atTop, T.mass R k < p := by
  intro p hp
  have hn := L.S_nonneg n hA.le
  have hs : 1 / (1 + L.S n A) + L.S n A / (1 + L.S n A) = 1 := by
    rw [← add_div,div_self (by positivity)]
  obtain ⟨q,hq,hq'⟩ := exists_between (show 1 - p < L.S n A / (1 + L.S n A) by linarith)
  filter_upwards [proportion L hA d q hq',ht.eventually_lt_const
    (show 1 < p+q by linarith),hdis] with k hv hw hk
  have hm : T.mass E k + T.mass R k ≤ T.total k := by
    classical
    unfold Family.mass Family.total Family.mean
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ R k
    · simp [hi,hk i hi]
    · by_cases hj : i ∈ E k <;> simp [hi,hj,T.nonneg k i]
  linarith


namespace Twists
open Arithmetic Arithmetic.Instance
variable (X : ℕ → Arithmetic.Instance) (μ : ∀ k, Law (X k).F.d)

def unscaled (k : ℕ) (i : Fin (X k).F.d) (j : ℕ) : ℂ :=
  ((deriv (𝕜 := ℂ) (F := ℂ))^[j]) ((X k).completed i) 0

def normalized (k : ℕ) (i : Fin (X k).F.d) (j : ℕ) : ℂ :=
  let length := Real.log (2 * ((X k).F.halfWeight : ℝ) * (X k).D.q)
  unscaled X k i j / (length : ℂ)^j

def event (n : ℕ) (b : ℕ → ℝ) : (family X μ).Event :=
  fun k => {i | ∃ j ∈ indices n, b k ≤ ‖normalized X k i j‖}

def tail (n : ℕ) : (family X μ).Event :=
  fun k => {i | ∀ j, j < n+2 → unscaled X k i j = 0}

def statistic (M : (ℝ → ℝ) → (family X μ).Stat) (j : ℕ) (g : ℝ → ℝ) :
    (family X μ).Stat :=
  fun k i => (normalized X k i j).re * M g k i

/-- The unknown M is a family of normalized mollifiers for a fixed length.
The three hypotheses must be verified arithmetically, from Proposition 21.2
and the analogue of (10.7) for fixed smooth profiles. -/
structure Estimates (n : ℕ) (a : ℝ) (b : ℕ → ℝ)
    (M : (ℝ → ℝ) → (family X μ).Stat) : Prop where
  first : ∀ j ∈ indices n, ∀ g, Test a g →
    Tendsto ((family X μ).mean (statistic X μ M j g)) atTop (𝓝 (J a g 0 + j * J a (J a g) 0))
  mixed : ∀ j ∈ indices n, ∀ g, Test a g → ∀ i ∈ indices n, ∀ f, Test a f →
    Tendsto (Mix (family X μ) (statistic X μ M j g) (statistic X μ M i f)) atTop
      (𝓝 ((J a g 0 + j * J a (J a g) 0) * (J a f 0 + i * J a (J a f) 0) +
        inner a (Form a g j) (Form a f i)))
  typical : ∀ g, Test a g → ∃ C : ℕ → ℝ,
    Tendsto (fun k => b k * C k) atTop (𝓝 0) ∧
    Tendsto ((family X μ).mass (fun k => {i | C k < |M g k i|})) atTop (𝓝 0)

theorem total : Tendsto (family X μ).total atTop (𝓝 1) := by
  rw [show (family X μ).total = fun _ => 1 from funext (total_one X μ)]
  exact tendsto_const_nhds

theorem estimates_data {b : ℕ → ℝ} {M : (ℝ → ℝ) → (family X μ).Stat}
    (h : Estimates X μ n a b M) :
    Data (family X μ) (event X μ n b) n a (statistic X μ M) := by
  refine ⟨h.first,?_,h.mixed⟩
  intro j hj g hg
  obtain ⟨C,hC,hbad⟩ := h.typical g hg
  have h₂ := h.mixed j hj g hg j hj g hg
  simp only [Mix,← sq] at h₂
  refine (family X μ).leakage_tendsto_zero _ _ _ h₂
    (Eventually.of_forall fun _ => le_rfl) (total X μ) hbad hC ?_
  refine Eventually.of_forall fun k i hi hb => ?_
  have h₁ : ‖normalized X k i j‖ < b k :=
    lt_of_not_ge (fun h' => hi ⟨j,hj,h'⟩)
  have hm : |M g k i| ≤ C k := le_of_not_gt hb
  unfold statistic
  rw [abs_mul]
  exact mul_le_mul ((Complex.abs_re_le_norm _).trans h₁.le) hm (abs_nonneg _)
    ((norm_nonneg _).trans h₁.le)

/-- (21.1) and the first inequality in (21.3) for an actual sequence
of completed twists. Derivative vanishing through order n+1 encodes the
tail. No asymptotic assertion in n enters this result. -/
theorem density_tail (L : Legendre) {A : ℝ} (hA : 0 < A)
    (b : ℕ → ℝ) (hb : ∀ᶠ k in atTop, 0 < b k)
    (h : ∀ a : ℝ, 0 < a → a < A → ∃ M, Estimates X μ n a b M) :
    L.S n A / (1+L.S n A) ≤ liminf ((family X μ).mass (event X μ n b)) atTop ∧
    limsup ((family X μ).mass (tail X μ n)) atTop ≤ 1/(1+L.S n A) := by
  have d : ∀ a : ℝ, 0 < a → a < A →
      ∃ Y, Data (family X μ) (event X μ n b) n a Y := by
    intro a ha h'
    obtain ⟨M,hM⟩ := h a ha h'
    exact ⟨_,estimates_data X μ hM⟩
  refine ⟨(family X μ).liminf_of_lower _ (proportion L hA d)
    (Eventually.of_forall fun k => (total_one X μ k).le),?_⟩
  apply (limsup_le_iff (isCoboundedUnder_le_of_eventually_le _
    (Eventually.of_forall ((family X μ).mass_nonneg (tail X μ n))))
    (isBoundedUnder_of_eventually_le (Eventually.of_forall fun k =>
      ((family X μ).mass_le_total (tail X μ n) k).trans (total_one X μ k).le))).mpr
  apply upper L hA d (total X μ)
  filter_upwards [hb] with k hk
  rintro i hi ⟨j,hj,hb'⟩
  have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hz := hi j (by omega)
  simp [normalized,hz] at hb'
  exact not_le_of_gt hk hb'

end Twists
end QuadraticTwists.Rank

namespace QuadraticTwists.Rank.Legendre
variable (L : Legendre) {a : ℝ} {n : ℕ}

/-- Legendre expansion on each horizontal slice. -/
def InSpan (n : ℕ) (F : Kernel) :=
  ∀ x, ∃ u : ℕ → ℝ, ∀ y, F x y = ∑ i ∈ indices n, u i * L.P i y

theorem reproduces {F : Kernel} (hs : L.InSpan n F) (x : ℝ) :
    (∫ y in (0:ℝ)..1, L.K n x y * F x y) = F x (1+x) := by
  obtain ⟨u,hu⟩ := hs x
  have hi (i : ℕ) (_ : i ∈ indices n) : IntervalIntegrable
      (fun y => L.K n x y * (u i * L.P i y)) volume 0 1 :=
    ((L.K_cont n x).mul (continuous_const.mul (L.smooth i).continuous)).intervalIntegrable 0 1
  simp_rw [hu,Finset.mul_sum]
  rw [intervalIntegral.integral_finset_sum hi]
  apply Finset.sum_congr rfl
  intro i h
  simp_rw [mul_left_comm (L.K n x _) (u i) _,intervalIntegral.integral_const_mul,L.reproduce h]

theorem tangent {F : Kernel} (hs : L.InSpan n F) (x : ℝ) (h : Continuous (F x)) (z : ℝ) :
    2*z * F x (1+x) ≤ L.D n x + z^2 * ∫ y in (0:ℝ)..1, F x y * F x y := by
  let p := L.K n x
  let f := F x
  have hi : Continuous p := L.K_cont n x
  have hf : Continuous f := h
  have hn : 0 ≤ ∫ y in (0:ℝ)..1, p y * p y - 2*z*(p y*f y) + z^2*(f y*f y) := by
    apply intervalIntegral.integral_nonneg_of_forall zero_le_one
    intro y
    nlinarith only [sq_nonneg (p y - z*f y)]
  have h₁ := (hi.mul hi).intervalIntegrable (μ := volume) 0 1
  have h₂ := (continuous_const.mul (hi.mul hf) :
    Continuous fun y => 2*z*(p y*f y)).intervalIntegrable (μ := volume) 0 1
  have h₃ := (continuous_const.mul (hf.mul hf) :
    Continuous fun y => z^2*(f y*f y)).intervalIntegrable (μ := volume) 0 1
  rw [intervalIntegral.integral_add (h₁.sub h₂) h₃,intervalIntegral.integral_sub h₁ h₂,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hn
  unfold p f at hn
  rw [L.K_norm,L.reproduces hs] at hn
  linarith only [hn]

/-- Optimality for the entire parity space written in Legendre coordinates. -/
theorem sharp {F : Kernel} (hs : L.InSpan n F) (hc : Continuous F.uncurry)
    (ha : 0 ≤ a) : (Mean a F)^2 ≤ L.S n a * inner a F F := by
  have hh := cross_cont hc hc
  have hd : Continuous (fun x => F x (1+x)) :=
    hc.comp (show Continuous (fun x : ℝ => (x,1+x)) by fun_prop)
  have ht (z : ℝ) : 2*z*Mean a F ≤ L.S n a + z^2 * inner a F F := by
    have hp : Continuous (fun x => 2*z*F x (1+x)) := continuous_const.mul hd
    have hq : Continuous (fun x => z^2*(∫ y in (0:ℝ)..1, F x y * F x y)) :=
      continuous_const.mul hh
    unfold Mean S inner
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((L.D_cont n).intervalIntegrable 0 a)
        (hq.intervalIntegrable 0 a)]
    apply intervalIntegral.integral_mono_on ha (hp.intervalIntegrable _ _)
      (((L.D_cont n).add hq).intervalIntegrable _ _)
    intro x _
    exact L.tangent hs x (hc.comp (show Continuous (fun y : ℝ => (x,y)) by fun_prop)) z
  have hn : 0 ≤ inner a F F :=
    intervalIntegral.integral_nonneg_of_forall ha fun x =>
      intervalIntegral.integral_nonneg_of_forall zero_le_one fun y => mul_self_nonneg _
  rcases hn.eq_or_lt with h|h
  · by_cases h₀ : Mean a F = 0
    · simp [h₀,← h]
    have hl := ht ((L.S n a + 1)/(2*Mean a F))
    rw [← h,mul_zero] at hl
    have he : 2*((L.S n a+1)/(2*Mean a F))*Mean a F = L.S n a+1 := by field_simp; ring
    linarith only [hl,he]
  · have hl := ht (Mean a F / inner a F F)
    have hm := mul_le_mul_of_nonneg_right hl hn
    rw [show 2*(Mean a F / inner a F F)*Mean a F *inner a F F = 2*(Mean a F)^2 by field_simp; ring,
        show (L.S n a+(Mean a F / inner a F F)^2*inner a F F)*inner a F F =
          L.S n a*inner a F F+(Mean a F)^2 by field_simp; ring] at hm
    linarith only [hm]

end QuadraticTwists.Rank.Legendre
