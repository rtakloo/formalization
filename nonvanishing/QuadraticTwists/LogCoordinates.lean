import QuadraticTwists.Frequency
import QuadraticTwists.Angular

/-! # Logarithmic coordinates in the nonstationary frequency estimates
The two independent substitutions x = M exp r and y = N exp s are
followed by the angular integral, with the order of integration
justified on the actual window.
-/
noncomputable section
namespace QuadraticTwists.Frequency
open Real MeasureTheory Set DoublePoisson
open Arithmetic (Instance)
open Arithmetic.Petersson (bessel order)
open Arithmetic.Complement (Vr)
open Arithmetic.Angular (character)
open scoped ContDiff

def pos (M t : ℝ) := M*exp t
theorem pos_pos {M : ℝ} (hm : 0 < M) (t : ℝ) : 0 < pos M t :=
  mul_pos hm (exp_pos t)

theorem change {M : ℝ} (hm : 0 < M) (g : ℝ → ℂ)
    (hz : ∀ x, x ≤ 0 → g x = 0) :
    (∫ x : ℝ, g x) = ∫ t : ℝ, (pos M t:ℂ) * g (pos M t) := by
  have he : g = (Ioi (0:ℝ)).indicator g := by
    funext x
    by_cases h : 0 < x
    · simp [h]
    · simp [hz _ (not_lt.mp h),Set.indicator]
  have hr : pos M '' univ = Ioi (0:ℝ) := by
    ext x
    constructor
    · rintro ⟨t,_,rfl⟩
      exact pos_pos hm _
    · intro hx
      have hx' : 0 < x := hx
      exact ⟨log (x/M),mem_univ _,by rw [pos,exp_log (by positivity),mul_div_cancel₀ _ hm.ne']⟩
  have hi : InjOn (pos M) univ := fun _ _ _ _ h => exp_injective (mul_left_cancel₀ hm.ne' h)
  have hd (t : ℝ) (_ : t ∈ univ) : HasDerivWithinAt (pos M) (pos M t) univ t :=
    ((Real.hasDerivAt_exp t).const_mul M).hasDerivWithinAt
  have ht := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd hi g
  rw [hr,setIntegral_univ] at ht
  simp_rw [abs_of_pos (pos_pos hm _),Complex.real_smul] at ht
  exact (congrArg (fun f : ℝ → ℂ => ∫ x, f x) he).trans
    ((integral_indicator measurableSet_Ioi).trans ht)

theorem change_two {M N : ℝ} (hm : 0 < M) (hn : 0 < N) (g : ℝ → ℝ → ℂ)
    (hz : ∀ x y, g x y ≠ 0 → 0 < x ∧ 0 < y) :
    (∫ x : ℝ, ∫ y : ℝ, g x y) =
      ∫ r : ℝ, ∫ s : ℝ, ((pos M r * pos N s:ℝ):ℂ) * g (pos M r) (pos N s) := by
  have hx (x : ℝ) (h : x ≤ 0) : (∫ y, g x y) = 0 := by
    have he (y : ℝ) : g x y = 0 := by_contra fun e => (not_lt.mpr h) (hz x y e).1
    simp [he]
  rw [change hm (fun x => ∫ y, g x y) hx]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  have hy (y : ℝ) (h : y ≤ 0) : g (pos M r) y = 0 :=
    by_contra fun e => (not_lt.mpr h) (hz _ _ e).2
  dsimp only
  rw [change hn _ hy,← integral_const_mul]
  simp only [Complex.ofReal_mul,mul_assoc]

theorem center_mul (M N : ℝ) (p : ℝ × ℝ) :
    pos M p.1 * pos N p.2 = M*N*(exp (center p))^2 := by
  rw [sq,← exp_add,center,add_halves,pos,pos,exp_add]
  ring

theorem center_sqrt {M N : ℝ} (hm : 0 < M) (hn : 0 < N) (p : ℝ × ℝ) :
    √(pos M p.1 * pos N p.2) = √(M*N) * exp (center p) := by
  rw [center_mul,Real.sqrt_mul (mul_pos hm hn).le,Real.sqrt_sq (exp_pos _).le]

theorem angle_scale {M N : ℝ} (hm : 0 < M) (hn : 0 < N) (v c : ℕ) (p : ℝ × ℝ) :
    4*π*√(v * pos M p.1 * pos N p.2)/c = angular v M N c * exp (center p) := by
  rw [mul_assoc (v:ℝ),center_mul,← mul_assoc (v:ℝ),Real.sqrt_mul (by positivity),
    Real.sqrt_sq (exp_pos _).le,angular,mul_assoc (v:ℝ) M N]
  ring

theorem phase_wave (ν v c Q : ℕ) (M N : ℝ) (a b : ℤ) (p : ℝ × ℝ) (t : ℝ) :
    Saddle.wave (phase (angular v M N c) (step M c Q * a) (step N c Q * b) t ν p) =
      character c Q a b (pos M p.1) (pos N p.2) *
      Arithmetic.Angular.angular ν (angular v M N c * exp (center p)) t := by
  unfold Arithmetic.Angular.angular Saddle.wave character
  rw [← Complex.exp_add]
  congr 1
  unfold phase step pos
  push_cast
  ring



theorem window_continuous (J L : Instance) {u : ℕ} (hu : 0 < u) (b : ℤ × ℤ) :
    Continuous (window J L u b) := by
  let M := Dyadic.scale b.1
  let N := Dyadic.scale b.2
  have hx : Continuous (fun p : ℝ × ℝ => pos M p.1) := by unfold pos; fun_prop
  have hy : Continuous (fun p : ℝ × ℝ => pos N p.2) := by unfold pos; fun_prop
  have hw := (Dyadic.partition.smooth b).continuous.comp (hx.prodMk hy)
  have hc : Continuous (fun p => exp (center p)) := by unfold center; fun_prop
  have hr (Z : Instance) (f : ℝ × ℝ → ℝ) (hf : Continuous f) (h : ∀ p, 0 < f p) :
      Continuous (fun p => Vr Z (f p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (Arithmetic.Kernel.vr_smooth Z (h p)).continuousAt.comp hf.continuousAt
  have ha := hr J (fun p => (u:ℝ)*pos M p.1) (continuous_const.mul hx)
    (fun p => mul_pos (Nat.cast_pos.mpr hu) (pos_pos (Dyadic.scale_pos _) _))
  have hd := hr L _ hy (fun p => pos_pos (Dyadic.scale_pos _) _)
  exact Complex.continuous_ofReal.comp (((hw.mul hc).mul ha).mul hd)

theorem window_compact (J L : Instance) (u : ℕ) (b : ℤ × ℤ) :
    HasCompactSupport (window J L u b) := by
  let R := Icc (log (1/2)) (log 2)
  have hR : IsCompact R := isCompact_Icc
  apply HasCompactSupport.of_support_subset_isCompact (hR.prod hR)
  intro p hp
  obtain ⟨hx,hx',hy,hy'⟩ := window_band J L u b p hp
  have hl (x : ℝ) (ha : 1/2 ≤ exp x) (hb : exp x ≤ 2) : x ∈ R :=
    ⟨(log_le_iff_le_exp (by norm_num)).mpr ha,(le_log_iff_exp_le (by norm_num)).mpr hb⟩
  exact ⟨hl _ hx hx',hl _ hy hy'⟩

def spiral (W : ℝ × ℝ → ℂ) (C A B ν : ℝ) (p : ℝ × ℝ) (t : ℝ) :=
  W p * Saddle.wave (phase C A B t ν p)

theorem spiral_integrable (W : ℝ × ℝ → ℂ) (hw : Continuous W)
    (hc : HasCompactSupport W) (C A B ν : ℝ) :
    Integrable (Function.uncurry (spiral W C A B ν))
      ((volume : Measure (ℝ × ℝ)).prod (volume.restrict (Ioc (-π) π))) := by
  have hg : Continuous (Function.uncurry (spiral W C A B ν)) := by
    unfold Function.uncurry spiral Saddle.wave phase center
    fun_prop
  have ht : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc (-π) π) :=
    continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  apply ((hw.integrable_of_hasCompactSupport hc).norm.mul_prod ht.integrable).mono'
    hg.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun p => by
    simp [Function.uncurry,spiral,norm_mul,Saddle.wave_norm]

theorem reorder (W : ℝ × ℝ → ℂ) (hw : Continuous W)
    (hc : HasCompactSupport W) (C A B ν : ℝ) :
    integral W C A B ν =
      ∫ r : ℝ, ∫ s : ℝ, W (r,s) *
        ∫ t in -π..π, Saddle.wave (phase C A B t ν (r,s)) := by
  have hi := spiral_integrable W hw hc C A B ν
  have ha := hi.integral_prod_left
  have hπ : -π ≤ π := by linarith [pi_pos]
  rw [integral,intervalIntegral.integral_of_le hπ]
  change (∫ t in Ioc (-π) π, ∫ p : ℝ × ℝ, spiral W C A B ν p t) = _
  rw [← integral_integral_swap hi]
  rw [Measure.volume_eq_prod ℝ ℝ] at ha
  change (∫ x : ℝ × ℝ, (fun p => ∫ t in Ioc (-π) π, Function.uncurry (spiral W C A B ν) (p,t)) x) = _
  rw [Measure.volume_eq_prod ℝ ℝ,integral_prod _ ha]
  simp only [Function.uncurry,spiral,integral_const_mul,intervalIntegral.integral_of_le hπ]


theorem factor_jacobian {x y T w : ℝ} (hp : 0 < x*y) (he : √(x*y) = T*w)
    (d h l j : ℝ) (z : ℂ) :
    ((x*y:ℝ):ℂ) * ((d:ℂ) * ((h*l/√(x*y)*j:ℝ):ℂ) * z) =
      ((T/(2*π):ℝ):ℂ) * (((d*w*h*l:ℝ):ℂ) * (z*(2*(π:ℂ)*(j:ℂ)))) := by
  have hr : (x*y:ℝ) * (d * (h*l/√(x*y)*j)) = T*w*(d*(h*l*j)) := by
    have hq : x*y/√(x*y) = T*w := by
      rw [← he,div_eq_iff (sqrt_pos.mpr hp).ne',← sq,sq_sqrt hp.le]
    calc
      _ = x*y/√(x*y) * (d*(h*l*j)) := by ring
      _ = _ := by rw [hq]
  rw [← mul_assoc,← Complex.ofReal_mul,← Complex.ofReal_mul,hr]
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  push_cast
  field_simp
  ring

def source (J L : Instance) (u v c Q : ℕ) (b z : ℤ × ℤ) (x y : ℝ) :=
  cut Dyadic.partition (Arithmetic.Kernel.F J L u v c) b (x,y) *
    character c Q z.1 z.2 x y

theorem source_support (J L : Instance) (u v c Q : ℕ) (b z : ℤ × ℤ)
    (x y : ℝ) (h : source J L u v c Q b z x y ≠ 0) : 0 < x ∧ 0 < y :=
  support_kernel J L u v c (x,y) (right_ne_zero_of_mul (left_ne_zero_of_mul h))

theorem source_point (J L : Instance) (u v c Q : ℕ) (b z : ℤ × ℤ) (p : ℝ × ℝ) :
    let M := Dyadic.scale b.1
    let N := Dyadic.scale b.2
    let x := pos M p.1
    let y := pos N p.2
    ((x*y:ℝ):ℂ)*source J L u v c Q b z x y =
      ((√(M*N)/(2*π):ℝ):ℂ) * (window J L u b p *
        ∫ t in -π..π, Saddle.wave (phase (angular v M N c)
          (step M c Q * z.1) (step N c Q * z.2) t (order J) p)) := by
  have hm := Dyadic.scale_pos b.1
  have hn := Dyadic.scale_pos b.2
  have hx := pos_pos hm p.1
  have hy := pos_pos hn p.2
  dsimp only
  simp_rw [phase_wave]
  rw [intervalIntegral.integral_const_mul,Arithmetic.Angular.full_angle,
    ← angle_scale hm hn v c p,source,cut,Arithmetic.Kernel.F]
  dsimp only
  rw [if_pos ⟨hx,hy⟩]
  exact factor_jacobian (mul_pos hx hy) (center_sqrt hm hn p) _ _ _ _ _


/-- The exact formula also covers z = 0. -/
theorem log_all (J L : Instance) {u : ℕ} (hu : 0 < u) (v c Q : ℕ) (b z : ℤ × ℤ) :
    let M := Dyadic.scale b.1
    let N := Dyadic.scale b.2
    transform (c*Q) (cut Dyadic.partition (Arithmetic.Kernel.F J L u v c) b) z =
      ((√(M*N)/(2*π):ℝ):ℂ) * integral (window J L u b) (angular v M N c)
        (step M c Q * z.1) (step N c Q * z.2) (order J) := by
  let M := Dyadic.scale b.1
  let N := Dyadic.scale b.2
  have hm := Dyadic.scale_pos b.1
  have hn := Dyadic.scale_pos b.2
  dsimp only
  change (∫ x : ℝ, ∫ y : ℝ, source J L u v c Q b z x y) = _
  rw [change_two hm hn _ (source_support J L u v c Q b z),
    reorder _ (window_continuous J L hu b) (window_compact J L u b),← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s => source_point J L u v c Q b z (r,s))

theorem log_form (J L : Instance) {u v c Q : ℕ} (hu : 0 < u) (_hv : 0 < v)
    (_hc : 0 < c) (_hQ : 0 < Q) (b : ℤ × ℤ) : LogForm J L u v c Q b :=
  fun z _ => log_all J L hu v c Q b z

end QuadraticTwists.Frequency
