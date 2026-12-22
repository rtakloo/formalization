import QuadraticTwists.MellinTransfer
import QuadraticTwists.RankSaddleGeometry
import QuadraticTwists.DiffTraceShift

/-! # Separation of the differentiated saddle weights, §21

The differentiated profile is the smooth profile of §6 against the same
vertical line, times the bounded modifier of the differentiated kernel.
The separation of §6 therefore carries over with the modifier attached
to each of the two densities, at the cost of its two caps.
-/
noncomputable section
namespace QuadraticTwists.SaddleMellin.Rank
open Arithmetic Arithmetic.MellinBounds Arithmetic.SmoothMellin
open SaddleSum Real MeasureTheory Set Poisson
open Arithmetic.RankKernel (V)
open Arithmetic.Joint.LogTilt.RankProfile (T)
open DiffTrace (modifier twisted vertical cap)
open ComplexConjugate

variable {ν h : ℝ} {u Q Z : ℕ} {p : Triple} {j l : ℕ}

theorem modifier_conj (S : ℝ) (k : ℕ) (a t : ℝ) :
    conj (modifier S k (line a t)) = modifier S k (line a (-t)) := by
  have hl : conj (line a t) = line a (-t) := by simp [line]
  simp [modifier,map_div₀,hl,Complex.conj_ofReal]

/-- The differentiated vertical integral is real. -/
theorem vertical_real (J : Instance) (S : ℝ) (k : ℕ) (a u : ℝ) :
    ((vertical J S k a 0 u).re : ℂ) = vertical J S k a 0 u := by
  apply Complex.conj_eq_iff_re.mp
  rw [vertical,← integral_conj]
  have hl (t : ℝ) : conj (line a t) = line a (-t) := by simp [line]
  have hg (z : ℂ) : conj (Functional.g z) = Functional.g (conj z) := by
    simp [Functional.g,← Complex.exp_conj,map_ofNat]
  have hc (t : ℝ) : conj (twisted J S k a 0 u t) = twisted J S k a 0 u (-t) := by
    simp only [twisted,scaled,raw,map_mul,map_pow,map_neg,hg,MellinBounds.factor_conj,
      ← Complex.exp_conj,hl,Complex.conj_ofReal,modifier_conj]
  simp_rw [hc]
  exact integral_neg_eq_self _ _

/-- The differentiated profile against any positive line. -/
theorem V_eq (hs : DiffTrace.GaussianShift) (J : Instance) (k : ℕ) (hh : 0 < h) (x : ℝ) :
    ((V J k x : ℝ):ℂ) = vertical J (T J) k h 0 (Real.log x) := by
  have hm := DiffTrace.move_line J hs (T J) k hh.ne' (add_pos (ell_pos J) hh)
  simp only [if_neg (not_lt_of_ge hh.le),sub_zero] at hm
  have hx : V J k x = DiffTrace.weighted J (T J) k h x := congrFun hm x
  rw [hx,DiffTrace.weighted,vertical_real]

def scalar (J : Instance) (k : ℕ) (ν : ℝ) (Q : ℕ) (h : ℝ) (t : ℝ) :=
  modifier (T J) k (line h t) * SaddleMellin.scalar J ν Q h t

def density (J : Instance) (j l : ℕ) (ν : ℝ) (Q : ℕ) (h : ℝ) (r : ℝ × ℝ) :=
  scalar J j ν Q h r.1 * scalar J l ν Q h r.2

def separated (J : Instance) (j l : ℕ) (ν : ℝ) (u Q Z : ℕ) (p : Triple)
    (h : ℝ) (r : ℝ × ℝ) :=
  let s := line h r.1
  let t := line h r.2
  density J j l ν Q h r * insertion u s * left (A p) (B p) s t * right p.1 (D Z p) s t

theorem separated_factor (J : Instance) (j l : ℕ) (ν : ℝ) (u Q Z : ℕ) (p : Triple)
    (h : ℝ) (r : ℝ × ℝ) :
    separated J j l ν u Q Z p h r =
      modifier (T J) j (line h r.1) * modifier (T J) l (line h r.2) *
        SaddleMellin.separated J J ν u Q Z p h r := by
  unfold separated density scalar SaddleMellin.separated SaddleMellin.density
  dsimp only
  ring

theorem separated_eq (J : Instance) (hn : 0 < ν) (hq : 0 < Q) (hp : Candidate Z p)
    (hu : 0 < u) (h : ℝ) (r : ℝ × ℝ) :
    separated J j l ν u Q Z p h r =
      twisted J (T J) j h 0 (Real.log (u * mStar ν Q Z p)) r.1 *
        twisted J (T J) l h 0 (Real.log (nStar ν Q Z p)) r.2 := by
  rw [separated_factor,SaddleMellin.separated_eq J J hn hq hp hu h r,twisted,twisted]
  ring

theorem mod_bound (J : Instance) (k : ℕ) (hh : 0 < h) (hT : 1 ≤ T J) (hb : 1/T J ≤ h)
    (t : ℝ) : ‖modifier (T J) k (line h t)‖ ≤ cap k :=
  DiffTrace.line_modifier hT (by rwa [abs_of_pos hh]) k t

theorem twisted_int (J : Instance) (k : ℕ) (hh : 0 < h) (hT : 1 ≤ T J)
    (hb : 1/T J ≤ h) (x : ℝ) : Integrable (twisted J (T J) k h 0 x) :=
  (scaled_int J hh.ne' (add_pos (ell_pos J) hh) 0 x).bdd_mul'
    (c := cap k) (DiffTrace.modifier_cont (T J) k hh.ne').aestronglyMeasurable
    (Filter.Eventually.of_forall (mod_bound J k hh hT hb))

theorem product_integrable (J : Instance) (hn : 0 < ν) (hq : 0 < Q) (hp : Candidate Z p)
    (hu : 0 < u) (hh : 0 < h) (hT : 1 ≤ T J) (hb : 1/T J ≤ h) :
    Integrable (separated J j l ν u Q Z p h) := by
  rw [Measure.volume_eq_prod,funext (separated_eq J hn hq hp hu h)]
  exact (twisted_int J j hh hT hb _).mul_prod (twisted_int J l hh hT hb _)

/-- **The separation of the differentiated weights.** -/
theorem separation (hs : DiffTrace.GaussianShift) (J : Instance) (hn : 0 < ν) (hq : 0 < Q)
    (hp : Candidate Z p) (hu : 0 < u) (hh : 0 < h) :
    SaddleGeometry.Rank.weights J j l ν u Q Z p = ∫ r, separated J j l ν u Q Z p h r := by
  rw [Measure.volume_eq_prod,funext (separated_eq J hn hq hp hu h),integral_prod_mul,
    SaddleGeometry.Rank.weights,Complex.ofReal_mul,V_eq hs J j hh,V_eq hs J l hh]
  rfl

theorem scalar_int (J : Instance) (k : ℕ) (ν : ℝ) (Q : ℕ) (hh : 0 < h) (hT : 1 ≤ T J)
    (hb : 1/T J ≤ h) : Integrable (scalar J k ν Q h) :=
  (SaddleMellin.scalar_int J ν Q hh).bdd_mul'
    (c := cap k) (DiffTrace.modifier_cont (T J) k hh.ne').aestronglyMeasurable
    (Filter.Eventually.of_forall (mod_bound J k hh hT hb))

theorem scalar_mass (J : Instance) (k : ℕ) (hn : ell J ≤ ν) (hq : J.D.q ≤ Q)
    (hh : 0 < h) (hsm : h < 1) (hT : 1 ≤ T J) (hb : 1/T J ≤ h) :
    (∫ t, ‖scalar J k ν Q h t‖) ≤ cap k * SaddleMellin.loss h := by
  have hi := (SaddleMellin.scalar_int J ν Q hh).norm
  have hle : ∀ t, ‖scalar J k ν Q h t‖ ≤ cap k * ‖SaddleMellin.scalar J ν Q h t‖ := by
    intro t
    rw [scalar,norm_mul]
    exact mul_le_mul_of_nonneg_right (mod_bound J k hh hT hb t) (norm_nonneg _)
  calc (∫ t, ‖scalar J k ν Q h t‖)
      ≤ ∫ t, cap k * ‖SaddleMellin.scalar J ν Q h t‖ :=
        integral_mono (scalar_int J k ν Q hh hT hb).norm (hi.const_mul _) hle
    _ = cap k * ∫ t, ‖SaddleMellin.scalar J ν Q h t‖ := integral_const_mul _ _
    _ ≤ cap k * SaddleMellin.loss h :=
        mul_le_mul_of_nonneg_left (SaddleMellin.scalar_mass J hn hq hh hsm)
          (DiffTrace.cap_nonneg k)

theorem density_int (J : Instance) (j l : ℕ) (ν : ℝ) (Q : ℕ) (hh : 0 < h) (hT : 1 ≤ T J)
    (hb : 1/T J ≤ h) : Integrable (density J j l ν Q h) := by
  rw [Measure.volume_eq_prod]
  exact (scalar_int J j ν Q hh hT hb).mul_prod (scalar_int J l ν Q hh hT hb)

theorem density_mass (J : Instance) (j l : ℕ) (hn : ell J ≤ ν) (hq : J.D.q ≤ Q)
    (hh : 0 < h) (hsm : h < 1) (hT : 1 ≤ T J) (hb : 1/T J ≤ h) :
    (∫ r, ‖density J j l ν Q h r‖) ≤
      (cap j * SaddleMellin.loss h) * (cap l * SaddleMellin.loss h) := by
  have hL0 : 0 ≤ SaddleMellin.loss h :=
    (integral_nonneg fun _ => norm_nonneg _).trans (SaddleMellin.scalar_mass J hn hq hh hsm)
  rw [Measure.volume_eq_prod]
  simp only [density,norm_mul]
  rw [integral_prod_mul (fun t => ‖scalar J j ν Q h t‖) (fun t => ‖scalar J l ν Q h t‖)]
  exact mul_le_mul (scalar_mass J j hn hq hh hsm hT hb) (scalar_mass J l hn hq hh hsm hT hb)
    (integral_nonneg fun _ => norm_nonneg _)
    (mul_nonneg (DiffTrace.cap_nonneg j) hL0)

def scalarDensity (J : Instance) (j l : ℕ) (K : ℝ) (Q : ℕ) (r : ℝ × ℝ) :=
  (exp 1:ℂ) * density J j l (K-1) Q (1/Real.log K) r

theorem exact_factorization (J : Instance) (j l : ℕ) (K : ℝ) (u Q Z : ℕ) (p : Triple)
    (r : ℝ × ℝ) :
    scalarDensity J j l K Q r * weightFactor K r u Z p =
      separated J j l (K-1) u Q Z p (1/Real.log K) r := by
  have he : (exp 1:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  unfold scalarDensity weightFactor separated insertFactor leftFactor rightFactor
  dsimp only
  field_simp
  ring

theorem common_integrable (J : Instance) (j l : ℕ) {K : ℝ} (Q : ℕ) (hk : 1 < Real.log K)
    (hT : 1 ≤ T J) (hb : 1/T J ≤ 1/Real.log K) :
    Integrable (scalarDensity J j l K Q) :=
  (density_int J j l _ _ (one_div_pos.mpr (zero_lt_one.trans hk)) hT hb).const_mul _

/-- The Mellin mass of the differentiated density: the cost of §6 times
the two caps of the differentiated kernel. -/
theorem common_mass (J : Instance) (j l : ℕ) {K : ℝ} {Q : ℕ} (hk : 1 < Real.log K)
    (h₁ : ell J ≤ K-1) (hq : J.D.q ≤ Q) (hT : 1 ≤ T J) (hb : 1/T J ≤ 1/Real.log K) :
    (∫ r, ‖scalarDensity J j l K Q r‖) ≤
      cap j * cap l * (SaddleMellin.constant * (1+Real.log (Real.log K))^2) := by
  have ht := zero_lt_one.trans hk
  have hh := one_div_pos.mpr ht
  have hsm : 1 / Real.log K < 1 := (div_lt_one ht).mpr hk
  have hL0 : 0 ≤ SaddleMellin.loss (1/Real.log K) :=
    (integral_nonneg fun _ => norm_nonneg _).trans (SaddleMellin.scalar_mass J h₁ hq hh hsm)
  have hls := SaddleMellin.log_loss K hk
  have hP0 : 0 ≤ exp 1/π*((∫ t : ℝ, damping t)+2) := by
    have : (0:ℝ) ≤ ∫ t : ℝ, damping t := integral_nonneg fun _ => (exp_pos _).le
    positivity
  have hlog : 0 ≤ 1+Real.log (Real.log K) := by
    linarith [Real.log_nonneg hk.le]
  simp_rw [scalarDensity,norm_mul,Complex.norm_of_nonneg (exp_pos _).le]
  rw [integral_const_mul]
  have hd := density_mass J j l h₁ hq hh hsm hT hb
  have hsq : SaddleMellin.loss (1/Real.log K)^2 ≤
      ((exp 1/π*((∫ t : ℝ, damping t)+2))*(1+Real.log (Real.log K)))^2 :=
    pow_le_pow_left₀ hL0 hls 2
  have hcj := DiffTrace.cap_nonneg j
  have hcl := DiffTrace.cap_nonneg l
  have hkey : exp 1 * ((cap j * SaddleMellin.loss (1/Real.log K)) *
      (cap l * SaddleMellin.loss (1/Real.log K))) ≤
      cap j * cap l * (SaddleMellin.constant * (1+Real.log (Real.log K))^2) := by
    rw [SaddleMellin.constant]
    nlinarith [mul_nonneg hcj hcl, exp_pos (1:ℝ), sq_nonneg (SaddleMellin.loss (1/Real.log K)),
      mul_nonneg (mul_nonneg hcj hcl) (exp_pos (1:ℝ)).le]
  exact le_trans (mul_le_mul_of_nonneg_left hd (exp_pos 1).le) hkey

end QuadraticTwists.SaddleMellin.Rank
