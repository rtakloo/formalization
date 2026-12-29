import HilbertTTRealIntegrable
import HilbertRealCoefficient

/-! §24, lines 5474–5487. Real projective coordinates for the
formal degree calculation. The matrix conventions are those of
HilbertRealDecay and HilbertRealCoefficient. Two symmetric left
translations allow the radial moments for the different weights to
be compared on a single Haar measure. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Topology
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
set_option maxHeartbeats 1500000

def degreeD (g : RealMat) : ℝ := frobSq g + 2*|g.det|

def degreeN (b : Bool) (g : RealMat) : ℝ :=
  if b then 2 * (g 0 0*g 1 0 + g 0 1*g 1 1)
  else g 0 0^2 + g 0 1^2 - (g 1 0^2 + g 1 1^2)

theorem degreeD_pos (g : RealMatˣ) : 0 < degreeD g.val := by
  unfold degreeD
  linarith [frob_det g.val,abs_pos.mpr (real_det_ne g)]

theorem degreeD_scale (g : RealMat) (a : ℝ) :
    degreeD (a • g) = a^2 * degreeD g := by
  unfold degreeD
  rw [Matrix.det_smul,Fintype.card_fin,abs_mul,abs_of_nonneg (sq_nonneg a)]
  simp only [frobSq,Matrix.smul_apply,smul_eq_mul]
  ring

theorem degreeN_scale (b : Bool) (g : RealMat) (a : ℝ) :
    degreeN b (a • g) = a^2 * degreeN b g := by
  unfold degreeN
  simp only [Matrix.smul_apply,smul_eq_mul]
  split <;> ring

def degreeR : RealPGL → ℝ :=
  realDescend (fun g => 4 * max g.det 0 / degreeD g) (by
    intro g a
    dsimp only
    rw [degreeD_scale, Matrix.det_smul,Fintype.card_fin,
      show max (a.val^2*g.det) 0 = a.val^2*max g.det 0 by
        rw [mul_max_of_nonneg _ _ (sq_nonneg _),mul_zero],
      mul_left_comm,mul_div_mul_left _ _ (pow_ne_zero 2 a.ne_zero)])

def degreeX (b : Bool) : RealPGL → ℝ :=
  realDescend (fun g => degreeN b g / degreeD g) (by
    intro g a
    dsimp only
    rw [degreeD_scale,degreeN_scale,mul_div_mul_left _ _ (pow_ne_zero 2 a.ne_zero)])

theorem degreeR_lift (g : RealMatˣ) :
    degreeR (realClass g) = 4*max g.val.det 0 / degreeD g.val := rfl

theorem degreeX_lift (b : Bool) (g : RealMatˣ) :
    degreeX b (realClass g) = degreeN b g.val / degreeD g.val := rfl

theorem degreeD_cont : Continuous degreeD := by
  have h (i j : Fin 2) : Continuous (fun g : RealMat => g i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact (((((h 0 0).pow 2).add ((h 0 1).pow 2)).add ((h 1 0).pow 2)).add
    ((h 1 1).pow 2)).add (continuous_const.mul continuous_id.matrix_det.abs)

theorem degreeR_cont : Continuous degreeR := by
  apply (QuotientGroup.isQuotientMap_mk realScalars).continuous_iff.mpr
  change Continuous (fun g : RealMatˣ => 4 * max g.val.det 0 / degreeD g.val)
  exact (continuous_const.mul (Units.continuous_val.matrix_det.max continuous_const)).div
    (degreeD_cont.comp Units.continuous_val) (fun g => (degreeD_pos g).ne')

theorem degreeX_cont (b : Bool) : Continuous (degreeX b) := by
  apply (QuotientGroup.isQuotientMap_mk realScalars).continuous_iff.mpr
  change Continuous (fun g : RealMatˣ => degreeN b g.val / degreeD g.val)
  refine Continuous.div ?_ (degreeD_cont.comp Units.continuous_val) (fun g => (degreeD_pos g).ne')
  have h (i j : Fin 2) : Continuous (fun g : RealMatˣ => g.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp (Units.continuous_val : Continuous (fun g : RealMatˣ => g.val)))
  cases b
  · exact (((h 0 0).pow 2).add ((h 0 1).pow 2)).sub (((h 1 0).pow 2).add ((h 1 1).pow 2))
  exact continuous_const.mul (((h 0 0).mul (h 1 0)).add ((h 0 1).mul (h 1 1)))

theorem degreeR_one : degreeR 1 = 1 := by
  rw [← map_one realClass,degreeR_lift,Units.val_one]
  norm_num [degreeD,frobSq,Matrix.det_fin_two]

theorem degreeR_bounds (x : RealPGL) : degreeR x ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  change 4 * max g.val.det 0 / degreeD g.val ∈ Set.Icc (0:ℝ) 1
  have hd := degreeD_pos g
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ hd,one_mul,degreeD]
  have h : max g.val.det 0 ≤ |g.val.det| := max_le (le_abs_self _) (abs_nonneg _)
  linarith [frob_det g.val]

theorem degreeX_identity (g : RealMatˣ) :
    degreeX false (realClass g)^2 + degreeX true (realClass g)^2 =
      1 - 4*|g.val.det| / degreeD g.val := by
  rw [degreeX_lift,degreeX_lift]
  have hd := (degreeD_pos g).ne'
  field_simp
  unfold degreeD degreeN
  simp only [Bool.false_eq_true,if_false,if_true,frobSq]
  rw [Matrix.det_fin_two]
  cases le_total 0 (g.val 0 0*g.val 1 1 - g.val 0 1*g.val 1 0) with
  | inl h => rw [abs_of_nonneg h]; ring
  | inr h => rw [abs_of_nonpos h]; ring

theorem degreeX_bounds (b : Bool) (x : RealPGL) : |degreeX b x| ≤ 1 := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  have h := degreeX_identity g
  have hn : 0 ≤ 4*|g.val.det| / degreeD g.val := div_nonneg (by positivity) (degreeD_pos g).le
  change |degreeX b (realClass g)| ≤ 1
  cases b <;> rw [abs_le] <;> constructor <;>
    nlinarith [sq_nonneg (degreeX false (realClass g)),sq_nonneg (degreeX true (realClass g))]

theorem degreeX_relation (x : RealPGL) (hp : degreeR x ≠ 0) :
    degreeX false x ^ 2 + degreeX true x ^ 2 = 1 - degreeR x := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  have hd : 0 < g.val.det := by
    by_contra! h
    exact hp (by change 4 * max g.val.det 0 / degreeD g.val = 0; simp [max_eq_right h])
  change degreeX false (realClass g)^2 + degreeX true (realClass g)^2 = 1 - degreeR (realClass g)
  rw [degreeX_identity,degreeR_lift,max_eq_left hd.le,abs_of_pos hd]


theorem degreeR_test (n : ℕ) (even : Even (n+1)) (x : RealPGL) :
    ‖realTestPGL n even x‖^2 = realDegree n ^ 2 * degreeR x ^ (n+1) := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  change ‖realProjector n g.val‖^2 = realDegree n ^ 2 * (4*max g.val.det 0 / degreeD g.val)^(n+1)
  by_cases h : 0 < g.val.det
  · rw [projector_norm n h,mul_pow,← pow_mul,mul_comm (n+1) 2,pow_mul,div_pow,
        mul_pow,Real.sq_sqrt h.le,realDen_sq,max_eq_left h.le,degreeD,abs_of_pos h]
    norm_num
  simp [realProjector,h,max_eq_right (le_of_not_gt h)]

theorem degreeR_integrable (μ : Measure RealPGL) [μ.IsHaarMeasure] (k : ℕ) (hk : 2 ≤ k) :
    Integrable (fun g => degreeR g ^ k) μ := by
  have h : Even (3+1:ℕ) := ⟨2,rfl⟩
  have hd := realDegree_pos (n:=3) le_rfl
  have he (g : RealPGL) : ‖realTestPGL 3 h g‖ = realDegree 3 * degreeR g ^ 2 := by
    have eq := degreeR_test 3 h g
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity : 0 ≤ realDegree 3 * degreeR g ^ 2)).mp
    rw [eq,mul_pow,← pow_mul]
  refine (((tt_real_projector_integrable μ le_rfl h).norm).div_const (realDegree 3)).mono'
    (degreeR_cont.pow _).aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
  have hp := degreeR_bounds g
  change ‖degreeR g ^ k‖ ≤ ‖realTestPGL 3 h g‖ / realDegree 3
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hp.1 _),he,mul_div_cancel_left₀ _ hd.ne']
  exact pow_le_pow_of_le_one hp.1 hp.2 hk

def degreeTranslation (b : Bool) (t : ℝ) (ht : |t| < 1) : RealMatˣ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (if b then !![(1:ℝ),t;t,1] else !![1+t,0;0,1-t]) (by
      have h : 0 < 1 - t^2 := by nlinarith [sq_abs t,abs_nonneg t]
      have hd : (if b then !![(1:ℝ),t;t,1] else !![1+t,0;0,1-t]).det = 1 - t^2 := by
        split <;> simp [Matrix.det_fin_two] <;> ring
      exact hd.trans_ne h.ne')

theorem degreeTranslation_det (b : Bool) (t : ℝ) (ht : |t| < 1) :
    (degreeTranslation b t ht).val.det = 1 - t^2 := by
  change (if b then !![(1:ℝ),t;t,1] else !![1+t,0;0,1-t]).det = _
  split <;> simp [Matrix.det_fin_two] <;> ring

theorem degreeTranslation_entries (b : Bool) (t : ℝ) (ht : |t| < 1) (g : RealMat) :
    frobSq ((degreeTranslation b t ht).val * g) =
      (1+t^2)*frobSq g + 2*t*degreeN b g ∧
    degreeN b ((degreeTranslation b t ht).val * g) =
      (1+t^2)*degreeN b g + 2*t*frobSq g := by
  rw [show (degreeTranslation b t ht).val =
      (if b then !![(1:ℝ),t;t,1] else !![1+t,0;0,1-t]) from rfl]
  cases b <;> constructor <;> simp [degreeN,frobSq,Matrix.mul_apply,Fin.sum_univ_two] <;> ring


theorem degreeTranslation_coords (b : Bool) (t : ℝ) (ht : |t| < 1)
    (g : RealMatˣ) (hp : 0 < g.val.det) :
    let y := realClass (degreeTranslation b t ht) * realClass g
    let r := degreeR (realClass g)
    let x := degreeX b (realClass g)
    let q := 1+2*x*t+(1-r)*t^2
    0 < q ∧ degreeR y = ((1-t^2)*r)/q ∧
      degreeX b y = (x*(1+t^2)+(2-r)*t)/q := by
  intro y r x q
  let G := degreeTranslation b t ht * g
  have hy : y = realClass G := (map_mul realClass _ _).symm
  have hdet : G.val.det = (1-t^2)*g.val.det := by
    rw [show G = degreeTranslation b t ht * g from rfl,Units.val_mul,Matrix.det_mul,
      degreeTranslation_det]
  have ht' : 0 < 1-t^2 := by nlinarith [sq_abs t,abs_nonneg t]
  have hg : 0 < G.val.det := hdet.symm ▸ mul_pos ht' hp
  have hd := (degreeD_pos g).ne'
  have hr : r * degreeD g.val = 4*g.val.det := by
    rw [show r = degreeR (realClass g) from rfl,degreeR_lift,max_eq_left hp.le,div_mul_cancel₀ _ hd]
  have hx : x * degreeD g.val = degreeN b g.val := by
    rw [show x = degreeX b (realClass g) from rfl,degreeX_lift,div_mul_cancel₀ _ hd]
  have hs : degreeD g.val = frobSq g.val + 2*g.val.det := by rw [degreeD,abs_of_pos hp]
  obtain ⟨hF,hN⟩ := degreeTranslation_entries b t ht g.val
  change frobSq G.val = _ at hF
  change degreeN b G.val = _ at hN
  have hq : degreeD G.val = q * degreeD g.val := by
    rw [degreeD,abs_of_pos hg,hdet,hF]
    unfold q
    linear_combination t^2*hr - 2*t*hx - (1+t^2)*hs
  have hq' : 0 < q := pos_of_mul_pos_left (hq ▸ degreeD_pos G) (degreeD_pos g).le
  refine ⟨hq',?_,?_⟩
  · rw [hy,degreeR_lift,max_eq_left hg.le,hdet,hq,
      div_eq_div_iff (mul_ne_zero hq'.ne' hd) hq'.ne']
    linear_combination -q*(1-t^2)*hr
  rw [hy,degreeX_lift,hN,hq,div_eq_div_iff (mul_ne_zero hq'.ne' hd) hq'.ne']
  linear_combination q*t*hr - q*(1+t^2)*hx - 2*t*q*hs

theorem degree_translate (b : Bool) (t : ℝ) (ht : |t| < 1)
    (k : ℕ) (hk : 0 < k) (g : RealPGL) :
    let y := realClass (degreeTranslation b t ht) * g
    let r := degreeR g
    let x := degreeX b g
    degreeR y ^ k * degreeX b y =
      r ^ k * ((x*(1+t^2)+(2-r)*t)*(1-t^2)^k/(1+2*x*t+(1-r)*t^2)^(k+1)) := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective g
  intro y r x
  by_cases hp : 0 < g.val.det
  · obtain ⟨_,ha,hb⟩ := degreeTranslation_coords b t ht g hp
    change degreeR y = (1-t^2)*r/(1+2*x*t+(1-r)*t^2) at ha
    change degreeX b y = (x*(1+t^2)+(2-r)*t)/(1+2*x*t+(1-r)*t^2) at hb
    rw [ha,hb,div_pow,mul_pow,div_mul_div_comm,pow_succ]
    ring
  have hr : r = 0 := by
    change 4 * max g.val.det 0 / degreeD g.val = 0
    simp [max_eq_right (le_of_not_gt hp)]
  have hy : degreeR y = 0 := by
    change degreeR (realClass (degreeTranslation b t ht) * realClass g) = 0
    have hh : 0 < 1-t^2 := by nlinarith [sq_abs t,abs_nonneg t]
    rw [← map_mul,degreeR_lift,Units.val_mul,Matrix.det_mul,degreeTranslation_det,
      max_eq_right (mul_nonpos_of_nonneg_of_nonpos hh.le (le_of_not_gt hp)),mul_zero,zero_div]
  rw [hr,hy,zero_pow hk.ne',zero_mul,zero_mul]

theorem degree_translate_integral (μ : Measure RealPGL) [μ.IsHaarMeasure]
    (k : ℕ) (hk : 0 < k) (b : Bool) (t : ℝ) (ht : |t| < 1) :
    (∫ g, degreeR g ^ k * ((degreeX b g*(1+t^2)+(2-degreeR g)*t)*(1-t^2)^k/
       (1+2*degreeX b g*t+(1-degreeR g)*t^2)^(k+1)) ∂μ) =
      ∫ g, degreeR g ^ k * degreeX b g ∂μ := by
  refine Eq.trans ?_ (integral_mul_left_eq_self (μ:=μ)
    (fun g => degreeR g ^ k * degreeX b g) (realClass (degreeTranslation b t ht)))
  exact integral_congr_ae (Filter.Eventually.of_forall fun g => (degree_translate b t ht k hk g).symm)

end QuadraticTwists.Hilbert.Hecke

