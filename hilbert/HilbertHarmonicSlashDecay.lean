import HilbertHarmonicEffectiveGamma
import Mathlib.Analysis.Complex.Periodic

/-! §22, 5092–5093. Integral periods and exponential cusp estimates. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Matrix Filter
open scoped Classical Topology
local notation "Forms" => ({z : ℂ // 0 < Complex.im z} → ℂ)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ
local notation "extU" => harmonicUpperExtension
set_option maxHeartbeats 2500000

def harmonicCuspTransform (n : ℕ) (f : Forms) (A : Mat) (z : ℂ) : ℂ :=
  if 0 < z.im then extU f (harmonicMobius A z) / ((A 1 0:ℂ)*z+A 1 1)^(2*(n+2))
  else 0

theorem harmonic_slash_translate (L : ℕ) (A : Mat) (det : A.det = 1) :
    ∃ B : Mat, B.det = 1 ∧ B 1 0 = -(L:ℤ) * A 1 0 ^ 2 ∧
    ∀ z : ℂ, 0 < z.im →
      harmonicMobius A (z+L) = harmonicMobius B (harmonicMobius A z) ∧
      (A 1 0:ℂ)*(z+L)+A 1 1 =
        ((B 1 0:ℂ)*harmonicMobius A z+B 1 1)*((A 1 0:ℂ)*z+A 1 1) := by
  let T : Mat := !![1,L;0,1]
  have ht : T.det = 1 := by simp [T,det_fin_two]
  let B := A * T * adjugate A
  have eq : B * A = A * T := by
    rw [show B = A * T * adjugate A from rfl,Matrix.mul_assoc,adjugate_mul,det,one_smul,mul_one]
  refine ⟨B,by simp [B,det_mul,det,ht,det_adjugate],?_,?_⟩
  · simp [B,T,Matrix.mul_apply,Fin.sum_univ_two,adjugate_fin_two]
    ring
  intro z hz
  obtain ⟨ne,pos⟩ := harmonic_gamma_upper A det z hz
  have tr : harmonicGammaMap T z = z + L := by simp [harmonicGammaMap,hz,harmonicMobius,T]
  have hz' : 0 < (z+L).im := by simpa using hz
  constructor
  · have e := congrArg (fun M => harmonicGammaMap M z) eq
    change harmonicGammaMap (B*A) z = harmonicGammaMap (A*T) z at e
    rw [harmonic_gamma_mul B A det,harmonic_gamma_mul A T ht,tr] at e
    simpa only [harmonicGammaMap,if_pos hz,if_pos hz',if_pos pos] using e.symm
  calc
    _ = ((A*T) 1 0:ℂ)*z+(A*T) 1 1 := by
      simp [Matrix.mul_apply,Fin.sum_univ_two,T]
      ring
    _ = _ := by
      rw [← eq,harmonicMobius]
      simp only [Matrix.mul_apply,Fin.sum_univ_two,Int.cast_add,Int.cast_mul]
      field_simp
      ring

theorem harmonic_transform_periodic (L n : ℕ) (f : Forms) (hf : f ∈ harmonicCuspSubspace L n)
    (A : Mat) (det : A.det = 1) :
    Function.Periodic (harmonicCuspTransform n f A) ((L:ℝ):ℂ) := by
  obtain ⟨B,db,entry,rel⟩ := harmonic_slash_translate L A det
  have dv : (L:ℤ) ∣ B 1 0 := by rw [entry,neg_mul]; exact dvd_neg.mpr (dvd_mul_right _ _)
  intro z
  rw [Complex.ofReal_natCast]
  by_cases hz : 0 < z.im
  · have hz' : 0 < (z+L).im := by simpa using hz
    have pos := (harmonic_gamma_upper A det z hz).2
    have ne := (harmonic_gamma_upper B db _ pos).1
    simp only [harmonicCuspTransform,if_pos hz,if_pos hz',(rel z hz).1,(rel z hz).2,
      hf.2.1 B db dv _ pos,mul_pow]
    exact mul_div_mul_left _ _ (pow_ne_zero _ ne)
  simp [harmonicCuspTransform,hz]

theorem harmonic_transform_holomorphic (L n : ℕ) (f : Forms) (hf : f ∈ harmonicCuspSubspace L n)
    (A : Mat) (det : A.det = 1) (z : ℂ) (hz : 0 < z.im) :
    DifferentiableAt ℂ (harmonicCuspTransform n f A) z := by
  obtain ⟨ne,pos⟩ := harmonic_gamma_upper A det z hz
  have up : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have dm : DifferentiableAt ℂ (harmonicMobius A) z := by
    unfold harmonicMobius
    fun_prop (disch := exact ne)
  have df := (hf.1 _ pos).differentiableAt (up.mem_nhds pos)
  have den : DifferentiableAt ℂ (fun w : ℂ => ((A 1 0:ℂ)*w+A 1 1)^(2*(n+2))) z := by fun_prop
  apply ((df.comp z dm).div den (pow_ne_zero _ ne)).congr_of_eventuallyEq
  filter_upwards [up.mem_nhds hz] with w hw
  exact if_pos hw


theorem harmonic_transform_decay (L n : ℕ) (hL : 0 < L) (f : Forms)
    (hf : f ∈ harmonicCuspSubspace L n) (A : Mat) (det : A.det = 1) :
    ∃ t C Y : ℝ, 0 < t ∧ ∀ z : ℂ, Y ≤ z.im →
      ‖extU f (harmonicMobius A z) / ((A 1 0:ℂ)*z+A 1 1)^(2*(n+2))‖ ≤
        C * Real.exp (-(t*z.im)) := by
  have pos : ∀ᶠ z in comap Complex.im atTop, 0 < z.im := by
    apply eventually_comap.mpr
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy z hz
    exact hz.symm ▸ hy
  have lim : Tendsto (harmonicCuspTransform n f A) (comap Complex.im atTop) (𝓝 0) := by
    apply (hf.2.2 A det).congr'
    filter_upwards [pos] with z hz
    exact (if_pos hz).symm
  have hol := pos.mono (harmonic_transform_holomorphic L n f hf A det)
  have lp : 0 < (L:ℝ) := by exact_mod_cast hL
  have ho := Function.Periodic.exp_decay_of_zero_at_inf lp
    (harmonic_transform_periodic L n f hf A det) hol lim
  obtain ⟨C,hC⟩ := ho.bound
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (eventually_comap.mp (pos.and hC))
  refine ⟨2*Real.pi / L,C,Y,by positivity,?_⟩
  intro z hz
  obtain ⟨hz',bd⟩ := hY z.im hz z rfl
  rw [harmonicCuspTransform,if_pos hz',Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at bd
  rw [show -(2*Real.pi / L * z.im) = -2 * Real.pi * z.im / L by ring]
  exact bd

end QuadraticTwists.Hilbert.Hecke
