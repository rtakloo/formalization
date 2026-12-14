import QuadraticTwists.SaddleCut
import QuadraticTwists.CandidateBoxes
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! # Geometry and normalization of the local saddle at a candidate
All parameters of the local Fourier estimates are specified by the
original data and the retained dyadic box. -/
noncomputable section
namespace QuadraticTwists.SaddleGeometry
open Real Arithmetic Arithmetic.Sieve DoublePoisson SaddleSum SaddleCut
open scoped Classical

abbrev Grid := ℤ × ℤ
def M (b : Grid) := Dyadic.scale b.1
def N (b : Grid) := Dyadic.scale b.2
def C (v : ℕ) (t : Triple) (b : Grid) := Frequency.angular v (M b) (N b) t.1
def A (Q : ℕ) (t : Triple) (b : Grid) := Saddle.freq t.2.1 (M b) t.1 Q
def B' (Q : ℕ) (t : Triple) (b : Grid) := Saddle.freq t.2.2 (N b) t.1 Q
def U (Q : ℕ) (t : Triple) (b : Grid) := √(A Q t b * B' Q t b)
def length (Q : ℕ) (t : Triple) (b : Grid) := 4*π*√(M b*N b)/((t.1:ℝ)*Q)
def Δ (Q v : ℕ) (t : Triple) (b : Grid) := length Q t b * √(y (Q^2*v) t:ℝ)
def center (Q : ℕ) (t : Triple) (b : Grid) := Saddle.z0 (A Q t b) (B' Q t b)
def normalized (J L : Instance) (Q u v : ℕ) (t : Triple) (b : Grid) :=
  Frequency.integral (Frequency.window J L u b) (C v t b) (A Q t b) (B' Q t b) (K J-1) / 2
def value (J L : Instance) (Q u v : ℕ) (t : Triple) (b : Grid) :=
  (Dyadic.box b (point J Q v t) : ℂ) * weights J L (K J-1) u Q (Q^2*v) t

variable {J L : Instance} {Q u v : ℕ} {t : Triple} {b : Grid} {B ξ : ℝ}

theorem pm (b : Grid) : 0 < M b := Dyadic.scale_pos _
theorem pn (b : Grid) : 0 < N b := Dyadic.scale_pos _

theorem freq_eq (a m c q : ℝ) : Frequency.step m c q * a = Saddle.freq a m c q := by
  unfold Frequency.step Saddle.freq
  ring

theorem geom (ht : Candidate (Q^2*v) t) (b : Grid) :
    Saddle.Geometry (C v t b) (U Q t b) (Δ Q v t b) (length Q t b) (x t) (y (Q^2*v) t) := by
  have ha : (x t:ℝ) = t.2.1*(t.2.2:ℝ) := by exact_mod_cast ab_eq ht
  have hy : (y (Q^2*v) t:ℝ) = v*(Q:ℝ)^2 - t.2.1*(t.2.2:ℝ) := by
    rw [y,Nat.cast_sub ht.2.2.1.le,Nat.cast_mul,Nat.cast_pow,ha,mul_comm ((Q:ℝ)^2)]
  have hx' := Nat.cast_pos (α:=ℝ) |>.mpr (x_pos ht)
  have hy' := Nat.cast_pos (α:=ℝ) |>.mpr (y_pos ht)
  rw [ha] at hx' ⊢
  unfold Δ
  rw [hy] at hy' ⊢
  exact Saddle.geometry (Nat.cast_pos.mpr ht.1) (Nat.cast_pos.mpr (q_pos ht))
    (pm b) (pn b) (Nat.cast_pos.mpr (v_pos ht)) hx' hy'

theorem delta_pos (ht : Candidate (Q^2*v) t) (b : Grid) : 0 < Δ Q v t b :=
  (Saddle.arcData (geom ht b) (sign_choice t)).pd

theorem arguments (ht : Candidate (Q^2*v) t) (J : Instance) (b : Grid) :
    Angular.X (M b) ((K J-1)/Δ Q v t b) (center Q t b) = (point J Q v t).1 ∧
    Angular.Y (N b) ((K J-1)/Δ Q v t b) (center Q t b) = (point J Q v t).2 :=
  Saddle.stationary_arguments (a:=t.2.1) (b:=t.2.2) (geom ht b) rfl (pm b) (pn b)
    (Nat.cast_pos.mpr ht.1) (Nat.cast_pos.mpr (q_pos ht)) (by exact_mod_cast ht.2.1)

theorem normalization (hu : 0 < u) (J L : Instance) (Q v : ℕ) (t : Triple) (b : Grid) :
    CandidateSum.piece J L Q u v t b =
      ((√(M b*N b)/π:ℝ):ℂ)*normalized J L Q u v t b := by
  unfold CandidateSum.piece
  rw [Frequency.log_all J L hu]
  rw [freq_eq,freq_eq,show (Petersson.order J:ℝ) = K J-1 by linarith [Petersson.order_eq J]]
  unfold normalized C A B' M N
  rw [show √(Dyadic.scale b.1*Dyadic.scale b.2)/(2*π) =
      √(Dyadic.scale b.1*Dyadic.scale b.2)/π/2 by ring]
  push_cast
  ring

theorem evaluation (ht : Candidate (Q^2*v) t) (hu : 0 < u)
    (J L : Instance) (b : Grid) :
    Angular.amp J L u (fun p => (Dyadic.box b p : ℂ))
      (M b) (N b) ((K J-1)/Δ Q v t b) (center Q t b) = value J L Q u v t b := by
  obtain ⟨hm,hn⟩ := positive ht J
  obtain ⟨ha,hb⟩ := arguments ht J b
  rw [Angular.amp,ha,hb,Kernel.vr_eq J (mul_pos (Nat.cast_pos.mpr hu) hm),Kernel.vr_eq L hn]
  rfl

theorem radial_support {w z : ℝ} (hw : 0 < w)
    (hb : Dyadic.box b (Angular.X (M b) w z,Angular.Y (N b) w z) ≠ 0) :
    1/2 < w ∧ w < 2 := by
  have he (m : ℤ) (a : ℝ) (hx : Dyadic.cut m (Dyadic.scale m*w*exp a) ≠ 0) :
      1/2 < w*exp a ∧ w*exp a < 2 := by
    obtain ⟨h₁,h₂⟩ := Dyadic.cut_support hx
    rw [mul_assoc] at h₁ h₂
    rw [← mul_one_div] at h₁
    exact ⟨lt_of_mul_lt_mul_left h₁ (Dyadic.scale_pos m).le,
      lt_of_mul_lt_mul_left h₂ (Dyadic.scale_pos m).le⟩
  obtain ⟨h₁,h₂⟩ := he b.1 z (left_ne_zero_of_mul hb)
  obtain ⟨h₃,h₄⟩ := he b.2 (-z) (right_ne_zero_of_mul hb)
  have h : w*exp z*(w*exp (-z)) = w^2 := by
    rw [mul_mul_mul_comm,← exp_add,add_neg_cancel,exp_zero,mul_one,sq]
  have hp := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h₁.le h₃ (by positivity) (by positivity)
  have hq := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h₂.le h₄ (by positivity) (by positivity)
  rw [h] at hp hq
  constructor <;> nlinarith

theorem near (hk : 2 ≤ K J) (ht : Candidate (Q^2*v) t)
    (hb : Dyadic.box b (point J Q v t) ≠ 0) :
    K J ≤ 4*Δ Q v t b ∧ Δ Q v t b ≤ 2*K J := by
  have hd := delta_pos ht b
  have hn : 0 < K J-1 := by linarith
  obtain ⟨ha,hb'⟩ := arguments ht J b
  have h : (Angular.X (M b) ((K J-1)/Δ Q v t b) (center Q t b),
      Angular.Y (N b) ((K J-1)/Δ Q v t b) (center Q t b)) = point J Q v t :=
    Prod.ext ha hb'
  rw [← h] at hb
  obtain ⟨h₁,h₂⟩ := radial_support (div_pos hn hd) hb
  rw [lt_div_iff₀ hd] at h₁
  rw [div_lt_iff₀ hd] at h₂
  constructor <;> linarith

def Active (B k : ℝ) (Q v : ℕ) (t : Triple) (b : Grid) :=
  k ≤ B*Δ Q v t b ∧ Δ Q v t b ≤ B*k

theorem off_support (hk : 2 ≤ K J) (hB : 4 ≤ B) (ht : Candidate (Q^2*v) t)
    (hn : ¬ Active B (K J) Q v t b) : Dyadic.box b (point J Q v t) = 0 := by
  by_contra h
  obtain ⟨h₁,h₂⟩ := near hk ht h
  exact hn ⟨h₁.trans (mul_le_mul_of_nonneg_right hB (delta_pos ht b).le),
    h₂.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))⟩

def LocalData (B : ℝ) (J L : Instance) (Q u v : ℕ) (t : Triple) (b : Grid) :=
  FourierData B (K J) (K J-1) (C v t b) (U Q t b) (Δ Q v t b) (signOf t)
    (normalized J L Q u v t b) (value J L Q u v t b)

def build (ht : Candidate (Q^2*v) t) (ha : Active B (K J) Q v t b)
    (h : LocalData B J L Q u v t b) : Piece B (K J) (K J-1) Q (Q^2*v) t where
  M := M b
  N := N b
  C := C v t b
  U := U Q t b
  d := Δ Q v t b
  L := length Q t b
  I := normalized J L Q u v t b
  w := value J L Q u v t b
  pM := pm b
  pN := pn b
  scale := rfl
  geometry := geom ht b
  lo := ha.1
  up := ha.2
  data := h

theorem local_of_estimates {T : ℝ} (ht : Candidate (Q^2*v) t)
    (hu : 0 < u) (hB : 4 ≤ B) (hT : 0 ≤ T) (hk : 2 ≤ K J)
    (hh : T*(1+CandidateSum.bound)/unitCost B ≤ K J)
    (ha : Active B (K J) Q v t b → Nonempty (LocalData B J L Q u v t b))
    (hi : ¬ Active B (K J) Q v t b →
      ‖CandidateSum.piece J L Q u v t b‖ ≤ T*K J^(-(5:ℝ))) (ξ : ℝ) :
    CandidateBoxes.Local B (K J) Q (Q^2*v) t (CandidateSum.boxes J Q v ξ t).card
      (CandidateSum.piece J L Q u v t b) (value J L Q u v t b) := by
  by_cases he : Active B (K J) Q v t b
  · obtain ⟨d⟩ := ha he
    exact Or.inl ⟨build ht he d,(normalization hu J L Q v t b).symm,rfl⟩
  · exact CandidateBoxes.inactive (by linarith) hT J ξ ht hh
      (by rw [value, off_support hk hB ht he,Complex.ofReal_zero,zero_mul]) (hi he)

open MeasureTheory Set
open scoped ContDiff

def amp (J L : Instance) (u : ℕ) (b : Grid) :=
  Angular.amp J L u (fun p => (Dyadic.box b p : ℂ)) (M b) (N b)

theorem as_angular (hu : 0 < u) (hv : 0 < v) (J L : Instance) (Q : ℕ)
    (t : Triple) (b : Grid) :
    normalized J L Q u v t b =
      ∫ z : ℝ, ∫ w in Set.Ioi (0:ℝ), amp J L u b w z *
        ∫ r in -π..π, Saddle.wave
          (Angular.phase (Petersson.order J) v t.1 Q t.2.1 t.2.2 (M b) (N b) w z r) := by
  have hs : ContDiff ℝ ∞ (fun p => (Dyadic.box b p:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Dyadic.partition.smooth b)
  have ht : tsupport (fun p => (Dyadic.box b p:ℂ)) ⊆ tsupport (Dyadic.box b) := by
    apply closure_mono
    exact fun p hp h => hp (by simp [h])
  have hm := pm b
  have hn := pn b
  have he := Angular.transform_angular J L hu hv t.1 Q _ hs
    ((Dyadic.partition.compact b).of_isClosed_subset (isClosed_tsupport _) ht)
    (ht.trans (Dyadic.partition.quadrant b)) t.2.1 t.2.2 hm hn
  apply mul_left_cancel₀ (show ((√(M b*N b)/π:ℝ):ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr (by positivity))
  rw [← normalization hu]
  exact he

def offset (x h : ℝ) := x + 2 * Real.arsinh (h/2)
def jacobian (h : ℝ) := (√(1+(h/2)^2))⁻¹

theorem offset_inv (x h : ℝ) : 2*sinh ((offset x h-x)/2) = h := by
  rw [offset,add_sub_cancel_left,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.sinh_arsinh,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem offset_derivative (x h : ℝ) : HasDerivAt (offset x) (jacobian h) h := by
  have hd : HasDerivAt (fun s : ℝ => s/2) (1/2) h := (hasDerivAt_id' h).div_const 2
  convert (((Real.hasDerivAt_arsinh (h/2)).comp h hd).const_mul 2).const_add x using 1
  unfold jacobian
  ring

theorem offset_substitution (x : ℝ) (f : ℝ → ℂ) :
    (∫ z : ℝ, f z) = ∫ h : ℝ, (jacobian h:ℂ) * f (offset x h) := by
  have hg : offset x '' Set.univ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    refine ⟨2*sinh ((z-x)/2),Set.mem_univ _,?_⟩
    rw [offset,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.arsinh_sinh]
    ring
  have hi : Set.InjOn (offset x) Set.univ :=
    fun h₁ _ h₂ _ he => by rw [← offset_inv x h₁,he,offset_inv]
  have he := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun h _ => (offset_derivative x h).hasDerivWithinAt) hi f
  rw [hg,setIntegral_univ,setIntegral_univ] at he
  have hj (h : ℝ) : |jacobian h| = jacobian h := abs_of_pos (by unfold jacobian; positivity)
  simpa only [hj,Complex.real_smul] using he

theorem sign_A (ht : Candidate (Q^2*v) t) (b : Grid) : 0 < signOf t * A Q t b := by
  have hc := ht.1
  have hq := q_pos ht
  have hm := pm b
  have ha : 0 < signOf t * (t.2.1:ℝ) := by
    have hn := left_ne_zero_of_mul ht.2.1.ne'
    rw [signOf]
    split
    · rw [one_mul]; exact_mod_cast ‹0 < t.2.1›
    · rw [neg_one_mul,neg_pos]; exact_mod_cast (show t.2.1 < 0 by omega)
  rw [A,Saddle.freq,show signOf t * (2*π*t.2.1*M b/(↑t.1*↑Q)) =
    2*π*(signOf t*t.2.1)*M b/(↑t.1*↑Q) by ring]
  positivity

theorem freq_pos (ht : Candidate (Q^2*v) t) (b : Grid) : 0 < A Q t b * B' Q t b := by
  have hc := ht.1
  have hq := q_pos ht
  have hm := pm b
  have hn := pn b
  have hx : 0 < (t.2.1:ℝ)*t.2.2 := by exact_mod_cast ht.2.1
  rw [A,B',Saddle.freq,Saddle.freq,
    show (2*π*t.2.1*M b/(↑t.1*↑Q))*(2*π*t.2.2*N b/(↑t.1*↑Q)) =
      (2*π)^2 * (t.2.1*(t.2.2:ℝ))*M b*N b/(↑t.1*↑Q)^2 by ring]
  positivity

def quadratic (J : Instance) (Q v : ℕ) (t : Triple) (b : Grid) (w h r : ℝ) :=
  w*(C v t b * sin r - 2*signOf t*U Q t b) - (K J-1)*r -
    signOf t * U Q t b * w * h^2

def profile (J L : Instance) (Q u : ℕ) (t : Triple) (b : Grid) (w h : ℝ) :=
  (jacobian h:ℂ) * amp J L u b w (offset (center Q t b) h)

theorem phase_eq (ht : Candidate (Q^2*v) t) (J : Instance) (b : Grid) (w h r : ℝ) :
    Angular.phase (Petersson.order J) v t.1 Q t.2.1 t.2.2 (M b) (N b)
      w (offset (center Q t b) h) r = quadratic J Q v t b w h r := by
  have he := Saddle.quadratic_phase (freq_pos ht b) (sign_A ht b) (sign_choice t)
    (offset (center Q t b) h)
  change A Q t b * exp _ + B' Q t b * exp _ =
    2 * signOf t * U Q t b + signOf t * U Q t b *
      (2 * sinh ((offset (center Q t b) h - center Q t b) / 2))^2 at he
  rw [offset_inv] at he
  change w*(C v t b * sin r - A Q t b * exp (offset (center Q t b) h) -
    B' Q t b * exp (-offset (center Q t b) h)) - (Petersson.order J:ℝ)*r = _
  rw [← sub_add_eq_sub_sub,he,
    show (Petersson.order J:ℝ) = K J-1 by linarith [Petersson.order_eq J],quadratic]
  ring

theorem profile_zero (ht : Candidate (Q^2*v) t) (hu : 0 < u)
    (J L : Instance) (b : Grid) :
    profile J L Q u t b ((K J-1)/Δ Q v t b) 0 = value J L Q u v t b := by
  simp only [profile,jacobian,offset,zero_div,Real.arsinh_zero,mul_zero,add_zero,
    zero_pow (by decide : (2:ℕ) ≠ 0),Real.sqrt_one,inv_one,Complex.ofReal_one,one_mul]
  exact evaluation ht hu J L b

theorem as_quadratic (ht : Candidate (Q^2*v) t) (hu : 0 < u)
    (J L : Instance) (b : Grid) :
    normalized J L Q u v t b =
      ∫ h : ℝ, ∫ w in Set.Ioi (0:ℝ), profile J L Q u t b w h *
        ∫ r in -π..π, Saddle.wave (quadratic J Q v t b w h r) := by
  rw [as_angular hu (v_pos ht),offset_substitution (center Q t b)]
  simp_rw [phase_eq ht,← integral_const_mul,profile,mul_assoc]

end QuadraticTwists.SaddleGeometry
