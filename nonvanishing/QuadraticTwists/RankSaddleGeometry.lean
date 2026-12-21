import QuadraticTwists.SaddleGeometry
import QuadraticTwists.RankAngular
import QuadraticTwists.RankCandidateSum

/-! # The local saddle of a differentiated candidate, §21.1

The geometry of a candidate — its frequencies, its curvature and its
stationary point — involves no weight, so it is taken over unchanged
from §6.  Only the normalized integral, the value at the saddle and the
radial profile carry the differentiated weights.
-/
noncomputable section
namespace QuadraticTwists.SaddleGeometry.Rank
open Real Arithmetic Arithmetic.Sieve DoublePoisson SaddleSum SaddleCut
open SaddleGeometry
open Arithmetic.RankKernel (V)
open Arithmetic.Joint.LogTilt.RankProfile (T)
open scoped Classical

/-- The two differentiated weights at the stationary point. -/
def weights (J : Instance) (j l : ℕ) (ν : ℝ) (u Q Z : ℕ) (t : Triple) : ℂ :=
  ((V J j (u * mStar ν Q Z t) * V J l (nStar ν Q Z t) : ℝ):ℂ)

def normalized (J : Instance) (j l : ℕ) (Q u v : ℕ) (t : Triple) (b : Grid) :=
  Frequency.integral (Frequency.Rank.window J j l u b) (C v t b)
    (A Q t b) (B' Q t b) (K J-1) / 2

def value (J : Instance) (j l : ℕ) (Q u v : ℕ) (t : Triple) (b : Grid) :=
  (Dyadic.box b (point J Q v t) : ℂ) * weights J j l (K J-1) u Q (Q^2*v) t

variable {J : Instance} {j l : ℕ} {Q u v : ℕ} {t : Triple} {b : Grid} {B : ℝ}

theorem normalization (J : Instance) (hT : 1 ≤ T J) (j l : ℕ) (hu : 0 < u)
    (Q v : ℕ) (t : Triple) (b : Grid) :
    CandidateSum.Rank.piece J j l Q u v t b =
      ((√(M b*N b)/π:ℝ):ℂ)*normalized J j l Q u v t b := by
  unfold CandidateSum.Rank.piece
  rw [Frequency.Rank.log_all J hT j l hu]
  rw [freq_eq,freq_eq,show (Petersson.order J:ℝ) = K J-1 by linarith [Petersson.order_eq J]]
  unfold normalized C A B' M N
  rw [show √(Dyadic.scale b.1*Dyadic.scale b.2)/(2*π) =
      √(Dyadic.scale b.1*Dyadic.scale b.2)/π/2 by ring]
  push_cast
  ring

/-- The radial amplitude of a differentiated candidate. -/
def amp (J : Instance) (j l u : ℕ) (b : Grid) :=
  Angular.Rank.amp J j l u (fun p => (Dyadic.box b p : ℂ)) (M b) (N b)

theorem evaluation (ht : Candidate (Q^2*v) t) (J : Instance) (j l u : ℕ)
    (b : Grid) :
    amp J j l u b ((K J-1)/Δ Q v t b) (center Q t b) = value J j l Q u v t b := by
  obtain ⟨ha,hb⟩ := arguments ht J b
  rw [amp,Angular.Rank.amp,ha,hb]
  rfl

def LocalData (B : ℝ) (J : Instance) (j l : ℕ) (Q u v : ℕ) (t : Triple) (b : Grid) :=
  FourierData B (K J) (K J-1) (C v t b) (U Q t b) (Δ Q v t b) (signOf t)
    (normalized J j l Q u v t b) (value J j l Q u v t b)

def build (ht : Candidate (Q^2*v) t) (ha : Active B (K J) Q v t b)
    (h : LocalData B J j l Q u v t b) : Piece B (K J) (K J-1) Q (Q^2*v) t where
  M := M b
  N := N b
  C := C v t b
  U := U Q t b
  d := Δ Q v t b
  L := length Q t b
  I := normalized J j l Q u v t b
  w := value J j l Q u v t b
  pM := pm b
  pN := pn b
  scale := rfl
  geometry := geom ht b
  lo := ha.1
  up := ha.2
  data := h

/-- **Each retained differentiated box is either a local saddle or
negligible.** -/
theorem local_of_estimates {S : ℝ} (hT : 1 ≤ T J) (ht : Candidate (Q^2*v) t)
    (hu : 0 < u) (hB : 4 ≤ B) (hS : 0 ≤ S) (hk : 2 ≤ K J)
    (hh : S*(1+CandidateSum.bound)/unitCost B ≤ K J)
    (ha : Active B (K J) Q v t b → Nonempty (LocalData B J j l Q u v t b))
    (hi : ¬ Active B (K J) Q v t b →
      ‖CandidateSum.Rank.piece J j l Q u v t b‖ ≤ S*K J^(-(5:ℝ))) (ξ : ℝ) :
    CandidateBoxes.Local B (K J) Q (Q^2*v) t (CandidateSum.boxes J Q v ξ t).card
      (CandidateSum.Rank.piece J j l Q u v t b) (value J j l Q u v t b) := by
  by_cases he : Active B (K J) Q v t b
  · obtain ⟨d⟩ := ha he
    exact Or.inl ⟨build ht he d,(normalization J hT j l hu Q v t b).symm,rfl⟩
  · exact CandidateBoxes.inactive (by linarith) hS J ξ ht hh
      (by rw [value, off_support hk hB ht he,Complex.ofReal_zero,zero_mul]) (hi he)

open MeasureTheory Set
open scoped ContDiff

theorem as_angular (J : Instance) (hT : 1 ≤ T J) (j l : ℕ) (hu : 0 < u)
    (hv : 0 < v) (Q : ℕ) (t : Triple) (b : Grid) :
    normalized J j l Q u v t b =
      ∫ z : ℝ, ∫ w in Set.Ioi (0:ℝ), amp J j l u b w z *
        ∫ r in -π..π, Saddle.wave
          (Angular.phase (Petersson.order J) v t.1 Q t.2.1 t.2.2 (M b) (N b) w z r) := by
  have hs : ContDiff ℝ ∞ (fun p => (Dyadic.box b p:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Dyadic.partition.smooth b)
  have ht : tsupport (fun p => (Dyadic.box b p:ℂ)) ⊆ tsupport (Dyadic.box b) := by
    apply closure_mono
    exact fun p hp h => hp (by simp [h])
  have hm := pm b
  have hn := pn b
  have he := Angular.Rank.transform_angular J hT j l hu hv t.1 Q _ hs
    ((Dyadic.partition.compact b).of_isClosed_subset (isClosed_tsupport _) ht)
    (ht.trans (Dyadic.partition.quadrant b)) t.2.1 t.2.2 hm hn
  apply mul_left_cancel₀
    (show ((√(M b*N b)/π:ℝ):ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr (by positivity))
  rw [← normalization J hT j l hu]
  exact he

/-- The radial profile of a differentiated candidate. -/
def profile (J : Instance) (j l : ℕ) (Q u : ℕ) (t : Triple) (b : Grid) (w h : ℝ) :=
  (jacobian h:ℂ) * amp J j l u b w (offset (center Q t b) h)

theorem profile_zero (ht : Candidate (Q^2*v) t) (J : Instance) (j l u : ℕ)
    (b : Grid) :
    profile J j l Q u t b ((K J-1)/Δ Q v t b) 0 = value J j l Q u v t b := by
  simp only [profile,jacobian,offset,zero_div,Real.arsinh_zero,mul_zero,add_zero,
    zero_pow (by decide : (2:ℕ) ≠ 0),Real.sqrt_one,inv_one,Complex.ofReal_one,one_mul]
  exact evaluation ht J j l u b

/-- **The differentiated candidate integral in quadratic coordinates.** -/
theorem as_quadratic (J : Instance) (hT : 1 ≤ T J) (j l : ℕ)
    (ht : Candidate (Q^2*v) t) (hu : 0 < u) (b : Grid) :
    normalized J j l Q u v t b =
      ∫ h : ℝ, ∫ w in Set.Ioi (0:ℝ), profile J j l Q u t b w h *
        ∫ r in -π..π, Saddle.wave (quadratic J Q v t b w h r) := by
  rw [as_angular J hT j l hu (v_pos ht),offset_substitution (center Q t b)]
  simp_rw [phase_eq ht,← integral_const_mul,profile,mul_assoc]

end QuadraticTwists.SaddleGeometry.Rank
