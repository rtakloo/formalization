import HilbertHarmonicTraceTest
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! §22, 5090–5092. Unnormalized Petersson pairings for the two oldform maps. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Filter Matrix
open scoped Classical ComplexConjugate
set_option maxHeartbeats 2400000
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ

def harmonicMobius (A : Mat) (z : ℂ) :=
  ((A 0 0:ℂ)*z+A 0 1)/((A 1 0:ℂ)*z+A 1 1)

def harmonicPetersson (n : ℕ) (f g : ℂ → ℂ) (z : ℂ) :=
  (z.im:ℂ)^(2*(n+1)) * f z * conj (g z)

def harmonicAtkinPoint (p m : ℕ) (b d : ℤ) (z : ℂ) :=
  ((p:ℂ)*z+b)/((p:ℂ)*m*z+(p:ℂ)*d)

def harmonicLowerLaw (m n : ℕ) (g : ℂ → ℂ) : Prop :=
  ∀ A : Mat, A.det = 1 → (m:ℤ) ∣ A 1 0 → ∀ z : ℂ, 0 < z.im →
    g (harmonicMobius A z) = ((A 1 0:ℂ)*z+A 1 1)^(2*(n+1)) * g z

theorem harmonic_petersson_change (n : ℕ) (A : Mat) (det : A.det = 1)
    (z : ℂ) (f g : ℂ → ℂ)
    (law : g (harmonicMobius A z) = ((A 1 0:ℂ)*z+A 1 1)^(2*(n+1)) * g z) :
    harmonicPetersson n f g (harmonicMobius A z) =
      (z.im:ℂ)^(2*(n+1)) *
        (f (harmonicMobius A z) / ((A 1 0:ℂ)*z+A 1 1)^(2*(n+1))) * conj (g z) := by
  let D := (A 1 0:ℂ)*z+A 1 1
  have hd : (A 0 0:ℝ)*A 1 1 - A 0 1*(A 1 0:ℝ) = 1 := by
    rw [Matrix.det_fin_two] at det
    exact_mod_cast det
  have im : (harmonicMobius A z).im = z.im / Complex.normSq D := by
    rw [harmonicMobius,Complex.div_im,← sub_div]
    congr 1
    simp
    linear_combination z.im * hd
  rw [harmonicPetersson,law,im,Complex.ofReal_div,← Complex.mul_conj,map_mul,map_pow,
    div_pow,mul_pow]
  by_cases h : D = 0
  · change (z.im:ℂ)^_ / (D^_ * conj D^_) * _ * (conj D^_ * _) = _ * (_ / D^_) * _
    simp [h]
  have hc : conj D ≠ 0 := by simpa using h
  change (z.im:ℂ)^_ / (D^_ * conj D^_) * _ * (conj D^_ * _) = _ * (_ / D^_) * _
  field_simp
  ring

theorem harmonic_petersson_trace (p m n : ℕ) (b d : ℤ) (bez : (p:ℤ)*d-m*b = 1)
    (f g : ℂ → ℂ) (law : harmonicLowerLaw m n g)
    (μ ν : Measure ℂ) (upper : ∀ᵐ z ∂μ, 0 < z.im)
    (tiles : ν = Measure.sum (fun i => μ.map (harmonicMobius (harmonicTraceRep p m b d i))))
    (int : Integrable (harmonicPetersson n f g) ν) :
    (∫ z, harmonicPetersson n f g z ∂ν) =
      ∫ z, harmonicPetersson n (harmonicPrimeTrace p m n b d f) g z ∂μ := by
  let R := fun i => harmonicMobius (harmonicTraceRep p m b d i)
  have meas (i) : Measurable (R i) := by unfold R harmonicMobius; fun_prop
  rw [tiles] at int ⊢
  have each (i) : Integrable (harmonicPetersson n f g) (μ.map (R i)) :=
    int.mono_measure (Measure.le_sum _ i)
  rw [integral_sum_measure int,tsum_fintype]
  trans ∑ i, ∫ z, harmonicPetersson n f g (R i z) ∂μ
  · exact Finset.sum_congr rfl fun i _ => integral_map (meas i).aemeasurable (each i).aestronglyMeasurable
  rw [← integral_finset_sum _ (f := fun i z => harmonicPetersson n f g (R i z))
    (fun i _ => (each i).comp_measurable (meas i))]
  apply integral_congr_ae
  filter_upwards [upper] with z hz
  rw [harmonicPetersson,← harmonic_trace_sum,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨det,dv⟩ := harmonic_trace_level p m b d bez i
  exact harmonic_petersson_change n _ det z f g (law _ det dv z hz)

theorem harmonic_atkin_petersson (p m n : ℕ) (hp : p.Prime)
    (b d : ℤ) (bez : (p:ℤ)*d-m*b = 1)
    (f g : ℂ → ℂ) (law : harmonicLowerLaw m n g) (z : ℂ) (hz : 0 < z.im) :
    harmonicPetersson n (harmonicAtkinOp p m n b d f) g z =
      (p:ℂ)^(n+1) * harmonicPetersson n f (fun t => g (p*t)) (harmonicAtkinPoint p m b d z) := by
  let A : Mat := !![(p:ℤ),b;m,d]
  have det : A.det = 1 := by simpa [A,Matrix.det_fin_two,mul_comm b] using bez
  let w := harmonicAtkinPoint p m b d z
  have h : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have eq : harmonicMobius A z = (p:ℂ)*w := by
    simp [A,harmonicMobius,w,harmonicAtkinPoint,
      show (p:ℂ)*m*z+p*d = (p:ℂ)*(m*z+d) by ring,mul_div_assoc',mul_div_mul_left _ _ h]
  have change := harmonic_petersson_change n A det z (fun t => f (t / p)) g
    (law A det (dvd_refl _) z hz)
  rw [harmonicPetersson,eq,mul_div_cancel_left₀ _ h,show ((p:ℂ)*w).im = p*w.im by simp,
    Complex.ofReal_mul,Complex.ofReal_natCast,mul_pow] at change
  simp only [mul_div_cancel_left₀ _ h,show A 1 0 = (m:ℤ) from rfl,show A 1 1 = d from rfl,Int.cast_natCast] at change
  change _ = (p:ℂ)^(n+1) * ((w.im:ℂ)^(2*(n+1)) * f w * conj (g (p*w)))
  apply mul_left_cancel₀ (pow_ne_zero (2*(n+1)) h)
  rw [show (p:ℂ)^(2*(n+1)) * ((p:ℂ)^(n+1) *
        ((w.im:ℂ)^(2*(n+1)) * f w * conj (g (p*w)))) =
      (p:ℂ)^(n+1) * ((p:ℂ)^(2*(n+1)) * (w.im:ℂ)^(2*(n+1)) * f w * conj (g (p*w))) by ring,change]
  change (p:ℂ)^(2*(n+1)) * ((z.im:ℂ)^(2*(n+1)) * ((p:ℂ)^(n+1) *
    (((p:ℂ)*m*z+p*d)^(2*(n+1)))⁻¹ * f w) * conj (g z)) = _
  rw [show (p:ℂ)*m*z+p*d = (p:ℂ)*(m*z+d) by ring,mul_pow,_root_.mul_inv_rev]
  rw [div_eq_mul_inv]
  linear_combination ((p:ℂ)^(n+1) * (z.im:ℂ)^(2*(n+1)) * (((m:ℂ)*z+d)^(2*(n+1)))⁻¹ * f w * conj (g z)) * (mul_inv_cancel₀ (pow_ne_zero (2*(n+1)) h))

theorem harmonic_raised_invariant (p m n : ℕ) (hp : p.Prime)
    (f g : ℂ → ℂ) (hf : harmonicLowerLaw (p*m) n f) (hg : harmonicLowerLaw m n g)
    (A : Mat) (det : A.det = 1) (dv : ((p*m:ℕ):ℤ) ∣ A 1 0)
    (z : ℂ) (hz : 0 < z.im) :
    harmonicPetersson n f (fun x => g (p*x)) (harmonicMobius A z) =
      harmonicPetersson n f (fun x => g (p*x)) z := by
  have ne : (A 1 0:ℂ)*z+A 1 1 ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    have hr := congrArg Complex.re h
    simp [hz.ne'] at hi
    simp [hi] at hr
    simp [Matrix.det_fin_two,hi,hr] at det
  have act : g (p*harmonicMobius A z) =
      ((A 1 0:ℂ)*z+A 1 1)^(2*(n+1)) * g (p*z) := by
    obtain ⟨r,hr⟩ := dv
    rw [Nat.cast_mul] at hr
    let B : Mat := !![A 0 0,(p:ℤ)*A 0 1;(m:ℤ)*r,A 1 1]
    have hd : B.det = 1 := by
      rw [Matrix.det_fin_two,hr] at det
      simp [B,Matrix.det_fin_two]
      linear_combination det
    have h := hg B hd (dvd_mul_right _ _) (p*z) (by
      simp only [Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero]
      exact mul_pos (by exact_mod_cast hp.pos) hz)
    have denom : (B 1 0:ℂ)*(p*z)+B 1 1 = (A 1 0:ℂ)*z+A 1 1 := by
      simp [B,hr]
      ring
    unfold harmonicMobius at h ⊢
    rw [denom] at h
    rw [← h,← mul_div_assoc]
    congr 2
    simp [B]
    ring
  rw [harmonic_petersson_change n A det z f _ act,hf A det dv z hz,
    mul_div_cancel_left₀ _ (pow_ne_zero _ ne)]
  rfl

theorem harmonic_trace_orthogonal (p m n : ℕ) (hp : p.Prime)
    (b d : ℤ) (bez : (p:ℤ)*d-m*b = 1)
    (f g : ℂ → ℂ) (law : harmonicLowerLaw m n g)
    (trace : ∀ z : ℂ, 0 < z.im → harmonicPrimeTrace p m n b d f z = 0 ∧
      harmonicPrimeTrace p m n b d (harmonicAtkinOp p m n b d f) z = 0)
    (Γ : Type) [Group Γ] [Countable Γ] [MeasurableSpace Γ]
    [MulAction Γ ℂ] [MeasurableSMul Γ ℂ] (μ : Measure ℂ) [SMulInvariantMeasure Γ ℂ μ]
    (S T : Set ℂ) (hs : IsFundamentalDomain Γ S μ) (ht : IsFundamentalDomain Γ T μ)
    (low : Measure ℂ) (upper : ∀ᵐ z ∂low, 0 < z.im) (pos : ∀ᵐ z ∂μ.restrict S, 0 < z.im)
    (tiles : μ.restrict S = Measure.sum (fun i => low.map (harmonicMobius (harmonicTraceRep p m b d i))))
    (move : (μ.restrict S).map (harmonicAtkinPoint p m b d) = μ.restrict T)
    (int : IntegrableOn (harmonicPetersson n f g) S μ)
    (int' : IntegrableOn (harmonicPetersson n f (fun z => g (p*z))) S μ)
    (hf : harmonicLowerLaw (p*m) n f)
    (action : ∀ γ : Γ, ∀ z : ℂ, γ • z = z ∨
      (0 < z.im ∧ ∃ A : Mat, A.det = 1 ∧ ((p*m:ℕ):ℤ) ∣ A 1 0 ∧ γ • z = harmonicMobius A z)) :
    (∫ z in S, harmonicPetersson n f g z ∂μ) = 0 ∧
    (∫ z in S, harmonicPetersson n f (fun z => g (p*z)) z ∂μ) = 0 := by
  have zero (F : ℂ → ℂ) (hint : Integrable (harmonicPetersson n F g) (μ.restrict S))
      (hz : ∀ z : ℂ, 0 < z.im → harmonicPrimeTrace p m n b d F z = 0) :
      (∫ z in S, harmonicPetersson n F g z ∂μ) = 0 := by
    rw [harmonic_petersson_trace p m n b d bez F g law low _ upper tiles hint]
    apply integral_eq_zero_of_ae
    filter_upwards [upper] with z h
    simp [harmonicPetersson,hz z h]
  refine ⟨zero f int (fun z h => (trace z h).1),?_⟩
  let K := harmonicPetersson n f (fun z => g (p*z))
  let W := harmonicAtkinPoint p m b d
  let F := harmonicAtkinOp p m n b d f
  have meas : Measurable W := by unfold W harmonicAtkinPoint; fun_prop
  have inv (γ : Γ) (z : ℂ) : K (γ • z) = K z := by
    rcases action γ z with eq|⟨hz,A,det,dv,eq⟩
    · rw [eq]
    rw [eq]
    exact harmonic_raised_invariant p m n hp f g hf law A det dv z hz
  have hK : Integrable K ((μ.restrict S).map W) := by
    rw [show (μ.restrict S).map W = μ.restrict T from move]
    exact (hs.integrableOn_iff ht inv).mp int'
  have eq : (fun z => (p:ℂ)^(n+1) * K (W z)) =ᵐ[μ.restrict S] harmonicPetersson n F g :=
    pos.mono fun z h => (harmonic_atkin_petersson p m n hp b d bez f g law z h).symm
  have intF := ((hK.comp_measurable meas).const_mul ((p:ℂ)^(n+1))).congr eq
  apply mul_left_cancel₀ (pow_ne_zero (n+1) (show (p:ℂ) ≠ 0 by exact_mod_cast hp.ne_zero))
  rw [mul_zero,hs.setIntegral_eq ht inv,← move,integral_map meas.aemeasurable hK.aestronglyMeasurable,
    ← integral_const_mul,integral_congr_ae eq]
  exact zero F intF (fun z h => (trace z h).2)

end QuadraticTwists.Hilbert.Hecke
