import QuadraticTwists.SimpleZeroLength
import QuadraticTwists.Cost

/-! §21.1. Insertion of two varying smooth coefficient sequences into
the differentiated aggregate trace at length X=(Kq)^a. The aggregate
estimate itself is a remaining obligation. The two power savings are
uniform in the discriminant and independent of the local test. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve TraceError Cost Aggregate Filter Topology Finset Real

def insertionError (S : Finset ℕ) (γ x y E : ℕ → ℝ) (X F : ℝ) :=
  ∑ r ∈ indices (F*X^2), (∑ s ∈ S, γ s * rawCoeff x y X s r) * E r

theorem insertionBound {I : Instance} {X t D F M G W : ℝ}
    {S : Finset ℕ} {γ x y E : ℕ → ℝ} (ht : 0 < t) (hD : 0 < D)
    (hd : ∀ n : ℕ, 0 < n → tau n ≤ D * (n:ℝ)^t)
    (hF : 1 ≤ F) (hM : 0 < M) (hG : 0 < G)
    (hx : ∀ n, |x n| ≤ M*K I^t) (hy : ∀ n, |y n| ≤ M*K I^t)
    (hxs : ∀ n, n ∉ indices X → x n = 0) (hys : ∀ n, n ∉ indices X → y n = 0)
    (hg : ∑ s ∈ S, |γ s| * √(s:ℝ) ≤ G)
    (hr : F*X^2 ≤ K I) (hX : 0 < X) (hxk : X ≤ K I)
    (he : weighted (F*X^2) E ≤
      W*K I^(-(1/3:ℝ)+t) * (I.D.q:ℝ)^(2/3:ℝ) * √(F*X^2)) :
    |insertionError S γ x y E X F| ≤
      (M^2 * D * zetaBound t * G * W * √F) *
      K I ^ (-(1/3:ℝ)+5*t) * (I.D.q:ℝ)^(2/3:ℝ) * X := by
  have hk := zero_lt_one.trans (weight_gt I)
  have hz := zeta_nonneg t
  have hF' : 0 < F := by linarith
  let Z := (M*K I^t)^2 * (D*K I^t) * (K I^t*zetaBound t) * G
  have hw : 0 ≤ Z := by unfold Z; positivity
  have ha : ∀ r ∈ indices (F*X^2),
      |∑ s ∈ S, γ s * rawCoeff x y X s r| ≤ Z / √(r:ℝ) := by
    intro r hi
    have hp : 0 < r := (mem_Icc.mp hi).1
    have hl : (r:ℝ) ≤ K I := (le_index hi (by positivity)).trans hr
    simp_rw [regroup hp hxs hys]
    exact grouped_bound ht hD hd hp hl hX hxk (by positivity) hx hy hg
  refine (insertion ha).trans ((mul_le_mul_of_nonneg_left he hw).trans_eq ?_)
  have heq : K I ^ (-(1/3:ℝ)+5*t) = K I ^ (-(1/3:ℝ)+t) * (K I ^ t)^4 := by
    rw [← Real.rpow_mul_natCast hk.le, ← Real.rpow_add hk]
    push_cast
    ring_nf
  unfold Z
  rw [Real.sqrt_mul hF'.le,Real.sqrt_sq hX.le,heq]
  ring

variable (J : ℕ → Instance) {δ m a F : ℝ}
    (hd : 0 ≤ δ) (hm : 0 < m) (ha : 0 < a) (ha' : a < Residue.length δ)
    (hF : 1 ≤ F)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ m*K (J k)^δ)

def X (I : Instance) (a : ℝ) := (K I * I.D.q)^a

def Fits (I : Instance) (η R : ℝ) :=
  1 ≤ R ∧ (I.D.q:ℝ)^2 * R ≤ K I^(1-η) ∧
    (I.D.q:ℝ)^(4/3:ℝ) * R ≤ K I^((2/3:ℝ)-η)

/-- This intermediate estimate must be derived separately from the
differentiated trace. It does not involve any mollifier coefficients. -/
def TraceBound (E : ℕ → ℕ → ℝ) :=
  ∀ η t : ℝ, 0 < η → 0 < t → ∃ W : ℝ, 0 < W ∧ ∀ᶠ k in atTop,
    ∀ R : ℝ, Fits (J k) η R → weighted R (E k) ≤
      W*K (J k)^(-(1/3:ℝ)+t) * ((J k).D.q:ℝ)^(2/3:ℝ) * √R

include hd hm ha ha' hF hw hq

theorem fits :
    ∃ θ η : ℝ, 0 < θ ∧ θ < (1-2*δ)/3 ∧ 0 < η ∧ ∀ᶠ k in atTop,
      let I := J k
      0 < X I a ∧ X I a ≤ K I^θ ∧ X I a ≤ K I ∧ F*(X I a)^2 ≤ K I ∧
        Fits I η (F*(X I a)^2) := by
  obtain ⟨θ,h₁,h₂⟩ := exists_between (short hd ha')
  have hθ : 0 < θ := by nlinarith
  let η := ((1-2*δ)/3-θ)/2
  have hη : 0 < η := by unfold η; linarith
  refine ⟨θ,η,hθ,h₂,hη,?_⟩
  have hsq := fit hm hF (by norm_num : (0:ℝ)<2)
    (show δ*2+2*θ < 1-η by unfold η; linarith)
  have hfr := fit hm hF (by norm_num : (0:ℝ)<4/3)
    (show δ*(4/3)+2*θ < 2/3-η by unfold η; linarith)
  filter_upwards [hw.eventually hsq,hw.eventually hfr,hw.eventually (ranges hm hF hd hθ h₂),
    upper_power J ∅ hm ha hw hq h₁,hq] with k hs hf hr hx hqk
  let I := J k
  have hq₀ := conductor_ge I.D
  have hx₀ : 1 ≤ X I a := one_le_rpow (one_le_mul_of_one_le_of_one_le (weight_gt _).le hq₀) ha.le
  have hX : X I a ≤ K I^θ := hx
  have hR : F*(X I a)^2 ≤ radius F θ (K I) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hX 2) (by linarith)
  obtain ⟨_,hK,hK',_⟩ := hr _ hq₀ hqk
  have hh := hs _ hq₀ hqk
  rw [Real.rpow_two] at hh
  exact ⟨zero_lt_one.trans_le hx₀,hX,hX.trans hK',hR.trans hK,
    one_le_mul_of_one_le_of_one_le hF (one_le_pow₀ hx₀),
    (mul_le_mul_of_nonneg_left hR (sq_nonneg _)).trans hh,
    (mul_le_mul_of_nonneg_left hR (by positivity)).trans (hf _ hq₀ hqk)⟩

theorem summed_error (E : ℕ → ℕ → ℝ) (hE : TraceBound J E) (hdv : DivisorBound)
    (S : ℕ → Finset ℕ) (γ x y : ℕ → ℕ → ℝ)
    (hg : ∃ G : ℝ, 0 < G ∧ ∀ᶠ j in atTop, ∑ s ∈ S j, |γ j s| * √(s:ℝ) ≤ G)
    (hs : ∀ᶠ j in atTop, ∀ n, n ∉ indices (X (J j) a) → x j n = 0 ∧ y j n = 0)
    (hxy : ∀ t : ℝ, 0 < t → ∃ M : ℝ, 0 < M ∧ ∀ᶠ j in atTop,
      (∀ n, |x j n| ≤ M*K (J j)^t) ∧ (∀ n, |y j n| ≤ M*K (J j)^t)) :
    Tendsto (fun j => insertionError (S j) (γ j) (x j) (y j) (E j) (X (J j) a) F)
      atTop (𝓝 0) := by
  obtain ⟨θ,η,_,hθ,hη,hfit⟩ := fits J hd hm ha ha' hF hw hq
  let ε := (1-2*δ-3*θ)/6
  have he : 0 < ε := by unfold ε; linarith
  have ht : 0 < ε/5 := by positivity
  obtain ⟨M,hM,hc⟩ := hxy (ε/5) ht
  obtain ⟨G,hG,hg'⟩ := hg
  obtain ⟨D,hD,d⟩ := hdv _ ht
  obtain ⟨W,hW,h⟩ := hE η _ hη ht
  let C := M^2 * D * zetaBound (ε/5) * G * W * √F
  have hz := zeta_nonneg (ε/5)
  have hC : 0 ≤ C := by unfold C; positivity
  have hl : Tendsto (fun j => (C*m^(2/3:ℝ))*K (J j)^(-ε)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_rpow_neg_atTop he).comp hw).const_mul (C*m^(2/3:ℝ))
  apply squeeze_zero_norm' _ hl
  filter_upwards [hfit,hq,hg',hc,hs,h] with j hj hqj hgj hwj hs' hw'
  rw [Real.norm_eq_abs]
  obtain ⟨hp,hx,hx',hr,hf⟩ := hj
  have hh := insertionBound ht hD d hF hM hG hwj.1 hwj.2
    (fun n hn => (hs' n hn).1) (fun n hn => (hs' n hn).2) hgj hr hp hx' (hw' _ hf)
  rw [show 5*(ε/5) = ε by ring] at hh
  have hk := zero_lt_one.trans (weight_gt (J j))
  have hu := Real.rpow_le_rpow (Nat.cast_nonneg _) hqj (by norm_num : (0:ℝ) ≤ 2/3)
  apply hh.trans
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hu
    (show 0 ≤ C*K (J j)^(-(1/3:ℝ)+ε) by positivity)) hx hp.le (by positivity)).trans_eq ?_
  rw [Real.mul_rpow hm.le (by positivity),← Real.rpow_mul hk.le]
  have hid : K (J j)^(-ε) =
      K (J j)^(-(1/3:ℝ)+ε)*K (J j)^(δ*(2/3:ℝ))*K (J j)^θ := by
    rw [← Real.rpow_add hk, ← Real.rpow_add hk]
    unfold ε
    ring_nf
  rw [hid]
  ring

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
