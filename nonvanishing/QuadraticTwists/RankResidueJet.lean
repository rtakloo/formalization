import QuadraticTwists.DiffTraceTaylor
import QuadraticTwists.RankJetBound
import QuadraticTwists.RankUniform

/-! # The jets of the residue polynomial, §21.1

Below the critical scale the differentiated weight is the residue
polynomial `B` plus a remainder the low line controls.  `B` is a
polynomial of degree at most `j` in `log x / T`, so each application of
the Euler operator lowers the degree and divides by `T`.  That gives
bounds for every jet of `B`, uniform in the instance, which is what the
amplitude of §§6-7 needs below the critical scale.
-/
noncomputable section
namespace QuadraticTwists.DiffTrace.RankResidue
open Real Finset
open Arithmetic.SmoothMellin (E)
open Arithmetic (Instance)
open Arithmetic.Joint.LogTilt.RankProfile (T)

/-- The Euler operator only sees a function near the point. -/
theorem E_iter_congr {g h : ℝ → ℝ} (hgh : ∀ y, 0 < y → g y = h y) :
    ∀ (d : ℕ) {x : ℝ}, 0 < x → E^[d] g x = E^[d] h x := by
  intro d
  induction d with
  | zero => intro x hx; exact hgh x hx
  | succ d ih =>
    intro x hx
    have hev : E^[d] g =ᶠ[nhds x] E^[d] h := by
      filter_upwards [(isOpen_Ioi (a := (0:ℝ))).mem_nhds hx] with y hy using ih hy
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',E,E,hev.deriv_eq]

/-- The residue polynomial in the logarithmic variable. -/
def poly (f : JetSeq) (T : ℝ) (j : ℕ) (x : ℝ) : ℝ := residue j f (Real.log x / T)

theorem poly_zero (f : JetSeq) (T : ℝ) (x : ℝ) : poly f T 0 x = f 0 := by
  simp [poly,residue,convolution,ec]

theorem residue_deriv (j : ℕ) (f : JetSeq) (u : ℝ) :
    HasDerivAt (residue (j+1) f) (-((j:ℝ)+1) * residue j f u) u := by
  have key : ∀ k ∈ range (j+1), HasDerivAt (fun u : ℝ => f k * ec (-u) (j+1-k))
      (-(f k * ec (-u) (j-k))) u := by
    intro k hk
    have hk' : k ≤ j := Nat.le_of_lt_succ (mem_range.mp hk)
    have he : j+1-k = (j-k)+1 := by omega
    rw [he]
    have h₀ : HasDerivAt (fun u : ℝ => (-u)^((j-k)+1))
        ((((j-k)+1 : ℕ):ℝ) * (-u)^(j-k) * (-1)) u := (hasDerivAt_neg u).pow _
    have h := (h₀.div_const ((((j-k)+1).factorial : ℕ):ℝ)).const_mul (f k)
    have hne : (((j-k).factorial : ℕ):ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne1 : ((((j-k)+1 : ℕ)):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hval : -(f k * ec (-u) (j-k))
        = f k * (((((j-k)+1 : ℕ)):ℝ) * (-u)^(j-k) * (-1) / ((((j-k)+1).factorial : ℕ):ℝ)) := by
      have key : ∀ A B : ℝ, A ≠ 0 → B ≠ 0 →
          -(f k * ((-u)^(j-k)/B)) = f k * (A * (-u)^(j-k) * (-1)/(A*B)) := by
        intro A B hA hB
        field_simp
        ring
      simp only [ec,Nat.factorial_succ,Nat.cast_mul]
      exact key _ _ hne1 hne
    rw [hval]
    exact h
  have hlast : HasDerivAt (fun u : ℝ => f (j+1) * ec (-u) (j+1-(j+1))) 0 u := by
    simpa using (hasDerivAt_const u (f (j+1) * ec (0:ℝ) 0))
  have hfun : residue (j+1) f = fun u : ℝ => (((j+1).factorial : ℕ):ℝ) *
      ((∑ k ∈ range (j+1), f k * ec (-u) (j+1-k)) + f (j+1) * ec (-u) (j+1-(j+1))) := by
    funext y
    rw [residue,convolution,Finset.sum_range_succ]
  rw [hfun]
  convert ((HasDerivAt.sum key).add hlast).const_mul ((((j+1).factorial : ℕ)):ℝ) using 1
  rw [residue,convolution,add_zero,Nat.factorial_succ]
  push_cast
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem poly_deriv (f : JetSeq) (T : ℝ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (poly f T (j+1))
      (-((j:ℝ)+1) * residue j f (Real.log x / T) * (x⁻¹/T)) x :=
  (residue_deriv j f (Real.log x / T)).comp x
    ((Real.hasDerivAt_log hx.ne').div_const T)

theorem E_poly (f : JetSeq) {T : ℝ} (hT : 0 < T) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    E (poly f T (j+1)) x = (-((j:ℝ)+1)/T) * poly f T j x := by
  rw [E,(poly_deriv f T j hx).deriv,poly]
  field_simp
  ring

/-- **Each Euler derivative lowers the degree and divides by the tilt.** -/
theorem E_iter_poly (f : JetSeq) {T : ℝ} (hT : 0 < T) :
    ∀ (d j : ℕ) {x : ℝ}, 0 < x →
      E^[d] (poly f T j) x = (-1/T)^d * (j.descFactorial d) * poly f T (j-d) x := by
  intro d
  induction d with
  | zero => intro j x _; simp
  | succ d ih =>
    intro j x hx
    have hev : E^[d] (poly f T j)
        =ᶠ[nhds x] fun y => ((-1/T)^d * (j.descFactorial d)) * poly f T (j-d) y := by
      filter_upwards [(isOpen_Ioi (a := (0:ℝ))).mem_nhds hx] with y hy using by
        rw [ih j hy]
    rw [Function.iterate_succ_apply',E,hev.deriv_eq]
    rcases Nat.eq_zero_or_pos (j-d) with he|he
    · have hd : j.descFactorial (d+1) = 0 := by
        rw [Nat.descFactorial_succ]
        simp [he]
      rw [he] at *
      have h0 : deriv (fun y => ((-1/T)^d * (j.descFactorial d)) * poly f T 0 y) x = 0 := by
        have : (fun y => ((-1/T)^d * (j.descFactorial d)) * poly f T 0 y)
            = fun _ => ((-1/T)^d * (j.descFactorial d)) * f 0 := by
          funext y; rw [poly_zero]
        rw [this,deriv_const]
      rw [h0,hd]
      simp
    · obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
      have hmj : j - (d+1) = m := by omega
      have hc : ((j-d : ℕ):ℝ) = (m:ℝ)+1 := by rw [hm]; push_cast; ring
      have hdf : ((j.descFactorial (d+1) : ℕ):ℝ)
          = ((j-d : ℕ):ℝ) * ((j.descFactorial d : ℕ):ℝ) := by
        rw [Nat.descFactorial_succ]
        push_cast
        ring
      rw [hm, ((poly_deriv f T m hx).const_mul
        ((-1/T)^d * ((j.descFactorial d : ℕ):ℝ))).deriv, hmj, hdf, hc, poly]
      field_simp
      ring

theorem poly_eq (I : Instance) {S : ℝ} (ht : 1 ≤ S) (hK : 2 < Arithmetic.Sieve.K I)
    (j : ℕ) {x : ℝ} (hx : 0 < x) :
    B I S j x = poly (jet (arch (Arithmetic.Sieve.K I) (I.D.q:ℝ) S)) S j x := by
  have hS : S ≠ 0 := by linarith
  have h := B_eq I ht hK j (Real.log x / S)
  rwa [show S * (Real.log x / S) = Real.log x by field_simp,Real.exp_log hx] at h

theorem poly_le {f : JetSeq} {M : ℝ} (hb : ∀ i, |f i| ≤ M * 2^i) {T : ℝ} (hT : 0 < T)
    (j : ℕ) {x : ℝ} (hx : 0 < x) :
    |poly f T j x| ≤ ((j.factorial : ℕ):ℝ) * (M*2^j) * Real.exp (|Real.log x| / T) := by
  have h := JetBound.residue_le hb j (Real.log x / T)
  rwa [abs_div,abs_of_pos hT] at h

/-- **Every jet of the residue polynomial is mild.** -/
theorem E_poly_le {f : JetSeq} {M : ℝ} (hb : ∀ i, |f i| ≤ M * 2^i) {T : ℝ} (hT : 1 ≤ T)
    (d j : ℕ) {x : ℝ} (hx : 0 < x) :
    |E^[d] (poly f T j) x| ≤ ((j.descFactorial d : ℕ):ℝ) * (((j-d).factorial : ℕ):ℝ) *
      (M*2^(j-d)) * Real.exp (|Real.log x| / T) := by
  have hT0 : (0:ℝ) < T := by linarith
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (by simpa using hb 0)
  have hp := poly_le hb hT0 (j-d) hx
  rw [E_iter_poly f hT0 d j hx,abs_mul,abs_mul]
  have h₁ : |(-1/T)^d| ≤ 1 := by
    rw [abs_pow,abs_div,abs_neg,abs_one,abs_of_pos hT0]
    exact pow_le_one₀ (by positivity) ((div_le_one hT0).mpr hT)
  have h₂ : |((j.descFactorial d : ℕ):ℝ)| = ((j.descFactorial d : ℕ):ℝ) :=
    abs_of_nonneg (by positivity)
  have hq : 0 ≤ ((j.descFactorial d : ℕ):ℝ) := by positivity
  have hr : 0 ≤ (((j-d).factorial : ℕ):ℝ) * (M*2^(j-d)) * Real.exp (|Real.log x| / T) := by
    positivity
  rw [h₂]
  calc |(-1/T)^d| * ((j.descFactorial d : ℕ):ℝ) * |poly f T (j-d) x|
      ≤ 1 * ((j.descFactorial d : ℕ):ℝ) *
        ((((j-d).factorial : ℕ):ℝ) * (M*2^(j-d)) * Real.exp (|Real.log x| / T)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right h₁ hq) hp (abs_nonneg _)
          (by positivity)
    _ = _ := by ring

/-- **Every jet of the residue polynomial of the differentiated weight is
mild**, with a constant that precedes the instance. -/
theorem B_jets (st : DiffTrace.StirlingRatio) (j : ℕ) :
    ∃ C : ℕ → ℝ, ∃ K₀ : ℝ, (∀ d, 0 ≤ C d) ∧ ∀ I : Instance,
      K₀ ≤ Arithmetic.Sieve.K I → 1 ≤ T I →
      T I = Real.log (Arithmetic.Sieve.K I * (I.D.q:ℝ)) →
      ∀ (d : ℕ) (x : ℝ), 0 < x → |E^[d] (B I (T I) j) x| ≤ C d * Real.exp (|Real.log x| / T I) := by
  obtain ⟨M,K₀,hM,h⟩ := Arithmetic.RankUniform.jet_arch st
  refine ⟨fun d => ((j.descFactorial d : ℕ):ℝ) * (((j-d).factorial : ℕ):ℝ) * (M*2^(j-d)),
    max K₀ 3,fun d => by positivity,?_⟩
  intro I hk hT hTe d x hx
  obtain ⟨ha,hb⟩ := max_le_iff.mp hk
  have hq : (0:ℝ) < (I.D.q:ℝ) := by exact_mod_cast I.D.positive
  have hjet := h (Arithmetic.Sieve.K I) (I.D.q:ℝ) (T I) ha hq hT hTe
  have he : ∀ y : ℝ, 0 < y → B I (T I) j y
      = poly (jet (arch (Arithmetic.Sieve.K I) (I.D.q:ℝ) (T I))) (T I) j y :=
    fun y hy => poly_eq I hT (by linarith) j hy
  rw [E_iter_congr he d hx]
  exact E_poly_le hjet hT d j hx

end QuadraticTwists.DiffTrace.RankResidue
