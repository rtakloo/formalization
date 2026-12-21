import QuadraticTwists.RankResidueJet

/-! # Every jet of the differentiated weight is mild, §21.1

Above the critical scale the high line bounds each jet of the
differentiated weight by an absolute constant.  Below it the weight is
the residue polynomial plus the remainder of the low line; the
polynomial's jets are mild by `RankResidueJet` and the remainder's are
small.  Splitting the Euler derivatives over that sum needs only that
both pieces are smooth on the positive axis, which the vertical
representation supplies.
-/
noncomputable section
namespace QuadraticTwists.DiffTrace.RankWeight
open Real Set Filter
open Arithmetic.SmoothMellin (E upperAt lowerAt)
open Arithmetic (Instance)
open Arithmetic.Sieve (K)
open Arithmetic.MellinBounds (ell ell_pos)
open Arithmetic.Joint.LogTilt.RankProfile (T)
open scoped ContDiff

/-- The Euler operator preserves smoothness on the positive axis. -/
theorem E_smooth {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    ContDiffOn ℝ ∞ (E f) (Ioi 0) := by
  have hd : ContDiffOn ℝ ∞ (deriv f) (Ioi 0) :=
    hf.deriv_of_isOpen isOpen_Ioi (by simp)
  exact (contDiffOn_id (𝕜 := ℝ)).mul hd

theorem E_iter_smooth {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    ∀ d : ℕ, ContDiffOn ℝ ∞ (E^[d] f) (Ioi 0) := by
  intro d
  induction d with
  | zero => simpa using hf
  | succ d ih => rw [Function.iterate_succ_apply']; exact E_smooth ih

/-- **The Euler derivatives split over a sum.** -/
theorem E_iter_add {f g : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (hg : ContDiffOn ℝ ∞ g (Ioi 0)) :
    ∀ (d : ℕ) {x : ℝ}, 0 < x → E^[d] (fun y => f y + g y) x = E^[d] f x + E^[d] g x := by
  have hsum : ContDiffOn ℝ ∞ (fun y => f y + g y) (Ioi 0) := hf.add hg
  intro d
  induction d with
  | zero => intro x _; rfl
  | succ d ih =>
    intro x hx
    have hev : E^[d] (fun y => f y + g y)
        =ᶠ[nhds x] fun y => E^[d] f y + E^[d] g y := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy using ih hy
    have hdf : DifferentiableAt ℝ (E^[d] f) x :=
      ((E_iter_smooth hf d).differentiableOn (by simp)).differentiableAt
        (isOpen_Ioi.mem_nhds hx)
    have hdg : DifferentiableAt ℝ (E^[d] g) x :=
      ((E_iter_smooth hg d).differentiableOn (by simp)).differentiableAt
        (isOpen_Ioi.mem_nhds hx)
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      Function.iterate_succ_apply',E,E,E,hev.deriv_eq,deriv_add hdf hdg]
    ring

theorem residue_smooth (j : ℕ) (f : JetSeq) : ContDiff ℝ ∞ (residue j f) := by
  have h : ContDiff ℝ ∞ (fun u : ℝ => ∑ k ∈ Finset.range (j+1),
      f k * ((-u)^(j-k) / (((j-k).factorial : ℕ):ℝ))) := by
    exact ContDiff.sum fun k _ =>
      contDiff_const.mul (((contDiff_id (𝕜 := ℝ)).neg.pow (j-k)).div_const _)
  simpa [residue,convolution,ec] using (contDiff_const (c := ((j.factorial : ℕ):ℝ))).mul h

theorem poly_smooth (f : JetSeq) (S : ℝ) (j : ℕ) :
    ContDiffOn ℝ ∞ (RankResidue.poly f S j) (Ioi 0) := by
  intro x hx
  have hx' : (0:ℝ) < x := hx
  exact (((residue_smooth j f).contDiffAt).comp x
    ((Real.contDiffAt_log.mpr hx'.ne').div_const S)).contDiffWithinAt

theorem weight_smooth (I : Instance) {S : ℝ} (ht : 1 ≤ S) (j : ℕ) :
    ContDiffOn ℝ ∞ (weighted I S j 2) (Ioi 0) :=
  fun x hx => (WeightSmooth.weight_two I ht j hx).contDiffWithinAt

theorem remainder_smooth (hs : GaussianShift) (I : Instance) {S : ℝ} (ht : 1 ≤ S)
    (hell : 2 ≤ ell I) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun y => weighted I S j 2 y - B I S j y) (Ioi 0) := by
  have he := move_line (I := I) hs S j (a := -1) (by norm_num) (by linarith)
  simp only [if_pos (by norm_num : (-1:ℝ) < 0)] at he
  rw [he]
  intro x hx
  refine (WeightSmooth.weighted_smoothAt I ht ?_ (by linarith) j hx).contDiffWithinAt
  rw [abs_of_neg (by norm_num : (-1:ℝ) < 0)]
  have hS : 0 < S := by linarith
  rw [div_le_iff₀ hS]
  linarith

theorem B_smooth (I : Instance) {S : ℝ} (ht : 1 ≤ S) (hK : 2 < K I) (j : ℕ) :
    ContDiffOn ℝ ∞ (B I S j) (Ioi 0) :=
  (poly_smooth (jet (arch (K I) (I.D.q:ℝ) S)) S j).congr
    fun x hx => RankResidue.poly_eq I ht hK j hx

/-- **Every jet of the differentiated weight is mild**, with a constant
that precedes the instance. -/
theorem V_jets (st : StirlingRatio) (hs : GaussianShift) (j : ℕ) :
    ∃ C : ℕ → ℝ, ∃ K₀ : ℝ, (∀ d, 0 ≤ C d) ∧ ∀ I : Instance, K₀ ≤ K I → 1 ≤ T I →
      T I = Real.log (K I * (I.D.q:ℝ)) → 2 ≤ ell I →
      ∀ (d : ℕ) (x : ℝ), 0 < x →
        |E^[d] (Arithmetic.RankKernel.V I j) x| ≤ C d * Real.exp (|Real.log x| / T I) := by
  obtain ⟨C,K₀,hC,h⟩ := RankResidue.B_jets st j
  have hcap0 := cap_nonneg j
  refine ⟨fun d => C d + cap j * (|lowerAt d 1| + |upperAt d 1|),max K₀ 3,
    fun d => by have := hC d; positivity,?_⟩
  intro I hk hT hTe hell d x hx
  obtain ⟨ha,hb⟩ := max_le_iff.mp hk
  have hq : (0:ℝ) < (I.D.q:ℝ) := by exact_mod_cast I.D.positive
  have hK : (0:ℝ) < K I := by linarith
  have hT0 : (0:ℝ) < T I := by linarith
  have hone : (1:ℝ) ≤ Real.exp (|Real.log x| / T I) :=
    Real.one_le_exp (by positivity)
  have hcap := cap_nonneg j
  have hC0 := hC d
  have hBn : 0 ≤ C d * Real.exp (|Real.log x| / T I) := by positivity
  set Cfull := C d + cap j * (|lowerAt d 1| + |upperAt d 1|) with hCfull
  have hCf : 0 ≤ Cfull := by rw [hCfull]; positivity
  rcases le_total (K I * (I.D.q:ℝ)) x with hcase|hcase
  · have hV := V_high I hs hT j d (m := 1) (by norm_num) (by push_cast; linarith) hx
    rw [pow_one] at hV
    have h₁ : (K I * (I.D.q:ℝ))/x ≤ 1 := (div_le_one hx).mpr hcase
    have h₂ : cap j * (upperAt d 1 * ((K I * (I.D.q:ℝ))/x)) ≤ cap j * |upperAt d 1| := by
      refine mul_le_mul_of_nonneg_left ?_ hcap0
      calc upperAt d 1 * ((K I * (I.D.q:ℝ))/x)
          ≤ |upperAt d 1| * 1 :=
            mul_le_mul (le_abs_self _) h₁ (by positivity) (abs_nonneg _)
        _ = |upperAt d 1| := by ring
    have h₃ : cap j * |upperAt d 1| ≤ Cfull * Real.exp (|Real.log x| / T I) := by
      have hb1 : cap j * |upperAt d 1| ≤ Cfull := by
        rw [hCfull]
        nlinarith [abs_nonneg (lowerAt d 1),abs_nonneg (upperAt d 1)]
      calc cap j * |upperAt d 1| ≤ Cfull := hb1
        _ = Cfull * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hone hCf
    exact hV.trans (h₂.trans h₃)
  · have hB := h I ha hT hTe d x hx
    have hR : |E^[d] (fun y => weighted I (T I) j 2 y - B I (T I) j y) x|
        ≤ cap j * (lowerAt d 1 * (x/(K I * (I.D.q:ℝ)))^1) :=
      V_low I hs hT j d (m := 1) (by norm_num) (by push_cast; linarith) hx
    rw [pow_one] at hR
    have hfun : Arithmetic.RankKernel.V I j
        = fun y => (weighted I (T I) j 2 y - B I (T I) j y) + B I (T I) j y := by
      funext y
      rw [Arithmetic.RankKernel.V]
      ring
    have hsplit : E^[d] (Arithmetic.RankKernel.V I j) x
        = E^[d] (fun y => weighted I (T I) j 2 y - B I (T I) j y) x
          + E^[d] (B I (T I) j) x := by
      rw [hfun]
      exact E_iter_add (remainder_smooth hs I hT hell j)
        (B_smooth I hT (by linarith) j) d hx
    have h₁ : x/(K I * (I.D.q:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr hcase
    have h₂ : cap j * (lowerAt d 1 * (x/(K I * (I.D.q:ℝ)))) ≤ cap j * |lowerAt d 1| := by
      refine mul_le_mul_of_nonneg_left ?_ hcap0
      calc lowerAt d 1 * (x/(K I * (I.D.q:ℝ)))
          ≤ |lowerAt d 1| * 1 :=
            mul_le_mul (le_abs_self _) h₁ (by positivity) (abs_nonneg _)
        _ = |lowerAt d 1| := by ring
    have hW := hR.trans h₂
    have hE : cap j * |lowerAt d 1|
        ≤ cap j * |lowerAt d 1| * Real.exp (|Real.log x| / T I) := by
      nlinarith [mul_nonneg hcap0 (abs_nonneg (lowerAt d 1))]
    have hU : 0 ≤ cap j * |upperAt d 1| * Real.exp (|Real.log x| / T I) := by positivity
    rw [hsplit]
    refine (abs_add _ _).trans ?_
    calc |E^[d] (fun y => weighted I (T I) j 2 y - B I (T I) j y) x|
          + |E^[d] (B I (T I) j) x|
        ≤ cap j * |lowerAt d 1| * Real.exp (|Real.log x| / T I)
          + C d * Real.exp (|Real.log x| / T I) := add_le_add (hW.trans hE) hB
      _ ≤ Cfull * Real.exp (|Real.log x| / T I) := by rw [hCfull]; nlinarith [hU]

end QuadraticTwists.DiffTrace.RankWeight
