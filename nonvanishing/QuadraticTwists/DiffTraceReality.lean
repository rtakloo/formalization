import QuadraticTwists.DiffTraceGamma

/-! The real coefficients used in the formal calculation are full complex
Taylor coefficients. The pole-removed product has the stated normalization. -/
noncomputable section
namespace QuadraticTwists.DiffTrace
open Filter Topology Finset QuadraticTwists.Exceptions
/-- Taylor coefficients of a holomorphic function real on a right interval are real. -/
theorem jet_real {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hr : ∀ x ∈ Set.Ico (0:ℝ) 1, (f x).im = 0) (n : ℕ) :
    (jet f n : ℂ) = iteratedDeriv n f 0 / (n.factorial:ℂ) := by
  have h (i : ℕ) : DifferentiableOn ℂ (iteratedDeriv i f) (Metric.ball 0 1) ∧
      ∀ x ∈ Set.Ico (0:ℝ) 1, (iteratedDeriv i f x).im = 0 := by
    induction i with
    | zero => simpa using And.intro hd hr
    | succ i ih =>
      rw [iteratedDeriv_succ]
      refine ⟨ih.1.deriv Metric.isOpen_ball,?_⟩
      intro x hx
      have hx' : (x:ℂ) ∈ Metric.ball (0:ℂ) 1 := by
        simpa [Real.norm_of_nonneg hx.1] using hx.2
      have ha := ((ih.1.differentiableAt (Metric.isOpen_ball.mem_nhds hx')).hasDerivAt.mul_const
        Complex.I).real_of_complex
      have hb : HasDerivWithinAt (fun _ : ℝ => (0:ℝ))
          (deriv (iteratedDeriv i f) x * Complex.I).re (Set.Ico (0:ℝ) 1) x :=
        ha.hasDerivWithinAt.congr (fun y hy => by simp [ih.2 y hy]) (by simp [ih.2 x hx])
      have hu := uniqueDiffOn_Ico _ _ x hx
      simpa using (hb.derivWithin hu).symm.trans
        ((hasDerivAt_const x (0:ℝ)).hasDerivWithinAt.derivWithin hu)
  have hi := (h n).2 0 (by simp)
  rw [Complex.ofReal_zero] at hi
  unfold jet
  push_cast
  rw [← Complex.re_add_im (iteratedDeriv n f 0)] -- simplify the imaginary part
  simp [hi]

theorem arch_real {K q T : ℝ} (hK : 2 < K) (ht : 1 ≤ T) (n : ℕ) :
    (jet (arch K q T) n : ℂ) = iteratedDeriv n (arch K q T) 0 / (n.factorial:ℂ) := by
  apply jet_real (arch_diff hK ht)
  intro x _
  unfold arch
  rw [← Complex.ofReal_div,← Complex.ofReal_mul,← Complex.ofReal_exp,
      ← Complex.ofReal_add,Complex.Gamma_ofReal,Complex.Gamma_ofReal,
      ← Complex.ofReal_div,← Complex.ofReal_mul,Complex.ofReal_im]

theorem zeta_real {x : ℝ} (hx : 1 < x) :
    riemannZeta x = ((∑' m : ℕ, 1/(m:ℝ)^x : ℝ) : ℂ) := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hx),Complex.ofReal_tsum]
  exact tsum_congr fun m => by
    rw [Complex.ofReal_div,Complex.ofReal_cpow (by positivity)]
    simp

theorem stripped_real {T : ℝ} (ht : 0 < T) (q n : ℕ) :
    (jet (stripped q T) n : ℂ) = iteratedDeriv n (stripped q T) 0 / (n.factorial:ℂ) := by
  apply jet_real (stripped_diff _ _).differentiableOn
  intro x hx
  have hp : ∃ a : ℝ, pole ((x:ℂ)/T) = (a:ℂ) := by
    rcases hx.1.eq_or_lt with h|h
    · exact ⟨1,by simp [← h,pole]⟩
    rw [pole,← Complex.ofReal_div,if_neg (by exact_mod_cast (div_pos h ht).ne'),
      ← Complex.ofReal_one,← Complex.ofReal_add,zeta_real (by linarith [div_pos h ht]),
      ← Complex.ofReal_mul]
    exact ⟨_,rfl⟩
  obtain ⟨a,ha⟩ := hp
  have hd (p : ℕ) : deletion p T x =
      ((1+(1-Real.exp (-(Real.log p/T)*x))/((p:ℝ)-1):ℝ):ℂ) := by
    unfold deletion; push_cast; rfl
  rw [stripped,ha]
  simp only [hd,← Complex.ofReal_prod,← Complex.ofReal_mul,Complex.ofReal_im]

def incomplete (q : ℕ) (s : ℂ) :=
  riemannZeta s * ∏ p ∈ q.primeFactors, (1 - Complex.exp (-(Real.log p:ℂ)*s))

theorem normalized {T : ℝ} (ht : T ≠ 0) (q : ℕ) {z : ℂ} (hz : z ≠ 0) :
    stripped q T z = z * incomplete q (1 + z/T) / (PairEuler.cQ q.primeFactors * T) := by
  have hT : (T:ℂ) ≠ 0 := by exact_mod_cast ht
  have hp (p : ℕ) (h : p ∈ q.primeFactors) :
      deletion p T z = (1 - Complex.exp (-(Real.log p:ℂ)*(1+z/T)))/(1-1/(p:ℂ)) := by
    have h0 : 0 < (p:ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp h).1.pos
    have h1 : (p:ℂ) ≠ 0 := by exact_mod_cast (Nat.mem_primeFactors.mp h).1.ne_zero
    have h2 : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Nat.mem_primeFactors.mp h).1.ne_one)
    rw [mul_add,mul_one,Complex.exp_add,Complex.exp_neg,← Complex.ofReal_exp,
      Real.exp_log h0,deletion,Complex.ofReal_div,
      show -((Real.log p:ℂ)/T)*z = -(Real.log p:ℂ)*(z/T) by ring,Complex.ofReal_natCast]
    rw [show 1-1/(p:ℂ) = ((p:ℂ)-1)/p by field_simp]
    field_simp
  rw [stripped,pole,if_neg (div_ne_zero hz hT),prod_congr rfl hp,prod_div_distrib,
    incomplete,PairEuler.cQ]
  ring

end QuadraticTwists.DiffTrace
