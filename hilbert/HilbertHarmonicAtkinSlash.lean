import HilbertHarmonicPacketModular

/-! §30, 7028–7035. Positive determinant slash factors and Atkin–Lehner signs. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Complex
open scoped Classical
set_option maxHeartbeats 2500000
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))
local notation "Q" => TraceQuotient ℚ

theorem harmonic_positive_slash (n : ℕ) (φ : Q → ℂ)
    (arch : harmonicArchPoint (fun _ => 2*n+1) φ)
    (γ : RealMatˣ) (a b c d P : ℝ) (mat : γ.val = !![a,b;c,d])
    (det : a*d-b*c = P) (hp : 0 < P) (z : ℂ) (hz : 0 < z.im) :
    let J := c*z+d
    let w := (a*z+b)/J
    J ≠ 0 ∧ 0 < w.im ∧
    (P:ℂ)^(n+1) * (J^(2*(n+1)))⁻¹ * harmonicUpperAxis n φ w =
      ((Real.sqrt z.im : ℂ)^(2*(n+1)))⁻¹ *
        φ (q ((1,fun _ => realClass γ) * harmonicRealLift (z-I))) := by
  intro J w
  let r := Real.sqrt P
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  have sq : r^2 = P := Real.sq_sqrt hp.le
  have hd : a/r*(d/r)-b/r*(c/r) = 1 := by
    rw [div_mul_div_comm,div_mul_div_comm,← sub_div,← pow_two,sq,det,div_self hp.ne']
  let δ : RealMatˣ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![a/r,b/r;c/r,d/r] (by simp [Matrix.det_fin_two,hd])
  have proj : realClass δ = realClass γ := by
    apply (QuotientGroup.eq (s:=realScalars)).mpr
    refine ⟨Units.mk0 r hr,?_⟩
    have eq : γ.val = r • δ.val := by
      rw [mat]
      change _ = r • (!![a/r,b/r;c/r,d/r] : RealMat)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_div_cancel₀ _ hr]
    rw [Units.val_mul,eq,Matrix.mul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one]
    rfl
  have den : ((↑(c/r) : ℂ)*z+↑(d/r)) = J/r := by
    simp only [ofReal_div,J,div_mul_eq_mul_div,add_div]
  have num : ((↑(a/r) : ℂ)*z+↑(b/r)) = (a*z+b)/(r:ℂ) := by
    simp only [ofReal_div,div_mul_eq_mul_div,add_div]
  have argEq : (↑(a/r)*z+↑(b/r))/(↑(c/r)*z+↑(d/r)) = w := by
    rw [num,den,div_div_div_cancel_right₀ hrc]
  obtain ⟨ne,_,pos,_⟩ := harmonic_slash_factor δ _ _ _ _ rfl hd z hz
  rw [argEq] at pos
  rw [den] at ne
  have hj : J ≠ 0 := by intro h; simp [h] at ne
  refine ⟨hj,pos,?_⟩
  have law := harmonic_upper_slash n φ arch 1 δ _ _ _ _ rfl hd z hz
  have unit : (1,1) = (1 : TraceGroup ℚ) := rfl
  dsimp only at law
  rw [argEq,den,proj,show 2*n+2 = 2*(n+1) by omega] at law
  simp only [unit,quotientRight_one] at law
  have scale : (r:ℂ)^(2*(n+1)) = (P:ℂ)^(n+1) := by
    rw [pow_mul,← ofReal_pow,sq]
  rw [law,div_pow,scale]
  have hp' : (P:ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  rw [← mul_assoc,show (P:ℂ)^(n+1) * (J^(2*(n+1)))⁻¹ * (J^(2*(n+1)) / (P:ℂ)^(n+1)) = 1 by
    rw [← mul_div_assoc,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hj),mul_one,div_self (pow_ne_zero _ hp')],one_mul]

theorem harmonic_rational_slash (n : ℕ) (φ : Q → ℂ)
    (arch : harmonicArchPoint (fun _ => 2*n+1) φ)
    (W : (LocalMat ℚ)ˣ) (a b c d P : ℚ) (mat : W.val = !![a,b;c,d])
    (det : a*d-b*c = P) (hp : 0 < P) (ε : ℂ)
    (eig : ∀ y, φ (quotientRight (diagonalPGL ℚ).range
        ((finiteDiagonal ℚ (localClass W))⁻¹,1) y) = ε * φ y)
    (z : ℂ) (hz : 0 < z.im) :
    let J := c*z+d
    let w := (a*z+b)/J
    J ≠ 0 ∧ 0 < w.im ∧
    (P:ℂ)^(n+1) * (J^(2*(n+1)))⁻¹ * harmonicUpperAxis n φ w =
      ε * harmonicUpperAxis n φ z := by
  let γ := mapUnits₂ (realEmbedding Rat.infinitePlace) W
  have hm : γ.val = !![(a:ℝ),b;c,d] := by
    unfold γ
    rw [mapUnits₂_val,mat]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply]
  let u : TraceGroup ℚ := ((finiteDiagonal ℚ (localClass W))⁻¹,1)
  let x := harmonicRealLift (z-I)
  have left : diagonalPGL ℚ (localClass W) * (x * u) = (1,fun _ => realClass γ) * x := by
    apply Prod.ext
    · change finiteDiagonal ℚ (localClass W) * (1 * (finiteDiagonal ℚ (localClass W))⁻¹) = 1 * 1
      simp
    funext j
    change realClass (mapUnits₂ (realEmbedding j) W) * (x.2 j * 1) = realClass γ * x.2 j
    rw [mul_one,Subsingleton.elim j Rat.infinitePlace]
  have move : φ (q ((1,fun _ => realClass γ) * x)) = ε * φ (q x) := by
    have he : q (diagonalPGL ℚ (localClass W) * (x*u)) = q (x*u) :=
      leftProjection_smul (diagonalPGL ℚ).range ⟨_,⟨localClass W,rfl⟩⟩ (x*u)
    rw [← left,he]
    simpa only [quotientRight_project] using eig (q x)
  have law := harmonic_positive_slash n φ arch γ a b c d P hm
    (by exact_mod_cast det) (by exact_mod_cast hp) z hz
  simp only [Complex.ofReal_ratCast,move,show harmonicRealLift (z-I) = x from rfl] at law
  exact ⟨law.1,law.2.1,law.2.2.trans (by
    unfold harmonicUpperAxis
    rw [show 2*n+1+1 = 2*(n+1) by omega]
    exact mul_left_comm _ _ _)⟩

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  finitePGLHaar_isHaar
variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]

theorem harmonic_atkin_slash (n N p : ℕ) (hp : p.Prime) (dv : p ∣ N)
    (b d : ℤ) (bez : (p:ℤ)*d-((N/p:ℕ):ℤ)*b = 1)
    (W : (LocalMat ℚ)ˣ) (mat : W.val = !![(p:ℚ),b;N,(p:ℚ)*d])
    (v : harmonicFiniteSmooth ν (fun _ => 2*(n+1)+1)) (ε : ℂ) :
    let φ := harmonicRealization ν (fun _ => 2*(n+1)+1) v
    let f := harmonicUpperAxis (n+1) φ
    let F := fun z => f z / harmonicAxisPositive f 1
    (∀ y, φ (quotientRight (diagonalPGL ℚ).range
        ((finiteDiagonal ℚ (localClass W))⁻¹,1) y) = ε * φ y) →
    ∀ z : ℂ, 0 < z.im →
    let J := (N:ℂ)*z + (p:ℂ)*d
    let w := ((p:ℂ)*z + b)/J
    J ≠ 0 ∧ 0 < w.im ∧
    (p:ℂ)^(n+2) * (J^(2*(n+2)))⁻¹ * F w = ε * F z := by
  intro φ f F eig z hz J w
  have det : (p:ℚ)*((p:ℚ)*d)-(b:ℚ)*N = p := by
    let m := N/p
    have hm : p*m = N := Nat.mul_div_cancel' dv
    have eq : (p:ℚ)*d-(m:ℚ)*b = 1 := by exact_mod_cast bez
    rw [← hm,Nat.cast_mul]
    linear_combination (p:ℚ) * eq
  have law := harmonic_rational_slash (n+1) φ (harmonic_realization_point ν _ v)
    W p b N ((p:ℚ)*d) p mat det (by exact_mod_cast hp.pos) ε eig z hz
  push_cast at law
  refine ⟨law.1,law.2.1,?_⟩
  unfold F
  rw [← mul_div_assoc,← mul_div_assoc]
  exact congrArg (fun t => t / harmonicAxisPositive f 1) law.2.2

end QuadraticTwists.Hilbert.Hecke
