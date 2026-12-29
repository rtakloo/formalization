import HilbertHarmonicEffectiveGamma

/-! §22, 5092. Integral normalization at the Atkin–Lehner prime. -/
namespace QuadraticTwists.Hilbert.Hecke
open Matrix
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ
set_option maxHeartbeats 4000000

theorem harmonic_atkin_cancel {p : ℤ} (hp : p ≠ 0) {X Y : Mat}
    (eq : p • X = p • Y) : X = Y := by
  ext i j
  apply mul_left_cancel₀ hp
  exact congrArg (fun A : Mat => A i j) eq

theorem harmonic_atkin_det_cancel {p : ℤ} (hp : p ≠ 0) {X Y : Mat}
    (eq : p • X = Y) (det : Y.det = p*p) : X.det = 1 := by
  rw [← eq,det_smul,Fintype.card_fin,pow_two] at det
  exact mul_left_cancel₀ (mul_ne_zero hp hp) (det.trans (mul_one _).symm)

theorem harmonic_atkin_integral_conjugate (p m a b c d : ℤ) (hp : p ≠ 0)
    (W : Mat) (hw : W = !![p*a,b;p*m*c,p*d]) (hd : W.det = p)
    (A : Mat) (ha : A.det = 1) (dv : p*m ∣ A 1 0) :
    ∃ B : Mat, B.det = 1 ∧ p*m ∣ B 1 0 ∧
      p • B = W * A * adjugate W ∧ W * A = B * W := by
  obtain ⟨k,hk⟩ := dv
  let u := a*A 0 0 + b*m*k
  let v := p*a*A 0 1 + b*A 1 1
  let w := c*A 0 0 + p*d*k
  let t := m*c*A 0 1 + d*A 1 1
  have prod : W*A = !![p*u,v;p*m*w,p*t] := by
    rw [hw]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,hk,u,v,w,t] <;> ring
  let B : Mat := !![p*u*d-v*m*c,-u*b+v*a;p*m*(w*d-t*c),-m*w*b+p*t*a]
  have eq : p • B = W * A * adjugate W := by
    rw [prod,hw,adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine ⟨B,harmonic_atkin_det_cancel hp eq ?_,⟨w*d-t*c,rfl⟩,eq,?_⟩
  · simp [det_mul,det_adjugate,hd,ha]
  apply harmonic_atkin_cancel hp
  rw [← smul_mul_assoc p B W,eq,mul_assoc (W*A),adjugate_mul,hd,mul_smul_comm,mul_one]

theorem harmonic_atkin_normalizer (p m : ℕ) (hp : p ≠ 0) (b d : ℤ)
    (bez : (p:ℤ)*d-m*b = 1) :
    let W : Mat := !![p,b; (p:ℤ)*m,(p:ℤ)*d]
    let level := fun A : Mat => A.det = 1 ∧ ((p*m:ℕ):ℤ) ∣ A 1 0
    W.det = p ∧ (∃ C, level C ∧ (p:ℤ) • C = W*W) ∧
    (∀ A, level A → ∃ B, level B ∧ (p:ℤ) • B = W*A*adjugate W ∧ W*A = B*W) ∧
    (∀ A, level A → ∃ B, level B ∧ (p:ℤ) • B = adjugate W*A*W ∧ A*W = W*B) := by
  intro W level
  have hn : (p:ℤ) ≠ 0 := by exact_mod_cast hp
  have hd : W.det = p := by
    simp [W,det_fin_two]
    linear_combination (p:ℤ) * bez
  have adj : (adjugate W).det = p := by simp [det_adjugate,hd]
  refine ⟨hd,?_,?_,?_⟩
  · let C : Mat := !![(p:ℤ)+b*m,b*(1+d);(p:ℤ)*m*(1+d),(m:ℤ)*b+p*d^2]
    have eq : (p:ℤ) • C = W*W := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [C,W, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    refine ⟨C,⟨harmonic_atkin_det_cancel hn eq (by rw [det_mul,hd]),?_⟩,eq⟩
    rw [Nat.cast_mul]
    exact ⟨1+d,rfl⟩
  · rintro A ⟨ha,dv⟩
    rw [Nat.cast_mul] at dv
    obtain ⟨B,hB,dB,eq,comm⟩ := harmonic_atkin_integral_conjugate p m 1 b 1 d hn W
      (by simp [W]) hd A ha dv
    exact ⟨B,⟨hB,by rwa [Nat.cast_mul]⟩,eq,comm⟩
  rintro A ⟨ha,dv⟩
  rw [Nat.cast_mul] at dv
  obtain ⟨B,hB,dB,eq,_⟩ := harmonic_atkin_integral_conjugate p m d (-b) (-1) 1 hn (adjugate W)
    (by simp [W,adjugate_fin_two]) adj A ha dv
  have inv : adjugate (adjugate W) = W := by simp [adjugate_adjugate']
  rw [inv] at eq
  refine ⟨B,⟨hB,by rwa [Nat.cast_mul]⟩,eq,?_⟩
  apply harmonic_atkin_cancel hn
  rw [← mul_smul_comm (p:ℤ) W B,eq,← mul_assoc,← mul_assoc,mul_adjugate,hd,smul_mul_assoc,one_mul,smul_mul_assoc]

end QuadraticTwists.Hilbert.Hecke
