import HilbertHarmonicAxisTranslate
import Mathlib.Data.ZMod.Basic

/-! §30, lines 7036–7039. A coset transversal and the two
prime trace equations at a squarefree level. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Matrix
open scoped Classical
set_option maxHeartbeats 3000000

def harmonicTraceRep (p m : ℕ) (b d : ℤ) : Option (Fin p) → Matrix (Fin 2) (Fin 2) ℤ
  | none => 1
  | some j => !![1,(j.val:ℤ)+b;m,(m:ℤ)*j.val+p*d]

theorem harmonic_trace_level (p m : ℕ) (b d : ℤ) (bez : (p:ℤ)*d-m*b = 1)
    (q : Option (Fin p)) :
    (harmonicTraceRep p m b d q).det = 1 ∧
    (m:ℤ) ∣ harmonicTraceRep p m b d q 1 0 := by
  cases q with
  | none => simp [harmonicTraceRep]
  | some j =>
    simp [harmonicTraceRep,det_fin_two]
    linear_combination bez

/-- The test is precisely the lower left entry of the product with
the inverse representative, since all representatives have determinant one. -/
theorem harmonic_trace_cosets (p m : ℕ) (hp : p.Prime)
    (b d : ℤ) (bez : (p:ℤ)*d-m*b = 1) (a u c v : ℤ)
    (det : a*v-u*c = 1) (level : (m:ℤ) ∣ c) :
    ∃! q : Option (Fin p), (p:ℤ)*m ∣
      c * harmonicTraceRep p m b d q 1 1 - v * harmonicTraceRep p m b d q 1 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have nz : (m:ZMod p) ≠ 0 := by
    have h := congrArg (Int.castRingHom (ZMod p)) bez
    simp only [map_sub,map_mul,map_one,Int.coe_castRingHom,Int.cast_natCast] at h
    intro z
    simp [z] at h
  have nm : (m:ℤ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by intro h; simp [h] at nz)
  obtain ⟨t,ht⟩ := level
  let L := fun q => (p:ℤ)*m ∣
    c * harmonicTraceRep p m b d q 1 1 - v * harmonicTraceRep p m b d q 1 0
  have inf : L none ↔ (c:ZMod p) = 0 := by
    simp only [L,harmonicTraceRep,one_apply,one_ne_zero,if_false,if_true,
      mul_one,mul_zero,sub_zero]
    rw [ht,mul_comm (p:ℤ),mul_dvd_mul_iff_left nm,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [nz]
  have fin (j : Fin p) : L (some j) ↔ (c:ZMod p)*j.val = v := by
    change (p:ℤ)*m ∣ c*((m:ℤ)*j.val+p*d)-v*m ↔ _
    rw [show c*((m:ℤ)*j.val+p*d)-v*m = m*(c*j.val-v+p*(t*d)) by rw [ht]; ring,
      mul_comm (p:ℤ),mul_dvd_mul_iff_left nm,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [sub_eq_zero]
  by_cases hc : (c:ZMod p) = 0
  · refine ⟨none,inf.mpr hc,?_⟩
    rintro (_|j) h
    · rfl
    have hv := (fin j).mp h
    rw [hc,zero_mul] at hv
    have hdet := congrArg (Int.castRingHom (ZMod p)) det
    simp [hc,← hv] at hdet
  let z := (v:ZMod p) / c
  refine ⟨some ⟨z.val,z.val_lt⟩,(fin _).mpr ?_,?_⟩
  · simp only [ZMod.natCast_zmod_val]
    exact mul_div_cancel₀ _ hc
  rintro (_|j) h
  · exact (hc (inf.mp h)).elim
  have hj : (j.val:ZMod p) = z := (eq_div_iff hc).mpr ((mul_comm _ _).trans ((fin j).mp h))
  congr 1
  apply Fin.ext
  exact (ZMod.val_cast_of_lt j.isLt).symm.trans (congrArg ZMod.val hj)

def harmonicAtkinOp (p m n : ℕ) (b d : ℤ) (f : ℂ → ℂ) (z : ℂ) :=
  let J := (p:ℂ)*m*z + (p:ℂ)*d
  (p:ℂ)^(n+1) * (J^(2*(n+1)))⁻¹ * f (((p:ℂ)*z + b)/J)

def harmonicPrimeTrace (p m n : ℕ) (b d : ℤ) (f : ℂ → ℂ) (z : ℂ) :=
  f z + ∑ j ∈ range p,
    f ((z+j+b)/((m:ℂ)*(z+j)+(p:ℂ)*d)) / ((m:ℂ)*(z+j)+(p:ℂ)*d)^(2*(n+1))

theorem harmonic_prime_trace (p m n : ℕ) (hp : p.Prime)
    (b d : ℤ) (f : ℂ → ℂ) (z : ℂ) :
    harmonicPrimeTrace p m n b d f z = f z + ((p:ℂ)^n)⁻¹ *
      ((p:ℂ)⁻¹ * ∑ j ∈ range p, harmonicAtkinOp p m n b d f ((z+j)/p)) := by
  have h : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold harmonicPrimeTrace
  rw [Finset.mul_sum,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  unfold harmonicAtkinOp
  dsimp only
  rw [show (p:ℂ)*m*((z+j)/p) = (m:ℂ)*(z+j) by field_simp; ring,
    mul_div_cancel₀ _ h,pow_succ (p:ℂ) n]
  rw [div_eq_mul_inv (f _)]
  rw [← mul_assoc ((p:ℂ)⁻¹),← mul_assoc ((p:ℂ)⁻¹),
    mul_comm ((p:ℂ)^n) (p:ℂ),inv_mul_cancel_left₀ h,← mul_assoc,← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero n h),one_mul,mul_comm]

theorem harmonic_trace_test (p m n : ℕ) (hp : p.Prime)
    (b d : ℤ) (f : ℂ → ℂ) (ε : ℂ) (sq : ε^2 = 1)
    (atkin : ∀ z : ℂ, 0 < z.im →
      let J := (p:ℂ)*m*z + (p:ℂ)*d
      0 < (((p:ℂ)*z + b)/J).im ∧ harmonicAtkinOp p m n b d f z = ε*f z)
    (u : harmonicTranslateLaw f p 0 (-ε * (p:ℂ)^n))
    (z : ℂ) (hz : 0 < z.im) :
    harmonicPrimeTrace p m n b d f z = 0 ∧
    harmonicPrimeTrace p m n b d (harmonicAtkinOp p m n b d f) z = 0 := by
  have h : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let W := harmonicAtkinOp p m n b d
  have hj (j : ℕ) : 0 < ((z+j)/p).im := by
    simp only [Complex.div_natCast_im,Complex.add_im,Complex.natCast_im,add_zero]
    exact div_pos hz (by exact_mod_cast hp.pos)
  have av : (p:ℂ)⁻¹ * (∑ j ∈ range p, f ((z+j)/p)) = -ε*(p:ℂ)^n * f z := by
    simpa only [zero_mul,add_zero] using u z hz
  have prod : ε*ε = 1 := by rwa [← pow_two]
  have once (j : ℕ) (_ : j ∈ range p) : W f ((z+j)/p) = ε * f ((z+j)/p) :=
    (atkin _ (hj j)).2
  have twice (j : ℕ) (_ : j ∈ range p) : W (W f) ((z+j)/p) = f ((z+j)/p) := by
    let x := (z+(j:ℂ))/p
    have act : W (W f) x = ε * W f x := by
      change (p:ℂ)^(n+1) * _ * harmonicAtkinOp p m n b d f _ = _
      rw [(atkin _ (atkin x (hj j)).1).2]
      unfold W harmonicAtkinOp
      dsimp only
      ring
    rw [act,show W f x = ε*f x from (atkin x (hj j)).2,← mul_assoc,prod,one_mul]
  constructor
  · rw [harmonic_prime_trace p m n hp, sum_congr rfl once,← Finset.mul_sum,
      mul_left_comm (p:ℂ)⁻¹ ε,av]
    field_simp
    linear_combination -(f z * (p:ℂ)^n) * prod
  rw [harmonic_prime_trace p m n hp,sum_congr rfl twice,av,(atkin z hz).2]
  field_simp
  ring


theorem harmonic_trace_matrix (p m : ℕ) (b d : ℤ) (j : Fin p) :
    !![(p:ℤ),b;(p:ℤ)*m,p*d] * !![(1:ℤ),j.val;0,p] =
      (p:ℤ) • harmonicTraceRep p m b d (some j) := by
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two,harmonicTraceRep] <;> ring

theorem harmonic_trace_sum (p m n : ℕ) (b d : ℤ) (f : ℂ → ℂ) (z : ℂ) :
    (∑ q : Option (Fin p),
      let g := harmonicTraceRep p m b d q
      f (((g 0 0:ℂ)*z+g 0 1)/((g 1 0:ℂ)*z+g 1 1)) / ((g 1 0:ℂ)*z+g 1 1)^(2*(n+1))) =
    harmonicPrimeTrace p m n b d f z := by
  rw [Fintype.sum_option,harmonicPrimeTrace,← Fin.sum_univ_eq_sum_range]
  simp only [harmonicTraceRep]
  simp [mul_add,add_assoc]

/-- Every integral determinant-one matrix of level m belongs to exactly
one of the displayed cosets of the level p*m subgroup. -/
theorem harmonic_trace_transversal (p m : ℕ) (hp : p.Prime)
    (b d : ℤ) (bez : (p:ℤ)*d-m*b = 1)
    (γ : Matrix (Fin 2) (Fin 2) ℤ) (det : γ.det = 1) (level : (m:ℤ) ∣ γ 1 0) :
    ∃! q : Option (Fin p), ∃ δ : Matrix (Fin 2) (Fin 2) ℤ,
      δ.det = 1 ∧ (p:ℤ)*m ∣ δ 1 0 ∧ γ = δ * harmonicTraceRep p m b d q := by
  let R := harmonicTraceRep p m b d
  have hd (q) : (R q).det = 1 := (harmonic_trace_level p m b d bez q).1
  have entry (q) : (γ * adjugate (R q)) 1 0 = γ 1 0 * R q 1 1 - γ 1 1 * R q 1 0 := by
    rw [Matrix.mul_apply,Fin.sum_univ_two,adjugate_fin_two]
    simp [sub_eq_add_neg]
  obtain ⟨q,hq,uniq⟩ := harmonic_trace_cosets p m hp b d bez (γ 0 0) (γ 0 1) (γ 1 0)
    (γ 1 1) (by rwa [← det_fin_two]) level
  refine ⟨q,⟨γ * adjugate (R q),?_,?_,?_⟩,?_⟩
  · rw [det_mul,det,det_adjugate,hd,one_pow,one_mul]
  · rw [entry]
    exact hq
  · change γ = γ * adjugate (R q) * R q
    rw [Matrix.mul_assoc,adjugate_mul,hd,one_smul,Matrix.mul_one]
  rintro t ⟨δ,_,dv,he⟩
  apply uniq
  change (p:ℤ)*m ∣ γ 1 0 * R t 1 1 - γ 1 1 * R t 1 0
  rw [← entry,show γ = δ * R t from he,Matrix.mul_assoc,mul_adjugate,hd,one_smul,Matrix.mul_one]
  exact dv

end QuadraticTwists.Hilbert.Hecke
