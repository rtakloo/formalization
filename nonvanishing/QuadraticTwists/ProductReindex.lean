import QuadraticTwists.ProductPeriod
import QuadraticTwists.ApplyPoisson

/-! # Exact change from a common period to the two separate periods -/
noncomputable section
namespace QuadraticTwists.Poisson.ProductPeriod
open DoublePoisson Arithmetic Finset Real MeasureTheory
open scoped Classical
variable {D E : Primitive} {Q c : ℕ} [NeZero c] (i : Period Q D) (j : Period Q E)

def stretch (z : ℤ × ℤ) : ℤ × ℤ := (i.copies*z.1,j.copies*z.2)

theorem stretch_inj : Function.Injective (stretch i j) := by
  have hi := i.pos
  have hj := j.pos
  intro a b h
  exact Prod.ext (mul_left_cancel₀ (by positivity : (i.copies:ℤ) ≠ 0) (congrArg Prod.fst h))
    (mul_left_cancel₀ (by positivity : (j.copies:ℤ) ≠ 0) (congrArg Prod.snd h))

theorem repeat_complete (c : ℕ) [NeZero c] (m a : ℤ) :
    D.complete (i.copies*c) (Q*m + i.copies*a) = D.complete c (D.q*m+a) := by
  have hc := NeZero.pos c
  have hi := i.pos
  rw [show (Q:ℤ) = (i.copies:ℤ)*D.q by exact_mod_cast i.exact_period,mul_assoc,← mul_add]
  by_cases hd : (c:ℤ) ∣ D.q*m+a
  · obtain ⟨s,hs⟩ := hd
    rw [D.quotient additive hc hs,D.quotient additive (by positivity)
      (show (i.copies:ℤ)*(D.q*m+a) = ((i.copies*c:ℕ):ℤ)*s by
        rw [hs,Nat.cast_mul,mul_assoc])]
  · have hn : ¬ ((i.copies*c:ℕ):ℤ) ∣ i.copies*(D.q*m+a) := by
      rintro ⟨s,hs⟩
      rw [Nat.cast_mul,mul_assoc] at hs
      exact hd ⟨s,mul_left_cancel₀ (by positivity : (i.copies:ℤ) ≠ 0) hs⟩
    rw [D.evaluation additive (by positivity),if_neg hn,D.evaluation additive hc,if_neg hd]

theorem coeff_stretch (c : ℕ) [NeZero c] (v : ℤ) (z : ℤ × ℤ) :
    P c i j v (stretch i j z).1 (stretch i j z).2 = coeff D E c v z.1 z.2 := by
  unfold P coeff
  congr 1
  refine sum_congr rfl fun h _ => ?_
  simp only [summand,stretch,term,mul_assoc,repeat_complete]

theorem copies_dvd (m a : ℤ) (h : D.complete (i.copies*c) (Q*m+a) ≠ 0) :
    (i.copies:ℤ) ∣ a := by
  have hc := NeZero.pos c
  have hi := i.pos
  obtain ⟨s,hs,_⟩ := D.supported additive (by positivity) h
  rw [show (Q:ℤ) = (i.copies:ℤ)*D.q by exact_mod_cast i.exact_period,Nat.cast_mul] at hs
  exact ⟨c*s-D.q*m,by linear_combination hs⟩

theorem supported {v : ℤ} {z : ℤ × ℤ} (h : P c i j v z.1 z.2 ≠ 0) :
    z ∈ Set.range (stretch i j) := by
  obtain ⟨u,_,hu⟩ := exists_ne_zero_of_sum_ne_zero (div_ne_zero_iff.mp h).1
  simp only [summand,mul_assoc] at hu
  obtain ⟨a,ha⟩ := copies_dvd i (v*rep u) z.1 (left_ne_zero_of_mul hu)
  obtain ⟨b,hb⟩ := copies_dvd j (rep u⁻¹) z.2 (right_ne_zero_of_mul hu)
  exact ⟨(a,b),Prod.ext ha.symm hb.symm⟩

def fourier (m n : ℕ) (F : ℝ × ℝ → ℂ) (z : ℤ × ℤ) :=
  ∫ x : ℝ, ∫ y : ℝ, F (x,y) * Complex.exp
    (-(2 * (π:ℂ) * Complex.I * ((z.1:ℂ)*x/m + (z.2:ℂ)*y/n)))

theorem transform_stretch (c : ℕ) [NeZero c] (F : ℝ × ℝ → ℂ) (z : ℤ × ℤ) :
    transform (c*Q) F (stretch i j z) = fourier (c*D.q) (c*E.q) F z := by
  have hi := i.pos
  have hj := j.pos
  have hd := D.pos
  have he := E.pos
  have hc := NeZero.pos c
  have hq : 0 < Q := i.exact_period.symm ▸ Nat.mul_pos hi hd
  unfold transform fourier
  refine integral_congr_ae (Filter.Eventually.of_forall fun x =>
    integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
  simp only [stretch,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  congr 3
  have h₁ : (Q:ℂ) = i.copies * (D.q:ℂ) := by exact_mod_cast i.exact_period
  have h₂ : (Q:ℂ) = j.copies * (E.q:ℂ) := by exact_mod_cast j.exact_period
  rw [mul_add,add_div,mul_add (2*(π:ℂ)*Complex.I)]
  congr 1
  · rw [h₁,← mul_div_assoc,div_eq_div_iff (by exact_mod_cast (Nat.mul_pos hc (Nat.mul_pos hi hd)).ne') (by exact_mod_cast (Nat.mul_pos hc hd).ne')]
    ring
  · rw [h₂,← mul_div_assoc,div_eq_div_iff (by exact_mod_cast (Nat.mul_pos hc (Nat.mul_pos hj he)).ne') (by exact_mod_cast (Nat.mul_pos hc he).ne')]
    ring

def wave (D E : Primitive) (v c : ℕ) [NeZero c] (F : ℝ × ℝ → ℂ) (z : ℤ × ℤ) :=
  if z = 0 then (0:ℂ) else coeff D E c v z.1 z.2 * fourier (c*D.q) (c*E.q) F z

include i j in
theorem wave_sum {ι : Type} (T : Partition ι) (J L : Instance) (A : Formula)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (b : ι) (hlt : E.q < D.q) :
    HasSum (wave D E v c (cut T (Kernel.F J L u v c) b))
      (∑' p, original D E v c (cut T (Kernel.F J L u v c) b) p) := by
  have ht := packet_sum (c := c) T J L A i j hu hv b
  rw [mixed_zero additive i j _ hlt,zero_mul,sub_zero] at ht
  have ho : ∀ z, z ∉ Set.range (stretch i j) → packet T J L i j u v c b z = 0 := by
    intro z hz
    unfold packet
    split
    · rfl
    · rw [show P c i j v z.1 z.2 = 0 by by_contra h; exact hz (supported i j h),zero_mul]
  apply ((stretch_inj i j).hasSum_iff ho |>.mpr ht).congr_fun
  intro z
  have hz : stretch i j z = 0 ↔ z = 0 := by
    have h : stretch i j 0 = 0 := by simp [stretch,Prod.ext_iff]
    exact ⟨fun he => stretch_inj i j (he.trans h.symm),fun he => by rw [he,h]⟩
  simp only [Function.comp_apply,packet,wave,hz,coeff_stretch,transform_stretch]

end QuadraticTwists.Poisson.ProductPeriod
