import QuadraticTwists.Scaled

/-! # Applying the lattice bound at one divisor and sign

For a fixed divisor `g`, the factorization cost is at most `B*g`.
The factor `1/g` from the scaled lattice kernel pays for this loss.
The argument applies to arbitrary periods on both sides.
-/
noncomputable section
namespace QuadraticTwists.Scaled
open MobiusBox Poisson Finset Real Lattice Arithmetic.TraceError
open SaddleSum (coefficient Triple principalTerm leading)
open scoped Classical

variable {Q g : ℕ} {D E : Primitive} {K C T l R B : ℝ}
variable {i : Period Q D} {j : Period Q E}

def summand (K : ℝ) (_i : Period Q D) (_j : Period Q E)
    (f h : ℕ → ℕ → ℂ) (γ : ℕ → ℕ → ℂ) (u v : ℕ) (t : Triple) :=
  γ u v * (principalTerm (K-1) Q (Q^2*v) t 1 *
    (f t.2.1.natAbs t.2.2.natAbs * h t.1 (SaddleSum.y (Q^2*v) t / t.1)))

def signedWeight (K : ℝ) (s : Bool) := if s then 2-K else K

def multiplier (K : ℝ) (s : Bool) :=
  ((8*π / √(2*π*(K-1)):ℝ):ℂ) * Saddle.wave (-(if s then 1 else -1)*(π/4))

def normalized (γ : ℕ → ℕ → ℂ) (u v : ℕ) :=
  SaddleMellin.clip (γ u v * (((u:ℝ)*√(v:ℝ)/(8*π):ℝ):ℂ))

theorem norm_multiplier (K : ℝ) (s : Bool) :
    ‖multiplier K s‖ = 8*π / √(2*π*(K-1)) := by
  rw [multiplier,norm_mul,Saddle.wave_norm,mul_one,Complex.norm_of_nonneg (by positivity)]

theorem normalized_eq {u v : ℕ} {γ : ℕ → ℕ → ℂ}
    (hu : 0 < (u:ℝ)) (hv : 0 < (v:ℝ))
    (hγ : ‖γ u v‖ ≤ 8*π / ((u:ℝ)*√(v:ℝ))) :
    normalized γ u v = γ u v * (((u:ℝ)*√(v:ℝ)/(8*π):ℝ):ℂ) := by
  unfold normalized SaddleMellin.clip
  refine if_pos ?_
  rw [norm_mul,Complex.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_right hγ (by positivity : 0 ≤ (u:ℝ)*√(v:ℝ)/(8*π))).trans_eq
  field_simp

theorem signed_wave (K X Y : ℝ) (s : Bool) :
    Saddle.wave (-(if s then 1 else -1)*((K-1)*Projection.phase X Y + π/4)) =
    Saddle.wave (-(if s then 1 else -1)*(π/4)) *
      Lattice.e ((signedWeight K s-1)*Projection.phase X Y) := by
  unfold Saddle.wave Lattice.e
  rw [← Complex.exp_add]
  congr 1
  cases s <;> simp [signedWeight] <;> ring

theorem weighted_leading {u v : ℕ} {γ : ℕ → ℕ → ℂ}
    (hu : 0 < (u:ℝ)) (hv : 0 < (v:ℝ))
    (hγ : ‖γ u v‖ ≤ 8*π / ((u:ℝ)*√(v:ℝ)))
    (s : Bool) (K c q X Y : ℝ) :
    γ u v * leading (K-1) (if s then 1 else -1) c q X Y 1 =
      (c:ℂ)*q * multiplier K s * (1 / (u:ℂ)) * normalized γ u v *
        kernel (signedWeight K s) v X Y := by
  rw [leading,signed_wave,normalized_eq hu hv hγ,multiplier,kernel]
  have h₁ : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have h₂ : (√(v:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h₃ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_ofNat,
    Complex.ofReal_natCast]
  simp only [div_eq_mul_inv,mul_inv]
  have expand (z : ℂ) : z = z * ((π:ℂ)*(π:ℂ)⁻¹) * ((u:ℂ)*(u:ℂ)⁻¹) *
      ((√(v:ℝ):ℂ)*(√(v:ℝ):ℂ)⁻¹) := by
    rw [mul_inv_cancel₀ h₁,mul_inv_cancel₀ h₂,mul_inv_cancel₀ h₃]; ring
  conv_lhs => rw [expand (γ u v)]
  ring

def pairFactor (g : ℕ) (f : ℕ → ℕ → ℂ) (a : Pair → ℂ) (p : Pair) :=
  f (g*p.1) (g*p.2) * a p

theorem pairFactor_small (g : ℕ) {f : ℕ → ℕ → ℂ} {a : Pair → ℂ}
    (hf : ∀ m n, ‖f m n‖ ≤ 1) (ha : ∀ p, ‖a p‖ ≤ 1) :
    Small (pairFactor g f a) :=
  fun p => Separation.unit_product (hf _ _) (ha p)

theorem scaled_divide {N : ℕ} {r : MobiusBox.Row} (hg : 0 < g) (hd : g ∣ Q)
    (s : Bool) (hr : r ∈ domain (Q/g) N) :
    SaddleSum.y (Q^2*r.2.2) (triple g s r) / (triple g s r).1 = g*r.2.1.2 := by
  have hC : 0 < r.2.1.1 := Nat.pos_of_mul_pos_right (mem_domain.mp hr).2.1
  rw [y_triple hd s hr, show g^2 * size r.2.1 = (g*r.2.1.1)*(g*r.2.1.2) by
    rw [size]; ring]
  exact Nat.mul_div_cancel_left _ (Nat.mul_pos hg hC)

theorem scaled_row {u : ℕ} {r : MobiusBox.Row} {γ : ℕ → ℕ → ℂ}
    (f h : ℕ → ℕ → ℂ) (K : ℝ) (s : Bool) (hg : 0 < g) (hd : g ∣ Q)
    (hu : u ∈ Aggregate.indices R) (hr : r ∈ domain (Q/g) ⌊R/u⌋₊)
    (hγ : ∀ v ∈ Aggregate.indices (R/u), ‖γ u v‖ ≤ 8*π / ((u:ℝ)*√(v:ℝ)))
    {I : Type} [Fintype I] (a b : I → Pair → ℂ) (c : I → ℕ → ℂ) (w : ℂ)
    (hw : ((g*r.2.1.1:ℕ):ℂ) * Q * coefficient i j r.2.2 (triple g s r) =
      w * ∑ k, a k r.1 * b k r.2.1 * c k r.2.2) :
    coefficient i j r.2.2 (triple g s r) * summand K i j f h γ u r.2.2 (triple g s r) =
    multiplier K s * w * ∑ k, (1/(u:ℂ)) *
      original (signedWeight K s) g (pairFactor g f (a k)) (pairFactor g h (b k))
        (fun v => normalized γ u v * c k v) r := by
  have hv : r.2.2 ∈ Aggregate.indices (R/u) :=
    Finset.mem_Icc.mpr ⟨(mem_domain.mp hr).2.2.1,(mem_domain.mp hr).2.2.2.1⟩
  rw [summand,principalTerm,scaled_divide hg hd s hr,← mul_assoc (γ u _),sign_triple hg s hr,
    weighted_leading (Aggregate.pos_index hu) (Aggregate.pos_index hv) (hγ _ hv) s,
    x_triple,y_triple hd s hr]
  simp only [triple,Int.natAbs_mul,Int.natAbs_natCast,signed_abs,Nat.cast_mul,Nat.cast_pow,
    Complex.ofReal_mul,Complex.ofReal_natCast] at hw ⊢
  rw [show ∀ z m l p d t x : ℂ, z * (m * l * p * d * t * x) = (m*z) * (l*p*d*t*x) by
    intros; ring, hw]
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [original,pairFactor]
  ring


theorem transpose_atoms {q : ℕ} {I : Type} [Fintype I] (S : Finset ℕ)
    (d : ℂ) (F : ℕ → MobiusBox.Row → ℂ) (A : I → ℕ → MobiusBox.Row → ℂ)
    (H : ∀ u ∈ S, ∀ r ∈ domain q ⌊R/u⌋₊, free q r → primitive r →
      F u r = d * ∑ k, (1/(u:ℂ)) * A k u r) :
    (∑ u ∈ S, ∑ r ∈ domain q ⌊R/u⌋₊, if free q r ∧ primitive r then F u r else 0) =
    d * ∑ k, ∑ u ∈ S, (1/(u:ℂ)) *
      ∑ r ∈ domain q ⌊R/u⌋₊, if free q r ∧ primitive r then A k u r else 0 := by
  rw [Finset.sum_comm (s := univ),Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := univ)]
  refine Finset.sum_congr rfl fun r hr => ?_
  by_cases ht : free q r ∧ primitive r
  · simp only [if_pos ht,H u hu r hr ht.1 ht.2,Finset.mul_sum]
  · simp [ht]

theorem price_cancel {I : Type} [Fintype I] {g n : ℕ} (hg : 0 < g) (F : I → ℂ)
    {M : ℝ} (hm : 0 ≤ M) (w d : ℂ) (hn : Fintype.card I ≤ n)
    (hw : ‖w‖ * (n:ℝ) ≤ B * g)
    (hF : ∀ k, ‖F k‖ ≤ M / g) :
    ‖d * w * ∑ k, F k‖ ≤ ‖d‖ * B * M := by
  have h₁ : ‖∑ k, F k‖ ≤ (n:ℝ) * (M / g) := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum fun k (_ : k ∈ univ) => hF k).trans
    simp only [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  rw [norm_mul,norm_mul]
  calc
    _ ≤ ‖d‖ * ‖w‖ * ((n:ℝ) * (M/g)) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = ‖d‖ * (‖w‖ * n) * (M/g) := by ring
    _ ≤ ‖d‖ * (B*g) * (M/g) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity)
    _ = _ := by field_simp; ring


/-- One fixed sign and divisor. Both period contributions are included before
taking a norm, as is the full sum over the hyperbola. -/
theorem atom_bound (hk : 2 ≤ K) (hc : 1 ≤ C) (hr : 0 < R) (hl : 0 < l)
    (hql : (↑(Q/g:ℕ):ℝ) ≤ l) (hs : l^(4/3:ℝ)*R ≤ K^(2/3:ℝ))
    (hz : l^2*R ≤ K) (vd : Differencing) (cf : FirstDerivative C)
    (ht : 0 < T) (htau : ∀ n : ℕ, (n:ℝ) ≤ 2*K → tau n ≤ T)
    (H : Factors i j B) (hd : g ∈ Q.divisors) (s : Bool)
    {f h : ℕ → ℕ → ℂ} {γ : ℕ → ℕ → ℂ} (hf : ∀ a b, ‖f a b‖ ≤ 1)
    (hh : ∀ c d, ‖h c d‖ ≤ 1)
    (hγ : ∀ u ∈ Aggregate.indices R, ∀ v ∈ Aggregate.indices (R/u),
      ‖γ u v‖ ≤ 8*π / ((u:ℝ)*√(v:ℝ))) :
    ‖∑ u ∈ Aggregate.indices R, ∑ r ∈ domain (Q/g) ⌊R/u⌋₊,
      if free (Q/g) r ∧ primitive r then
        coefficient i j r.2.2 (triple g s r) * summand K i j f h γ u r.2.2 (triple g s r)
      else 0‖ ≤
    (8*π / √(2*π*(K-1))) * B * (boxCount K * price K C T l R 1 1 * Aggregate.Z^2) := by
  have hg := Nat.pos_of_mem_divisors hd
  have hd' := (Nat.mem_divisors.mp hd).1
  have hq : 0 < Q/g := Nat.div_pos (Nat.le_of_dvd (SaddleSum.period_pos i) hd') hg
  obtain ⟨n,w,G,⟨I,inst,a,b,c,hn,ha,hb,hc',he⟩,hw,hG⟩ := H g hd s
  let A := fun k u =>
    original (signedWeight K s) g (pairFactor g f (a k)) (pairFactor g h (b k))
      (fun v => normalized γ u v * c k v)
  let F := fun u (r : MobiusBox.Row) =>
    coefficient i j r.2.2 (triple g s r) * summand K i j f h γ u r.2.2 (triple g s r)
  have Hrow : ∀ u ∈ Aggregate.indices R, ∀ r ∈ domain (Q/g) ⌊R/u⌋₊,
      free (Q/g) r → primitive r →
      F u r = multiplier K s * w * ∑ k, (1/(u:ℂ)) * A k u r := by
    intro u hu r hrow hfree hprim
    exact scaled_row f h K s hg hd' hu hrow (hγ u hu) a b c w
      ((hG _ r hrow hfree hprim).trans (congrArg (w * ·) (he _ _ _)))
  rw [transpose_atoms _ _ F A Hrow,← norm_multiplier K s]
  have hm : 0 ≤ boxCount K * price K C T l R 1 1 * Aggregate.Z^2 :=
    mul_nonneg (mul_nonneg (by unfold boxCount; positivity) (price_nonneg hk hc hl _ _ _ _))
      (sq_nonneg _)
  refine price_cancel hg _ hm w _ hn hw ?_
  intro k
  have hM : signedWeight K s = K ∨ signedWeight K s = 2-K := by
    cases s <;> simp [signedWeight]
  rw [mul_div_right_comm]
  exact dual_bound hk hc hr hl hq hql hs hz hg vd cf hM ht htau
    (F := fun _ => pairFactor g f (a k)) (G := fun _ => pairFactor g h (b k))
    (J := fun u v => normalized γ u v * c k v) (χ := fun _ => 1)
    (fun _ => pairFactor_small g hf (ha k)) (fun _ => pairFactor_small g hh (hb k))
    (fun _ v => Separation.unit_product (SaddleMellin.clip_bound _) (hc' k v)) (by simp)

end QuadraticTwists.Scaled
