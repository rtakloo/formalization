import QuadraticTwists.DoubleBasic

/-!
# Double Poisson summation in §§5 and 9

Apply the standard translated-lattice formula to each coset separately.
Reindex each integer by two remainders and the final quotient. The
two repetition counts can differ, but the common period is cQ.
-/
noncomputable section
namespace QuadraticTwists.DoublePoisson

open Arithmetic Poisson Finset MeasureTheory
open scoped ContDiff
variable {Q c : ℕ} {D E : Primitive}

abbrev Digits (c : ℕ) (i : Period Q D) := Fin D.q × Fin (i.copies*c)

def residue (i : Period Q D) (x : Digits c i) : ℤ :=
  x.1.val + (D.q:ℤ)*x.2.val

theorem period (c : ℕ) (i : Period Q D) : c*Q = D.q * (i.copies*c) := by
  conv_lhs => rw [i.exact_period]
  ring

variable [NeZero c]

def lift (c : ℕ) [NeZero c] (i : Period Q D) : Digits c i × ℤ ≃ ℤ := by
  haveI : NeZero D.q := ⟨D.pos.ne'⟩
  haveI : NeZero (i.copies*c) := ⟨(Nat.mul_pos i.pos (NeZero.pos _)).ne'⟩
  exact (Equiv.prodAssoc _ _ _).trans <|
    (Equiv.prodComm _ _).trans <|
    (Equiv.prodCongr ((Equiv.prodComm _ _).trans (Int.divModEquiv (i.copies*c)).symm)
      (Equiv.refl _)).trans (Int.divModEquiv D.q).symm

theorem lift_apply (i : Period Q D) (x : Digits c i) (u : ℤ) :
    lift c i (x,u) = residue i x + ((c*Q:ℕ):ℤ)*u := by
  change (u * ((i.copies*c:ℕ):ℤ) + x.2.val) * D.q + x.1.val = _
  rw [residue,period c i,Nat.cast_mul D.q]
  ring

theorem phase_period (t x u : ℤ) :
    phase c t (x + c*u) = phase c t x := by
  have hc : (c:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  unfold phase
  rw [← mul_one (Complex.exp (_ * (x:ℂ) / _)), ← Complex.exp_int_mul_two_pi_mul_I (t*u),
    ← Complex.exp_add]
  push_cast
  congr 1
  field_simp
  ring


theorem phase_add (N : ℕ) (t s x : ℤ) :
    phase N t x * phase N s x = phase N (t+s) x := by
  unfold phase
  rw [← Complex.exp_add,Int.cast_add]
  congr 1
  ring

theorem phase_norm (N : ℕ) (t x : ℤ) : ‖phase N t x‖ = 1 := by
  have h : 2 * (Real.pi:ℂ) * Complex.I * (t:ℂ) * (x:ℂ) / (N:ℂ) =
      ((2*Real.pi*t*x/N : ℝ):ℂ) * Complex.I := by push_cast; ring
  rw [phase,h,Complex.norm_exp_ofReal_mul_I]

theorem qpos (i : Period Q D) : 0 < Q := by
  rw [i.exact_period]
  exact Nat.mul_pos i.pos D.pos

theorem phase_scale (hQ : 0 < Q) (t x : ℤ) :
    phase (c*Q) (Q*t) x = phase c t x := by
  have hp : (Q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  have hc : (c:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  unfold phase
  push_cast
  congr 1
  field_simp
  ring


def twist (D : Primitive) (c : ℕ) (t x : ℤ) := D.χ x * phase c t x

theorem periodic (i : Period Q D) (t x n : ℤ) :
    twist D c t (x + ((c*Q:ℕ):ℤ)*n) = twist D c t x := by
  have eq : ((c*Q:ℕ):ℤ)*n = (D.q:ℤ) * (↑(i.copies*c:ℕ)*n) := by
    rw [period c i,Nat.cast_mul,mul_assoc]
  unfold twist
  rw [show D.χ (x + ((c*Q:ℕ):ℤ)*n) = D.χ x by rw [eq,D.per],Nat.cast_mul,mul_assoc,
    phase_period]

theorem complete (i : Period Q D) (t a : ℤ) :
    D.complete (i.copies*c) ((Q:ℤ)*t+a) =
    (∑ x : Digits c i, twist D c t (residue i x) * phase (c*Q) a (residue i x)) / ↑(c*Q:ℕ) := by
  rw [Primitive.complete,Fintype.sum_prod_type]
  have hQ := qpos i
  simp only [twist,residue,mul_assoc,← phase_scale (c:=c) hQ t,phase_add]
  rw [period c i,Nat.cast_mul D.q]

def both (c : ℕ) [NeZero c] (i : Period Q D) (j : Period Q E) :
    (Digits c i × Digits c j) × (ℤ × ℤ) ≃ ℤ × ℤ :=
  (Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr (lift c i) (lift c j))

theorem both_apply (i : Period Q D) (j : Period Q E)
    (x : Digits c i) (y : Digits c j) (p : ℤ × ℤ) :
    both c i j ((x,y),p) =
    (residue i x + ((c*Q:ℕ):ℤ)*p.1, residue j y + ((c*Q:ℕ):ℤ)*p.2) := by
  change (lift c i (x,p.1),lift c j (y,p.2)) = _
  rw [lift_apply,lift_apply]

def term (D E : Primitive) (c : ℕ) (t u : ℤ) (F : ℝ × ℝ → ℂ) (p : ℤ × ℤ) :=
  twist D c t p.1 * twist E c u p.2 * F (p.1,p.2)

theorem bounded (D : Primitive) (c : ℕ) (t x : ℤ) :
    ‖twist D c t x‖ ≤ 1 := by
  rw [twist,norm_mul,phase_norm,mul_one]
  exact D.bound x

omit [NeZero c] in
theorem summable (H : Formula) (D E : Primitive) (c : ℕ) (t u : ℤ) (F : ℝ × ℝ → ℂ)
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    Summable (term D E c t u F) := by
  have hd : Summable (fun p : ℤ × ℤ => F (p.1,p.2)) := by
    simpa using (H F hF hc 1 one_pos 0 0).1
  apply Summable.of_norm_bounded _ hd.norm
  intro p
  rw [term,norm_mul,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (bounded D _ _ _) (norm_nonneg _)
    (bounded E _ _ _))


theorem coset (H : Formula) (i : Period Q D) (j : Period Q E)
    (t u : ℤ) (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (x : Digits c i) (y : Digits c j) :
    HasSum (fun z : ℤ × ℤ =>
      (twist D c t (residue i x) * phase (c*Q) z.1 (residue i x)) *
      (twist E c u (residue j y) * phase (c*Q) z.2 (residue j y)) /
      ((c*Q:ℕ):ℂ)^2 * transform (c*Q) F z)
      (∑' p : ℤ × ℤ, term D E c t u F (both c i j ((x,y),p))) := by
  have hf := (H F hF hc (c*Q) (Nat.mul_pos (NeZero.pos _) (qpos i))
    (residue i x) (residue j y)).2
  simp only [both_apply,term,periodic i,periodic j,tsum_mul_left]
  apply (hf.mul_left (twist D c t (residue i x) * twist E c u (residue j y))).congr_fun
  intro z
  ring

theorem twisted (H : Formula) (i : Period Q D) (j : Period Q E)
    (t u : ℤ) (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    HasSum (fun z : ℤ × ℤ => D.complete (i.copies*c) (Q*t+z.1) *
      E.complete (j.copies*c) (Q*u+z.2) * transform (c*Q) F z)
      (∑' p : ℤ × ℤ, term D E c t u F p) := by
  let e := both c i j
  have ht := e.summable_iff.mpr (summable H D E c t u F hF hc)
  rw [← e.tsum_eq,show (∑' x, term D E c t u F (e x)) =
      ∑' r, ∑' p, term D E c t u F (e (r,p)) from ht.tsum_prod,
      tsum_fintype,Fintype.sum_prod_type]
  simp_rw [complete i,complete j,div_mul_div_comm,← sq,Finset.sum_mul,Finset.mul_sum,
    Finset.sum_div,Finset.sum_mul]
  exact hasSum_sum fun x _ => hasSum_sum fun y _ => coset H i j t u F hF hc x y


/-- Kloosterman sums in the original Petersson normalization, including
the one-element ring at c = 1. -/
theorem kloosterman (v m n : ℕ) :
    Petersson.kloosterman (v*m) n c =
    ∑ h : (ZMod c)ˣ, phase c ((v:ℤ)*rep h) m * phase c (rep h⁻¹) n := by
  unfold Petersson.kloosterman Petersson.summand
  rw [← sum_filter]
  symm
  refine sum_bij (fun h _ => ⟨h.val.val,ZMod.val_lt _⟩) ?_ ?_ ?_ ?_
  · exact fun h _ => mem_filter.mpr ⟨mem_univ _,ZMod.val_coe_unit_coprime h⟩
  · intro h _ k _ he
    have hv : h.val.val = k.val.val := congrArg Fin.val he
    exact Units.ext (ZMod.val_injective c hv)
  · intro a ha
    obtain ⟨_,ha'⟩ := mem_filter.mp ha
    refine ⟨ZMod.unitOfCoprime _ ha',mem_univ _,Fin.ext ?_⟩
    change ((ZMod.unitOfCoprime a.val ha' : ZMod c)).val = a.val
    rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt a.isLt]
  · intro h _
    dsimp only
    rw [ZMod.natCast_zmod_val,ZMod.inv_coe_unit,phase,phase,← Complex.exp_add]
    unfold rep
    congr 1
    push_cast
    ring

def grid (D E : Primitive) (v c : ℕ) [NeZero c] (F : ℝ × ℝ → ℂ) (p : ℤ × ℤ) :=
  (∑ h : (ZMod c)ˣ, term D E c ((v:ℤ)*rep h) (rep h⁻¹) F p) / (c:ℂ)

theorem grid_nat (D E : Primitive) (v : ℕ) (F : ℝ × ℝ → ℂ) (p : ℕ × ℕ) :
    grid D E v c F (p.1,p.2) = original D E v c F p := by
  unfold grid term twist original
  rw [kloosterman,Finset.sum_div]
  simp only [Int.cast_natCast,← mul_div_assoc,Finset.mul_sum,Finset.sum_mul,
    Finset.sum_div,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by ring


theorem grid_sum (D E : Primitive) (v : ℕ) (F : ℝ × ℝ → ℂ)
    (hp : ∀ p, F p ≠ 0 → 0 < p.1 ∧ 0 < p.2) :
    ∑' p, grid D E v c F p = ∑' p, original D E v c F p := by
  let ι : ℕ × ℕ → ℤ × ℤ := fun p => (p.1,p.2)
  have hi : Function.Injective ι :=
    (Nat.cast_injective (R:=ℤ)).prodMap (Nat.cast_injective (R:=ℤ))
  have hs : Function.support (grid D E v c F) ⊆ Set.range ι := by
    intro p h
    have he : F (p.1,p.2) ≠ 0 := by
      intro hz
      apply h
      simp only [grid,term,hz,mul_zero,sum_const_zero,zero_div]
    obtain ⟨hx,hy⟩ := hp _ he
    dsimp only at hx hy
    have hx' : 0 < p.1 := by exact_mod_cast hx
    have hy' : 0 < p.2 := by exact_mod_cast hy
    exact ⟨(p.1.toNat,p.2.toNat),Prod.ext (Int.toNat_of_nonneg hx'.le)
      (Int.toNat_of_nonneg hy'.le)⟩
  rw [← hi.tsum_eq hs]
  exact tsum_congr fun p => grid_nat D E v F p


theorem summable_original (H : Formula) (D E : Primitive) (v : ℕ) (F : ℝ × ℝ → ℂ)
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    Summable (original D E v c F) := by
  let ι : ℕ × ℕ → ℤ × ℤ := fun p => (p.1,p.2)
  have hi : Function.Injective ι :=
    (Nat.cast_injective (R:=ℤ)).prodMap (Nat.cast_injective (R:=ℤ))
  have hs : Summable (grid D E v c F) :=
    (summable_sum fun h _ => summable H D E c ((v:ℤ)*rep h) (rep h⁻¹) F hF hc).div_const _
  exact (hs.comp_injective hi).congr (grid_nat D E v F)

/-- The two-dimensional Poisson identity in the common period of §9,
or in the individual period in §5. -/
theorem piece (H : Formula) (i : Period Q D) (j : Period Q E) (v : ℕ)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (hp : ∀ p, F p ≠ 0 → 0 < p.1 ∧ 0 < p.2) :
    HasSum (fun z : ℤ × ℤ => P c i j v z.1 z.2 * transform (c*Q) F z)
      (∑' p, original D E v c F p) := by
  rw [← grid_sum D E v F hp]
  unfold grid P summand
  rw [tsum_div_const,Summable.tsum_finsetSum (f := fun h : (ZMod c)ˣ => term D E c ((v:ℤ)*rep h) (rep h⁻¹) F)
    (fun _ _ => summable H D E c _ _ F hF hc)]
  simp only [show ∀ h : (ZMod c)ˣ, (Q:ℤ)*v*rep h = Q*(v*rep h) from fun h => mul_assoc _ _ _,
    div_mul_eq_mul_div,Finset.sum_mul]
  exact (hasSum_sum fun h _ => twisted H i j ((v:ℤ)*rep h) (rep h⁻¹) F hF hc).div_const _


/-- Zero-frequency subtraction on the same test, without any global
summability assertion for Fourier integrals over distinct boxes. -/
theorem nonzero (H : Formula) (i : Period Q D) (j : Period Q E) (v : ℕ)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (hp : ∀ p, F p ≠ 0 → 0 < p.1 ∧ 0 < p.2) :
    HasSum (fun z : ℤ × ℤ => if z = 0 then 0 else
      P c i j v z.1 z.2 * transform (c*Q) F z)
      ((∑' p, original D E v c F p) - P c i j v 0 0 * transform (c*Q) F 0) := by
  have h := piece (c:=c) H i j v F hF hc hp
  apply (h.sub (hasSum_ite_eq (0 : ℤ × ℤ) (P c i j v 0 0 * transform (c*Q) F 0))).congr_fun
  intro z
  by_cases hz : z = 0 <;> simp [hz]

theorem transform_zero (N : ℕ) (F : ℝ × ℝ → ℂ) :
    transform N F 0 = ∫ x : ℝ, ∫ y : ℝ, F (x,y) := by
  simp [transform]

theorem mixed (H : Formula) (i : Period Q D) (j : Period Q E) (v : ℕ)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (hp : ∀ p, F p ≠ 0 → 0 < p.1 ∧ 0 < p.2) (hlt : E.q < D.q) :
    HasSum (fun z : ℤ × ℤ => if z = 0 then 0 else
      P c i j v z.1 z.2 * transform (c*Q) F z)
      (∑' p, original D E v c F p) := by
  have h := nonzero (c:=c) H i j v F hF hc hp
  rwa [mixed_zero additive i j v hlt,zero_mul,sub_zero] at h

end QuadraticTwists.DoublePoisson
