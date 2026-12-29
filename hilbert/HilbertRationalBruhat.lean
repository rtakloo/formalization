import HilbertOrbits

/-! §25. Rational PGL₂ as invertible matrices modulo the center.
The upper representatives use top-right entry -b. Open representatives
use first diagonal entry -x so the index shifts on the adelic plane
are both positive. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Matrix
variable (F : Type) [Field F]
local notation "M₂" => Matrix (Fin 2) (Fin 2) F
abbrev GLRep := {M : M₂ // M.det ≠ 0}

def rationalRel : Setoid (GLRep F) where
  r M N := ∃ c : Fˣ, (c:F) • M.val = N.val
  iseqv := by
    constructor
    · exact fun M => ⟨1,by simp⟩
    · rintro M N ⟨c,h⟩
      exact ⟨c⁻¹,by rw [← h,Units.val_inv_eq_inv_val,inv_smul_smul₀ c.ne_zero]⟩
    · rintro M N P ⟨c,h⟩ ⟨d,e⟩
      exact ⟨d*c,by rw [Units.val_mul,MulAction.mul_smul,h,e]⟩

abbrev RationalPGL := Quotient (rationalRel F)
abbrev BruhatIndex := (Fˣ × F) ⊕ (Fˣ × (F × F))
variable {F}

def upperRep (r : Fˣ) (b : F) : M₂ := !![(r:F),-b;0,1]

def bruhatRep : BruhatIndex F → GLRep F
  | .inl (r,b) => ⟨upperRep r b, by simp [upperRep,det_fin_two]⟩
  | .inr (d,x,y) => ⟨cell (-x) y (d:F), by simp [cell_det]⟩

def bruhatClass (a : BruhatIndex F) : RationalPGL F :=
  Quotient.mk _ (bruhatRep a)

theorem bruhat_inj : Function.Injective (bruhatClass (F:=F)) := by
  rintro (⟨r,b⟩|⟨d,x,y⟩) (⟨r',b'⟩|⟨d',x',y'⟩) h <;>
    obtain ⟨c,hc⟩ := Quotient.exact h
  · have h1 : (c:F) = 1 := by simpa [bruhatRep,upperRep] using congrArg (fun M => M 1 1) hc
    rw [h1,one_smul] at hc
    have hr : r = r' := Units.ext (by simpa [bruhatRep,upperRep] using congrArg (fun M => M 0 0) hc)
    have hb : b = b' := by simpa [bruhatRep,upperRep] using congrArg (fun M => M 0 1) hc
    rw [hr,hb]
  · have e := congrArg (fun M => M 1 0) hc
    simp [bruhatRep,upperRep,cell] at e
  · have e := congrArg (fun M => M 1 0) hc
    simp [bruhatRep,upperRep,cell] at e
  · obtain ⟨_,hx,hy,hd⟩ := cell_unique hc
    rw [neg_inj.mp hx,hy,Units.ext hd]

theorem bruhat_surj : Function.Surjective (bruhatClass (F:=F)) := by
  intro z
  obtain ⟨⟨M,hM⟩,rfl⟩ := Quotient.mk_surjective z
  by_cases hc : M 1 0 = 0
  · have h : M 0 0 * M 1 1 ≠ 0 := by simpa [det_fin_two,hc] using hM
    have hd := right_ne_zero_of_mul h
    let r := Units.mk0 (M 0 0 / M 1 1) (div_ne_zero (left_ne_zero_of_mul h) hd)
    refine ⟨.inl (r,-(M 0 1/M 1 1)),Eq.symm (Quotient.sound ?_)⟩
    refine ⟨Units.mk0 (M 1 1)⁻¹ (inv_ne_zero hd),?_⟩
    change (M 1 1)⁻¹ • M = upperRep r _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperRep,r,hc,div_eq_mul_inv,hd,mul_comm]
    ring
  let d := Units.mk0 (M.det/(M 1 0)^2) (div_ne_zero hM (pow_ne_zero _ hc))
  refine ⟨.inr (d,-(M 0 0/M 1 0),M 1 1/M 1 0),Eq.symm (Quotient.sound ?_)⟩
  refine ⟨Units.mk0 (M 1 0)⁻¹ (inv_ne_zero hc),?_⟩
  change (M 1 0)⁻¹ • M = cell _ _ _
  rw [neg_neg]
  exact cell_normalize M hc

def bruhatEquiv : BruhatIndex F ≃ RationalPGL F :=
  Equiv.ofBijective bruhatClass ⟨bruhat_inj,bruhat_surj⟩

theorem bruhat_sum (f : RationalPGL F → ℂ) (h : Summable f) :
    ∑' g, f g =
      (∑' r : Fˣ, ∑' b : F, f (bruhatClass (.inl (r,b)))) +
      ∑' p : Fˣ × (F × F), f (bruhatClass (.inr p)) := by
  have hs := bruhatEquiv.summable_iff.mpr h
  have hu := hs.comp_injective Sum.inl_injective
  have ho := hs.comp_injective Sum.inr_injective
  exact (bruhatEquiv.tsum_eq f).symm.trans
    ((Summable.tsum_sum hu ho).trans (congrArg (· + _) hu.tsum_prod))

end QuadraticTwists.Hilbert.Hecke
