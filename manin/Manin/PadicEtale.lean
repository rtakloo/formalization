import Manin.EtaleCoordinates
import Manin.PadicUnramified
import Manin.PadicJoint
import Manin.PadicUnscale

/-! Lemma 6.3. An integral element of an affine étale chart gives
a congruence-preserving numerator throughout its centered disk. -/
namespace Manin
open IsLocalRing

abbrev PadicChartRing (p d : ℕ) [Fact p.Prime] :=
  MvPolynomial (Option (Fin (d - 1))) ℤ_[p]

variable {p d : ℕ} [Fact p.Prime] {A : Type} [CommRing A]
    [Algebra (PadicChartRing p d) A] [Algebra.FormallyEtale (PadicChartRing p d) A]

noncomputable def padicTranslatedEval (P : PadicChartRing p d)
    (b : Fin (d - 1) → ℤ_[p]) (y : PadicTangents p d) (x : ℤ_[p]) : ℤ_[p] :=
  MvPolynomial.eval (fun i : Option (Fin (d - 1)) =>
    i.elim x (fun j => b j + (y j).val)) P

theorem padic_translated_numerator (P : PadicChartRing p d)
    (b : Fin (d - 1) → ℤ_[p]) (y : PadicTangents p d) :
    PadicNumerator (padicTranslatedEval P b y) := by
  let Q := Polynomial.map (MvPolynomial.eval (fun j => b j + (y j).val))
    (MvPolynomial.optionEquivLeft _ _ P)
  have hQ : (fun x => Q.eval x) = padicTranslatedEval P b y := by
    funext x
    exact (MvPolynomial.optionEquivLeft_elim_eval (R := ℤ_[p]) (S₁ := Fin (d - 1))
      (fun j => b j + (y j).val) x P).symm
  rw [← hQ]
  exact padic_numerator_polynomial Q

theorem padic_etale_lifts (g : A →+* ZMod p) (b : Fin (d - 1) → ℤ_[p])
    (hg : ∀ P : PadicChartRing p d, g (algebraMap (PadicChartRing p d) A P) =
      PadicInt.toZMod (MvPolynomial.eval (fun i : Option (Fin (d - 1)) => i.elim 0 b) P)) :
    ∃ F : PadicTangents p d → ℤ_[p] → A →+* ℤ_[p],
      (∀ y x a, PadicInt.toZMod (F y x a) = g a) ∧
      (∀ y x, PadicInt.toZMod x = 0 → ∀ P : PadicChartRing p d,
        F y x (algebraMap (PadicChartRing p d) A P) = padicTranslatedEval P b y x) := by
  let C (y : PadicTangents p d) (x : ℤ_[p]) (i : Option (Fin (d - 1))) :=
    i.elim ((p : ℤ_[p]) * padicUnscale p x) (fun j => b j + (y j).val)
  have hc (y : PadicTangents p d) (x : ℤ_[p]) (i : Option (Fin (d - 1))) :
      C y x i - i.elim 0 b ∈ maximalIdeal ℤ_[p] := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
    cases i with
    | none => simp [C]
    | some j => simpa only [C,Option.elim_some,add_sub_cancel_left] using (y j).property
  have h (y : PadicTangents p d) (x : ℤ_[p]) :=
    (etale_coordinates (I := maximalIdeal ℤ_[p]) PadicInt.residueField g (fun i : Option (Fin (d - 1)) => i.elim 0 b) hg
      (C y x) (hc y x)).exists
  choose F hF using h
  refine ⟨F,fun y x => (hF y x).1,?_⟩
  intro y x hx P
  rw [(hF y x).2]
  unfold C padicTranslatedEval
  rw [mul_padicUnscale hx]

theorem padic_etale_numerator (g : A →+* ZMod p) (b : Fin (d - 1) → ℤ_[p])
    {F : PadicTangents p d → ℤ_[p] → A →+* ℤ_[p]}
    (hr : ∀ y x a, PadicInt.toZMod (F y x a) = g a)
    (hc : ∀ y x, PadicInt.toZMod x = 0 → ∀ P : PadicChartRing p d,
      F y x (algebraMap (PadicChartRing p d) A P) = padicTranslatedEval P b y x)
    (a : A) (y : PadicTangents p d) : PadicNumerator (fun x => F y x a) := by
  intro S _ π w z h
  have hz (t : ℤ_[p]) : PadicInt.toZMod ((p : ℤ_[p]) * t) = 0 := by simp
  refine padic_unramified_eval (R := PadicChartRing p d)
    (f := F y (p * w)) (g := F y (p * z))
    (fun b => (hr _ _ b).trans (hr _ _ b).symm) π ?_ a
  intro P
  rw [hc _ _ (hz w),hc _ _ (hz z)]
  exact padic_translated_numerator P b y S π w z h

end Manin
