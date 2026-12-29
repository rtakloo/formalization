import HilbertHarmonicAxisGood
import HilbertHarmonicRamifiedCharacter
import HilbertHarmonicLevelEigen

/-! §22, line 5097. Localization of the rational Hecke representatives.
Only the omitted places use right level invariance. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain.HeightOneSpectrum
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
local notation "P" => FinitePlace ℚ
local notation "G" => TraceGroup ℚ
local notation "Q" => TraceQuotient ℚ
local notation "Λ" => MonoidHom.range (diagonalPGL ℚ)

theorem harmonic_good_omitted (v : P) (j : ℕ) (d : ℚ) (hd : d ≠ 0)
    (hu : ‖finiteEmbedding v d‖ = 1) (r : ℕ) :
    (((harmonicGoodRep j d hd).1 v)⁻¹) ∈ kOneImage v r := by
  let a : (LocalMat ℚ)ˣ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![1,(j:ℚ);0,d] (by simpa [Matrix.det_fin_two] using hd)
  change ((localClass (mapUnits₂ (finiteEmbedding v) a))⁻¹)⁻¹ ∈ _
  rw [inv_inv,kOneImage_eq]
  let b : InvertibleAt v := ⟨!![1,(j:fieldAt v);0,finiteEmbedding v d], by
    simpa [Matrix.det_fin_two] using ((map_ne_zero_iff (finiteEmbedding v) (finiteEmbedding v).injective).mpr hd)⟩
  have hj : ‖(j:fieldAt v)‖ ≤ 1 := by
    rw [completion_le,← map_natCast (algebraMap (𝓞 ℚ) (fieldAt v)),
      valuedAdicCompletion_eq_valuation]
    exact v.maximalIdeal.valuation_le_one _
  refine ⟨b,?_,?_⟩
  · change levelRep v r b
    have hv := (completion_le v.maximalIdeal (finiteEmbedding v d)).mp hu.le
    simp [levelRep,b,Matrix.det_fin_two,hj]
    simpa using And.intro hu hv
  change localClass (detUnit b) = localClass (mapUnits₂ (finiteEmbedding v) a)
  apply congrArg localClass
  apply Units.ext
  rw [mapUnits₂_val,detUnit_val]
  change b.val = (finiteEmbedding v).mapMatrix !![1,(j:ℚ);0,d]
  ext i k
  fin_cases i <;> fin_cases k <;> simp [b,RingHom.mapMatrix_apply]

def harmonicGoodAt (v : P) (j : ℕ) (d : ℚ) (hd : d ≠ 0) : LocalPGL (fieldAt v) :=
  localClass (detUnit ⟨!![finiteEmbedding v d,-(j:fieldAt v);0,1],
    by simpa [Matrix.det_fin_two] using ((map_ne_zero_iff (finiteEmbedding v) (finiteEmbedding v).injective).mpr hd)⟩)

theorem harmonic_good_at (v : P) (j : ℕ) (d : ℚ) (hd : d ≠ 0) :
    (harmonicGoodRep j d hd).1 v = harmonicGoodAt v j d hd := by
  let a : (LocalMat ℚ)ˣ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![1,(j:ℚ);0,d] (by simpa [Matrix.det_fin_two] using hd)
  change (localClass (mapUnits₂ (finiteEmbedding v) a))⁻¹ = _
  rw [inv_eq_iff_mul_eq_one,harmonicGoodAt,← map_mul]
  apply (QuotientGroup.eq_one_iff (N:=localScalars (fieldAt v)) _).mpr
  refine ⟨Units.mk0 (finiteEmbedding v d) ((map_ne_zero_iff (finiteEmbedding v) (finiteEmbedding v).injective).mpr hd),?_⟩
  rw [Units.val_mul,mapUnits₂_val,detUnit_val]
  have he : a.val = !![1,(j:ℚ);0,d] := rfl
  rw [he]
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [RingHom.mapMatrix_apply,Matrix.mul_apply,Fin.sum_univ_two]

variable (N : Ideal (𝓞 ℚ)) (φ : Q → ℂ)
  (lev : ∀ a ∈ KLLevelSet N, ∀ y, φ (quotientRight Λ (a,1) y) = φ y)

include lev in
theorem harmonic_good_insert (w : P) (j : ℕ) (d : ℚ) (hd : d ≠ 0)
    (hu : ∀ v : P, v ≠ w → ‖finiteEmbedding v d‖ = 1) (x : Q) :
    φ (quotientRight Λ (harmonicGoodRep j d hd) x) =
      φ (quotientRight Λ (ttFiniteInsert w (harmonicGoodAt w j d hd),1) x) := by
  rw [← harmonic_good_at]
  let g := (harmonicGoodRep j d hd).1
  let b := g⁻¹ * ttFiniteInsert w (g w)
  have hb : b ∈ KLLevelSet N := by
    intro v
    change (g v)⁻¹ * (ttFiniteInsert w (g w) v) ∈ _
    by_cases h : v = w
    · subst v
      rw [tt_finsert_same, inv_mul_cancel]
      exact harmonic_kl_one N w
    rw [tt_finsert_other _ _ h, mul_one]
    exact harmonic_good_omitted v j d hd (hu v h) _
  have e := lev b hb (quotientRight Λ (harmonicGoodRep j d hd) x)
  rw [quotientRight_apply, show harmonicGoodRep j d hd * (b,1) =
      (ttFiniteInsert w (g w),1) from Prod.ext (mul_inv_cancel_left g _) (one_mul _)] at e
  exact e.symm

/- The degree-one local sum is normalized by the inverse square root
of the residue cardinality. At the last representative [1/p,0;0,1]
has the same class as [1,0;0,p]. -/
include lev in
theorem harmonic_good_local (n p : ℕ) (hp : p.Prime) (l : ℂ)
    (eigen : ∀ x : Q,
      (Real.sqrt p : ℂ)⁻¹ * ((∑ j ∈ Finset.range p, φ (quotientRight Λ
        (ttFiniteInsert (harmonicRatPlace p)
          (harmonicGoodAt (harmonicRatPlace p) j p (by exact_mod_cast hp.ne_zero)),1) x)) +
        φ (quotientRight Λ (ttFiniteInsert (harmonicRatPlace p)
          (harmonicGoodAt (harmonicRatPlace p) 0 (p:ℚ)⁻¹
            (inv_ne_zero (by exact_mod_cast hp.ne_zero))),1) x)) = l * φ x) :
    harmonicTranslateLaw (harmonicUpperAxis n φ) p ((p:ℂ)^(2*n+1))
      ((p:ℂ)^n * (Real.sqrt p : ℂ) * l) := by
  have hu (v : P) (h : v ≠ harmonicRatPlace p) : ‖finiteEmbedding v (p:ℚ)‖ = 1 := by
    rw [map_natCast]
    exact harmonic_local_other v p hp (fun e => h ((harmonic_rat_inverse v).symm.trans
      (congrArg harmonicRatPlace e)))
  have hi (v : P) (h : v ≠ harmonicRatPlace p) : ‖finiteEmbedding v (p:ℚ)⁻¹‖ = 1 := by
    rw [map_inv₀,norm_inv,hu v h,inv_one]
  apply harmonic_good_translate n p hp.pos φ l
  intro x
  have hs : (Real.sqrt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.2 (by exact_mod_cast hp.pos)).ne'
  have hlast := harmonic_good_insert N φ lev (harmonicRatPlace p) 0 (p:ℚ)⁻¹ (inv_ne_zero (by exact_mod_cast hp.ne_zero)) hi x
  rw (config := {occs := .pos [1]}) [Nat.cast_zero] at hlast
  rw [hlast]
  simp_rw [harmonic_good_insert N φ lev (harmonicRatPlace p) _ (p:ℚ) (by exact_mod_cast hp.ne_zero) hu]
  rw [mul_assoc]
  have he := congrArg (fun y : ℂ => (Real.sqrt p : ℂ) * y) (eigen x)
  simpa only [mul_inv_cancel_left₀ hs] using he

end QuadraticTwists.Hilbert.Hecke
