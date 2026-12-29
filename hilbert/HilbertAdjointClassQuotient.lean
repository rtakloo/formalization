import HilbertAdjointRayQuotient
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.NumberTheory.NumberField.ClassNumber

/-! §29, v1 lines 6850–6854. The idelic form of the finiteness of the
class group: the idèle classes have a finite quotient whose kernel is
represented by idèles that are units at every finite place. An idèle is
sent to the fractional ideal with its valuations, two idèles with
equivalent ideals differ by a principal idèle and a unit idèle, and
Mathlib's finiteness of the class group of a number field applies. With
`adjoint_ray_quotient` this gives the finite narrow ray quotient used
for the twisting characters, with no arithmetic hypothesis. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter IsDedekindDomain
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

/-- The valuation of a nonzero element is the multiplicity of the prime
in its principal fractional ideal. -/
theorem adjoint_principal_count {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) (α : K) (hα : α ≠ 0) :
    v.valuation K α = ((Multiplicative.ofAdd
      (-(FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ α))) : Multiplicative ℤ) :
        WithZero (Multiplicative ℤ)) := by
  obtain ⟨r,s,hs,rfl⟩ := IsFractionRing.div_surjective (A := R) α
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hr : r ≠ 0 := by
    rintro rfl
    exact hα (by rw [map_zero,zero_div])
  have hI : FractionalIdeal.spanSingleton R⁰ (algebraMap R K r / algebraMap R K s) ≠ 0 := by
    rw [Ne,FractionalIdeal.spanSingleton_eq_zero_iff]
    exact hα
  have h := FractionalIdeal.count_well_defined K v hI (a := s) (J := Ideal.span {r}) (by
    rw [FractionalIdeal.coeIdeal_span_singleton,FractionalIdeal.spanSingleton_mul_spanSingleton,
      div_eq_inv_mul])
  have e1 : v.valuation K (algebraMap R K r) = v.intValuationDef r :=
    HeightOneSpectrum.valuation_eq_intValuationDef v r
  have e2 : v.valuation K (algebraMap R K s) = v.intValuationDef s :=
    HeightOneSpectrum.valuation_eq_intValuationDef v s
  rw [h,map_div₀,e1,e2,v.intValuationDef_if_neg hr,v.intValuationDef_if_neg hs0,
    ← WithZero.coe_div,← ofAdd_sub]
  congr 2
  ring

theorem adjoint_norm_one_iff {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) : ‖x‖ = 1 ↔ Valued.v x = 1 := by
  constructor
  · intro h
    exact le_antisymm ((completion_le v x).mp h.le)
      (not_lt.mp fun hl => (ne_of_lt ((completion_lt v x).mpr hl)) h)
  · intro h
    exact le_antisymm ((completion_le v x).mpr h.le)
      (not_lt.mp fun hl => (ne_of_lt ((completion_lt v x).mp hl)) h)

theorem adjoint_comm_three {G : Type} [CommGroup G] (x z a : G) :
    (x⁻¹ * z * a⁻¹) * (x * a) = z := by
  rw [mul_assoc (x⁻¹ * z),← mul_assoc a⁻¹,mul_comm a⁻¹ x,mul_assoc x,inv_mul_cancel,mul_one,
    mul_comm x⁻¹ z,inv_mul_cancel_right]

theorem adjoint_idele_exponent {F : Type} [Field F] [NumberField F]
    (y : (AdeleRing (𝓞 F) F)ˣ) (v : HeightOneSpectrum (𝓞 F)) :
    ∃ n : ℤ, Valued.v (y.val.2 v) =
      ((Multiplicative.ofAdd (-n) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  have hm : (y⁻¹).val.2 v * y.val.2 v = 1 :=
    congrArg (fun a : AdeleRing (𝓞 F) F => a.2 v) y.inv_mul
  have hne : Valued.v (y.val.2 v) ≠ 0 := by
    intro h0
    have h := congrArg Valued.v hm
    rw [map_mul,h0,mul_zero,map_one] at h
    exact zero_ne_one h
  obtain ⟨a,ha⟩ := WithZero.ne_zero_iff_exists.mp hne
  exact ⟨-(Multiplicative.toAdd a),by rw [neg_neg,ofAdd_toAdd]; exact ha.symm⟩

theorem adjoint_idele_cofinite {F : Type} [Field F] [NumberField F]
    (y : (AdeleRing (𝓞 F) F)ˣ) (e : HeightOneSpectrum (𝓞 F) → ℤ)
    (he : ∀ v, Valued.v (y.val.2 v) =
      ((Multiplicative.ofAdd (-(e v)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))) :
    ∀ᶠ v in cofinite, e v = 0 := by
  filter_upwards [y.val.2.property,(y⁻¹).val.2.property] with v h1 h2
  have h1 : Valued.v (y.val.2 v) ≤ 1 := h1
  have h2 : Valued.v ((y⁻¹).val.2 v) ≤ 1 := h2
  have hm : (y⁻¹).val.2 v * y.val.2 v = 1 :=
    congrArg (fun a : AdeleRing (𝓞 F) F => a.2 v) y.inv_mul
  have hv : Valued.v ((y⁻¹).val.2 v) * Valued.v (y.val.2 v) = 1 := by
    rw [← map_mul,hm,map_one]
  have h1' : Valued.v (y.val.2 v) = 1 :=
    le_antisymm h1 (hv.symm.le.trans ((mul_le_mul_right' h2 _).trans_eq (one_mul _)))
  rw [he v] at h1'
  have h0 : -(e v) = 0 := ofAdd_eq_one.mp (WithZero.coe_inj.mp (h1'.trans WithZero.coe_one.symm))
  exact neg_eq_zero.mp h0

/-- The fractional ideal with prescribed multiplicities, as a unit. -/
def adjointIdeleIdeal {F : Type} [Field F] [NumberField F]
    (e : HeightOneSpectrum (𝓞 F) → ℤ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 F),
    (Units.mk0 (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F)
      (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)) ^ (e v)

theorem adjoint_idele_ideal_count {F : Type} [Field F] [NumberField F]
    (e : HeightOneSpectrum (𝓞 F) → ℤ) (he : ∀ᶠ v in cofinite, e v = 0)
    (v : HeightOneSpectrum (𝓞 F)) :
    FractionalIdeal.count F v (adjointIdeleIdeal e : FractionalIdeal (𝓞 F)⁰ F) = e v := by
  have hfin : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) =>
      (Units.mk0 (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F)
        (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)) ^ (e v)).Finite := by
    refine (eventually_cofinite.mp he).subset ?_
    intro w hw h0
    exact (Function.mem_mulSupport.mp hw) (by simp only [h0,zpow_zero])
  have hc : ((adjointIdeleIdeal e : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ (e v) := by
    unfold adjointIdeleIdeal
    refine (MonoidHom.map_finprod (Units.coeHom (FractionalIdeal (𝓞 F)⁰ F)) hfin).trans ?_
    refine finprod_congr fun w => ?_
    simp only [Units.coeHom_apply,Units.val_zpow_eq_zpow_val,Units.val_mk0]
  rw [hc]
  exact FractionalIdeal.count_finprod F v e he

/-- Idèles that are units at every finite place. -/
def adjointUnitIdeles (F : Type) [Field F] [NumberField F] :
    Subgroup (AdeleRing (𝓞 F) F)ˣ where
  carrier := {y | ∀ w : FinitePlace F, ‖(mellinFiniteUnit w y).val‖ = 1}
  one_mem' := by
    intro w
    have e : mellinFiniteUnit w 1 = 1 := map_one (Units.map (finiteAxisCoord w).toMonoidHom)
    rw [e,Units.val_one,norm_one]
  mul_mem' := by
    intro a b ha hb w
    have e : mellinFiniteUnit w (a * b) = mellinFiniteUnit w a * mellinFiniteUnit w b :=
      map_mul (Units.map (finiteAxisCoord w).toMonoidHom) a b
    rw [e,Units.val_mul,norm_mul,ha w,hb w,one_mul]
  inv_mem' := by
    intro a ha w
    have e : mellinFiniteUnit w a⁻¹ = (mellinFiniteUnit w a)⁻¹ :=
      map_inv (Units.map (finiteAxisCoord w).toMonoidHom) a
    rw [e,Units.val_inv_eq_inv_val,norm_inv,ha w,inv_one]

set_option maxHeartbeats 9000000 in
/-- Finiteness of the class group in idelic form. -/
theorem adjoint_class_quotient {F : Type} [Field F] [NumberField F] :
    ∃ (R₀ : Type) (_ : CommGroup R₀) (_ : Fintype R₀) (π₀ : mellinClass F →* R₀),
      ∀ x, π₀ x = 1 → ∃ y : (AdeleRing (𝓞 F) F)ˣ, (y : mellinClass F) = x ∧
        ∀ w, ‖(mellinFiniteUnit w y).val‖ = 1 := by
  let N : Subgroup (mellinClass F) := (adjointUnitIdeles F).map
    (QuotientGroup.mk' (Units.map (algebraMap F (AdeleRing (𝓞 F) F)).toMonoidHom).range)
  choose e he using fun y : (AdeleRing (𝓞 F) F)ˣ => fun v : HeightOneSpectrum (𝓞 F) =>
    adjoint_idele_exponent y v
  have hcof (y : (AdeleRing (𝓞 F) F)ˣ) := adjoint_idele_cofinite y (e y) (he y)
  haveI : Finite ((FractionalIdeal (𝓞 F)⁰ F)ˣ ⧸ (toPrincipalIdeal (𝓞 F) F).range) :=
    Finite.of_equiv _ (ClassGroup.equiv (R := 𝓞 F) F).toEquiv
  let code : mellinClass F → (FractionalIdeal (𝓞 F)⁰ F)ˣ ⧸ (toPrincipalIdeal (𝓞 F) F).range :=
    fun ξ => QuotientGroup.mk (adjointIdeleIdeal (e (Quotient.out ξ)))
  have key (ξ ζ : mellinClass F) (h : code ξ = code ζ) : ξ⁻¹ * ζ ∈ N := by
    obtain ⟨α,hα⟩ := MonoidHom.mem_range.mp (QuotientGroup.eq.mp h)
    let x : (AdeleRing (𝓞 F) F)ˣ := Quotient.out ξ
    let z : (AdeleRing (𝓞 F) F)ˣ := Quotient.out ζ
    let a : (AdeleRing (𝓞 F) F)ˣ := Units.map (algebraMap F (AdeleRing (𝓞 F) F)).toMonoidHom α
    have hJ : (adjointIdeleIdeal (e z) : FractionalIdeal (𝓞 F)⁰ F) =
        (adjointIdeleIdeal (e x) : FractionalIdeal (𝓞 F)⁰ F) *
          FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F) := by
      rw [← coe_toPrincipalIdeal,hα,← Units.val_mul,mul_inv_cancel_left]
    have hα0 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F) ≠ 0 := by
      rw [Ne,FractionalIdeal.spanSingleton_eq_zero_iff]
      exact α.ne_zero
    refine Subgroup.mem_map.mpr ⟨x⁻¹ * z * a⁻¹,?_,?_⟩
    · intro w
      apply (adjoint_norm_one_iff w.maximalIdeal _).mpr
      have hprod : (x⁻¹ * z * a⁻¹).val.2 w.maximalIdeal *
          (x.val.2 w.maximalIdeal * a.val.2 w.maximalIdeal) = z.val.2 w.maximalIdeal :=
        congrArg (fun t : (AdeleRing (𝓞 F) F)ˣ => t.val.2 w.maximalIdeal)
          (adjoint_comm_three x z a)
      have hv := congrArg Valued.v hprod
      rw [map_mul,map_mul] at hv
      have ha : Valued.v (a.val.2 w.maximalIdeal) = ((Multiplicative.ofAdd
          (-(FractionalIdeal.count F w.maximalIdeal
            (FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F)))) : Multiplicative ℤ) :
            WithZero (Multiplicative ℤ)) := by
        rw [← adjoint_principal_count w.maximalIdeal (α : F) α.ne_zero]
        exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w.maximalIdeal (α : F)
      have hc : e z w.maximalIdeal = e x w.maximalIdeal +
          FractionalIdeal.count F w.maximalIdeal
            (FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F)) := by
        have h3 := congrArg (FractionalIdeal.count F w.maximalIdeal) hJ
        rw [adjoint_idele_ideal_count _ (hcof z),
          FractionalIdeal.count_mul F w.maximalIdeal (Units.ne_zero _) hα0,
          adjoint_idele_ideal_count _ (hcof x)] at h3
        exact h3
      rw [he z,he x,ha,hc,← WithZero.coe_mul,← ofAdd_add,neg_add] at hv
      exact mul_right_cancel₀ WithZero.coe_ne_zero (hv.trans (one_mul _).symm)
    · rw [map_mul,map_mul,map_inv,map_inv]
      have hx : QuotientGroup.mk' (Units.map
          (algebraMap F (AdeleRing (𝓞 F) F)).toMonoidHom).range x = ξ :=
        QuotientGroup.out_eq' ξ
      have hz : QuotientGroup.mk' (Units.map
          (algebraMap F (AdeleRing (𝓞 F) F)).toMonoidHom).range z = ζ :=
        QuotientGroup.out_eq' ζ
      have ha1 : QuotientGroup.mk' (Units.map
          (algebraMap F (AdeleRing (𝓞 F) F)).toMonoidHom).range a = 1 :=
        (QuotientGroup.eq_one_iff a).mpr ⟨α,rfl⟩
      rw [hx,hz,ha1]
      exact mul_one (ξ⁻¹ * ζ)
  obtain ⟨R,gR,fR,π,_,hker⟩ := adjoint_code_quotient N code key
  refine ⟨R,gR,fR,π,?_⟩
  intro x hx
  obtain ⟨y0,hy0,hx0⟩ := Subgroup.mem_map.mp (hker x hx)
  exact ⟨y0,hx0,hy0⟩

/-- The finite narrow ray quotient for every modulus supported in E:
the hypothesis `ray` of `adjoint_lift_fiber`, with no arithmetic input. -/
theorem adjoint_narrow_ray {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (E : Finset (FinitePlace F)) :
    ∀ m : FinitePlace F → ℕ, (∀ w ∉ E, m w = 0) →
      ∃ (R : Type) (_ : CommGroup R) (_ : Fintype R) (π : mellinClass F →* R),
        Function.Surjective π ∧ ∀ x, π x = 1 → ∃ y : (AdeleRing (𝓞 F) F)ˣ,
          (y : mellinClass F) = x ∧ (∀ v, 0 < (mellinRealUnit v y).val) ∧
          ∀ w, adjointRayUnit w (m w) (mellinFiniteUnit w y) :=
  adjoint_ray_quotient E adjoint_class_quotient

end QuadraticTwists.Hilbert.Hecke
