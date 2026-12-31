import Manin.UnitaryExampleAction

/-! Example 9.4. Descent to lines in the space of homogeneous
coordinates. Scalars are the nonzero fixed elements of the involution.
The chart comparison does not require a division by the section. -/

namespace Manin

variable {K : Type*} [Field K] (σ : K ≃+* K)

theorem unitary_example_affine_trace (hs : Function.Involutive σ) {q : K}
    (hq : σ q = q) (b : K) (p z : K × K) (hp : σ p.2 = -p.2) (hz : σ z.2 = -z.2) :
    σ (unitaryExampleAffine σ q b p z).2 = -(unitaryExampleAffine σ q b p z).2 := by
  let w := unitaryExampleWeight σ b
  have hw : σ (w*σ w) = w*σ w := by rw [map_mul,hs w,mul_comm]
  change σ (w*σ w*z.2 + q*p.2 + (p.1*σ (w*z.1) - w*z.1*σ p.1)/2) =
    -(w*σ w*z.2 + q*p.2 + (p.1*σ (w*z.1) - w*z.1*σ p.1)/2)
  rw [map_add,map_add,map_mul,hw,hz,map_mul σ q,hq,hp,map_div₀,
    unitary_example_bracket_trace σ hs,map_ofNat]
  ring

theorem unitary_example_hom_ne_zero {b : K} (hb : b ≠ 0)
    (s : K) (p : K × K) (t : K × K × K) (ht : t ≠ 0) :
    unitaryExampleHom σ s b p t ≠ 0 := by
  rintro he
  have hr : t.1 = 0 := congrArg Prod.fst he
  have hw : unitaryExampleWeight σ b ≠ 0 :=
    div_ne_zero ((map_ne_zero_iff σ σ.injective).mpr hb) (pow_ne_zero _ hb)
  have hw' := (map_ne_zero_iff σ σ.injective).mpr hw
  have hx : unitaryExampleWeight σ b * t.2.1 = 0 := by
    have h := congrArg (fun v : K × K × K => v.2.1) he
    simpa [unitaryExampleHom,unitaryExampleAffine,hr] using h
  have hx' := (mul_eq_zero.mp hx).resolve_left hw
  have hu : unitaryExampleWeight σ b * σ (unitaryExampleWeight σ b) * t.2.2 = 0 := by
    have h := congrArg (fun v : K × K × K => v.2.2) he
    simpa [unitaryExampleHom,unitaryExampleAffine,hr,hx'] using h
  exact ht (Prod.ext hr (Prod.ext hx' ((mul_eq_zero.mp hu).resolve_left (mul_ne_zero hw hw'))))

abbrev UnitaryExampleVector (σ : K ≃+* K) :=
  {t : K × K × K // σ t.1 = t.1 ∧ σ t.2.2 = -t.2.2 ∧ t ≠ 0}

noncomputable def unitaryExampleLines : Setoid (UnitaryExampleVector σ) where
  r t u := ∃ a : K, σ a = a ∧ a ≠ 0 ∧ u.val = a • t.val
  iseqv := by
    constructor
    · intro t
      exact ⟨1,map_one σ,one_ne_zero,(one_smul K t.val).symm⟩
    · rintro t u ⟨a,ha,hn,hu⟩
      refine ⟨a⁻¹, by rw [map_inv₀,ha],inv_ne_zero hn,?_⟩
      rw [hu,← mul_smul,inv_mul_cancel₀ hn,one_smul]
    · rintro t u v ⟨a,ha,hn,hu⟩ ⟨b,hb,hm,hv⟩
      refine ⟨b*a,by rw [map_mul,hb,ha],mul_ne_zero hm hn,?_⟩
      rw [hv,hu,mul_smul]

variable (hσ : Function.Involutive σ) {s b c : K} (hs : σ s = s)
    (hb : b ≠ 0) (p : K × K) (hp : σ p.2 = -p.2)

noncomputable def unitaryExampleLift (hσ : Function.Involutive σ) {s b : K}
    (hs : σ s = s) (hb : b ≠ 0) (p : K × K) (hp : σ p.2 = -p.2)
    (t : UnitaryExampleVector σ) : UnitaryExampleVector σ :=
  ⟨unitaryExampleHom σ s b p t.val,t.property.1,
    unitary_example_affine_trace σ hσ (q := t.val.1*s)
      (by rw [map_mul,t.property.1,hs]) b p t.val.2 hp t.property.2.1,
    unitary_example_hom_ne_zero σ hb s p t.val t.property.2.2⟩

noncomputable def unitaryExampleProjective (hσ : Function.Involutive σ) {s b : K}
    (hs : σ s = s) (hb : b ≠ 0) (p : K × K) (hp : σ p.2 = -p.2) :
    Quotient (unitaryExampleLines σ) → Quotient (unitaryExampleLines σ) :=
  Quotient.map (unitaryExampleLift σ hσ hs hb p hp) (by
    rintro t u ⟨a,ha,hn,hu⟩
    refine ⟨a,ha,hn,?_⟩
    change unitaryExampleHom σ s b p u.val = a • unitaryExampleHom σ s b p t.val
    rw [hu,unitary_example_hom_scale σ ha])

theorem unitary_example_projective_identity (t : Quotient (unitaryExampleLines σ)) :
    unitaryExampleProjective σ hσ hs (one_ne_zero : (1 : K) ≠ 0) (0,0)
      (by simp) t = t := by
  refine Quotient.inductionOn t fun z => ?_
  exact congrArg (Quotient.mk (unitaryExampleLines σ))
    (Subtype.ext (unitary_example_hom_identity σ s z.val))

theorem unitary_example_projective_comp (hc : c ≠ 0) (u : K × K) (hu : σ u.2 = -u.2)
    (t : Quotient (unitaryExampleLines σ)) :
    unitaryExampleProjective σ hσ hs hc u hu (unitaryExampleProjective σ hσ hs hb p hp t) =
      unitaryExampleProjective σ hσ hs (mul_ne_zero hb hc) (unitaryExampleAffine σ 1 c u p)
        (unitary_example_affine_trace σ hσ (map_one σ) c u p hu hp) t := by
  refine Quotient.inductionOn t fun z => ?_
  exact congrArg (Quotient.mk (unitaryExampleLines σ))
    (Subtype.ext (unitary_example_hom_comp σ hs b c p u z.val z.property.1))

noncomputable def unitaryExampleOpen (hs : σ s = s) (z : K × K) (hz : σ z.2 = -z.2) :
    UnitaryExampleVector σ :=
  ⟨(1,s • z),map_one σ,by
    change σ (s*z.2) = -(s*z.2)
    rw [map_mul,hs,hz,mul_neg],
    fun h => one_ne_zero (show (1 : K) = 0 from congrArg Prod.fst h)⟩

theorem unitary_example_projective_open (z : K × K) (hz : σ z.2 = -z.2) :
    unitaryExampleProjective σ hσ hs hb p hp
      (Quotient.mk (unitaryExampleLines σ) (unitaryExampleOpen σ hs z hz)) =
      Quotient.mk (unitaryExampleLines σ)
        (unitaryExampleOpen σ hs (unitaryExampleAffine σ 1 b p z)
          (unitary_example_affine_trace σ hσ (map_one σ) b p z hp hz)) := by
  exact congrArg (Quotient.mk (unitaryExampleLines σ))
    (Subtype.ext (unitary_example_hom_open σ hs b p z))

theorem unitary_example_open_injective (hn : s ≠ 0)
    (z u : K × K) (hz : σ z.2 = -z.2) (hu : σ u.2 = -u.2)
    (he : Quotient.mk (unitaryExampleLines σ) (unitaryExampleOpen σ hs z hz) =
      Quotient.mk (unitaryExampleLines σ) (unitaryExampleOpen σ hs u hu)) : z = u := by
  obtain ⟨a,_,_,ha⟩ := Quotient.exact he
  change ((1 : K),s • u) = a • ((1 : K),s • z) at ha
  have h1 : (1 : K) = a * 1 := congrArg Prod.fst ha
  rw [mul_one] at h1
  rw [← h1,one_smul] at ha
  have h2 : s • u = s • z := congrArg Prod.snd ha
  have h := congrArg (fun x : K × K => s⁻¹ • x) h2
  simpa only [← mul_smul,inv_mul_cancel₀ hn,one_smul] using h.symm

def UnitaryExampleInfinity : Quotient (unitaryExampleLines σ) → Prop :=
  Quotient.lift (fun t : UnitaryExampleVector σ => t.val.1 = 0) (by
    rintro t u ⟨a,_,ha,hu⟩
    apply propext
    change t.val.1 = 0 ↔ u.val.1 = 0
    rw [hu]
    change t.val.1 = 0 ↔ a*t.val.1 = 0
    simp [ha])

theorem unitary_example_projective_infinity (t : Quotient (unitaryExampleLines σ)) :
    UnitaryExampleInfinity σ (unitaryExampleProjective σ hσ hs hb p hp t) ↔
      UnitaryExampleInfinity σ t :=
  Quotient.inductionOn t fun _ => Iff.rfl

theorem unitary_example_open_iff (hn : s ≠ 0) (t : Quotient (unitaryExampleLines σ)) :
    ¬ UnitaryExampleInfinity σ t ↔ ∃ (z : K × K) (hz : σ z.2 = -z.2),
      t = Quotient.mk (unitaryExampleLines σ) (unitaryExampleOpen σ hs z hz) := by
  constructor
  · refine Quotient.inductionOn t fun u hu => ?_
    have hr : u.val.1 ≠ 0 := hu
    let z := (u.val.1*s)⁻¹ • u.val.2
    have hz : σ z.2 = -z.2 := by
      change σ ((u.val.1*s)⁻¹ * u.val.2.2) = -((u.val.1*s)⁻¹ * u.val.2.2)
      rw [map_mul,map_inv₀,map_mul,u.property.1,hs,u.property.2.1,mul_neg]
    refine ⟨z,hz,Quotient.sound ?_⟩
    refine ⟨u.val.1⁻¹,by rw [map_inv₀,u.property.1],inv_ne_zero hr,?_⟩
    change ((1 : K),s • z) = (u.val.1⁻¹ * u.val.1,u.val.1⁻¹ • u.val.2)
    unfold z
    rw [inv_mul_cancel₀ hr,← mul_smul,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  · rintro ⟨z,hz,rfl⟩
    exact (one_ne_zero : (1 : K) ≠ 0)

end Manin
