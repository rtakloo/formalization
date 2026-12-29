import HilbertHarmonicLocalLimits

/-! §30, lines 7047–7056. A local change of Atkin–Lehner sign.
Use the pulled-back line for inversion of the twisted test. No
compatibility of chosen unit vectors across the dual is needed.
The sign conditions below are on the original representation, so
we undo the prescribed unramified quadratic twist first. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped Classical
set_option maxHeartbeats 1200000

section Transport
variable (D : TestDual) (h : ∀ σ, D.X σ)
  (ξ : D.G → ℂ) (hξ : IsLocallyConstant ξ) (t : D.Ω → D.Ω)
  (U : ∀ σ, D.X σ ≃ₗᵢ[ℂ] D.X (t σ))
  (inter : ∀ σ g v, D.ρ (t σ) g (U σ v) = ξ g • U σ (D.ρ σ g v))

include hξ inter in
theorem twist_spectral_action (B : SpectralTest D h) (σ : D.Ω) (v : D.X σ) :
    (∫ g, (ξ g * B.f g) • D.ρ σ g v ∂D.μ) =
      (B.A (t σ):ℂ) • (inner (𝕜:=ℂ) ((U σ).symm (h (t σ))) v • (U σ).symm (h (t σ))) := by
  have sm : SmoothTest D (fun g => ξ g * B.f g) :=
    ⟨hξ.mul B.smooth.1,B.smooth.2.mul_left⟩
  let A : D.X σ →L[ℂ] D.X (t σ) := (U σ).toContinuousLinearEquiv.toContinuousLinearMap
  have comm : A (∫ g, (ξ g * B.f g) • D.ρ σ g v ∂D.μ) =
      ∫ g, B.f g • D.ρ (t σ) g (U σ v) ∂D.μ := by
    rw [← ContinuousLinearMap.integral_comp_comm A (smooth_integrable D sm σ v)]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    show U σ ((ξ g * B.f g) • D.ρ σ g v) = B.f g • D.ρ (t σ) g (U σ v)
    rw [map_smul,inter σ g v,smul_smul,mul_comm]
  apply (U σ).injective
  refine comm.trans ?_
  rw [B.action,map_smul,map_smul,← (U σ).inner_map_map ((U σ).symm (h (t σ))) v,
    LinearIsometryEquiv.apply_symm_apply]

include hξ inter in
theorem twist_plancherel_mass [MeasurableSpace D.Ω] (pl : Measure D.Ω)
    (hu : ∀ σ, ‖h σ‖ = 1) (hp : PlancherelLaw D pl) (h1 : ξ 1 = 1)
    (B : SpectralTest D h) :
    Integrable (fun σ => B.A (t σ)) pl ∧
    (∫ σ, B.A (t σ) ∂pl) = ∫ σ, B.A σ ∂pl := by
  let k := fun σ => (U σ).symm (h (t σ))
  have hk : ∀ σ, ‖k σ‖ = 1 := by intro σ; simp [k,hu]
  let C : SpectralTest D k :=
    { f := fun g => ξ g * B.f g
      smooth := ⟨hξ.mul B.smooth.1,B.smooth.2.mul_left⟩
      A := fun σ => B.A (t σ)
      action := twist_spectral_action D h ξ hξ t U inter B }
  obtain ⟨hi,he⟩ := spectral_real D k pl hk hp C
  refine ⟨hi,Complex.ofReal_injective (he.symm.trans ?_)⟩
  change ξ 1 * B.f 1 = _
  rw [h1,one_mul]
  exact (spectral_real D h pl hu hp B).2
end Transport

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
attribute [local instance] localMeas localBorel localProper hHaar
variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d) (D : MixedFamily w L)
local notation "K" => fieldAt w

/-- Descend the quadratic character of the determinant through scalar
matrices. Its local constancy is needed only off zero. -/
theorem twist_determinant (χ : K →*₀ ℂ)
    (hsq : ∀ x : K, x ≠ 0 → χ x ^ 2 = 1)
    (hl : IsLocallyConstant (fun x : {y : K // y ≠ 0} => χ x.val)) :
    ∃ ξ : L.D.G → ℂ, IsLocallyConstant ξ ∧ ξ 1 = 1 ∧
      ∀ m : InvertibleAt w, ξ (L.H.e (projAt w m)) = χ m.val.det := by
  let f : ProjectiveAt w → ℂ := Quotient.lift (fun m : InvertibleAt w => χ m.val.det)
    (by
      rintro m n ⟨s,hs⟩
      change χ m.val.det = χ n.val.det
      rw [← hs,Matrix.det_smul,map_mul,map_pow,Fintype.card_fin,hsq _ s.ne_zero,one_mul])
  have hf : IsLocallyConstant f := by
    have hd : Continuous (fun m : InvertibleAt w => m.val.det) := by
      have ht : Continuous (fun m : Matrix (Fin 2) (Fin 2) K => m.det) := by
        simp only [Matrix.det_fin_two]
        fun_prop
      exact ht.comp continuous_subtype_val
    intro S
    apply isOpen_coinduced.mpr
    exact (hl S).preimage (hd.subtype_mk (fun m => m.property))
  let ξ := fun g => f (L.H.e.symm g)
  have he (m : InvertibleAt w) : ξ (L.H.e (projAt w m)) = χ m.val.det := by
    simp only [ξ,Equiv.symm_apply_apply]
    rfl
  have ct : Continuous L.H.e.symm := by
    let e := IsHomeomorph.homeomorph L.H.e L.homeo
    have eq : L.H.e.symm = ⇑e.symm := by
      funext g
      apply L.H.e.injective
      rw [Equiv.apply_symm_apply]
      exact (e.apply_symm_apply g).symm
    rw [eq]
    exact e.symm.continuous
  refine ⟨ξ,hf.comp_continuous ct,?_,he⟩
  let m : InvertibleAt w := ⟨1,by simp⟩
  have e := L.H.mul m m
  have h1 : L.H.e (projAt w m) = 1 := by
    apply mul_left_cancel (a := L.H.e (projAt w m))
    rw [mul_one,← e]
    congr 2
    exact Subtype.ext (one_mul _)
  rw [← h1,he]
  simp [m]

/-- The sign criterion used at a squarefree prime. -/
def twistSignLabel (η : ℤˣ) (a : LocalLabel) : Prop :=
  a.1 = 1 ∧ labelSign a.2 = ((η : ℤ) : ℝ)

variable (hc : BallConductor (F:=F) w τ d)
  (unused : ∀ σ, (D.label σ).1 ≠ 0 → D.x σ = 0)

include hc unused in
theorem twist_sign_approx (η : ℤˣ) {δ : ℝ} (hδ : 0 < δ) :
    localTestConclusion L.D D.label L.h id 0 1
      (fun p => twistSignLabel η p.1) δ := by
  refine local_test_lemma w L.D L.ψ L.P L.h L.H D.label D.x D.family
    (place_normalized_character w L hc) D.unram unused (fun _ => 1)
    (unit_indicator_lc w) (by simp) id (fun σ => LinearIsometryEquiv.refl ℂ (L.D.X σ))
    (by intro σ v; exact Eventually.of_forall fun y => by simp)
    (fun _ => 1) (IsLocallyConstant.const _) (by simp) (r := 0)
    (fun _ => rfl) (fun σ => ⟨0,by simp⟩) 1 _ (fun _ hp => Or.inl hp.1) hδ


/- The exact cutoff controls even its twisted support without assuming
any measure or label invariance of the twisting map. -/
include hc in
theorem twist_support_finite (ξ : L.D.G → ℂ) (hl : IsLocallyConstant ξ) (h1 : ξ 1 = 1)
    (t : L.D.Ω → L.D.Ω) (U : ∀ σ, L.D.X σ ≃ₗᵢ[ℂ] L.D.X (t σ))
    (inter : ∀ σ g v, L.D.ρ (t σ) g (U σ v) = ξ g • U σ (L.D.ρ σ g v)) :
    L.pl {σ | (D.label (t σ)).1 ≤ 2} < ⊤ := by
  obtain ⟨f,hf,act⟩ := family_exact w L.D L.ψ L.P L.h L.H D.label D.x D.family
    (place_normalized_character w L hc) 2 (by decide)
  let B : SpectralTest L.D L.h :=
    { f := f
      smooth := hf
      A := fun σ => if (D.label σ).1 ≤ 2 then 1 else 0
      action := by
        intro σ v
        rw [act]
        split <;> simp }
  have hi := (twist_plancherel_mass L.D L.h ξ hl t U inter L.pl L.H.unit L.hp h1 B).1
  apply lt_of_le_of_lt _ (hi.measure_ge_lt_top zero_lt_one)
  apply measure_mono
  intro σ hσ
  change 1 ≤ B.A (t σ)
  simp [B,show (D.label (t σ)).1 ≤ 2 from hσ]

/- Act by the unramified character with uniformizer value a.
At conductor one the Atkin–Lehner sign of St ⊗ a is -a. -/
variable (act : ℤˣ → L.D.Ω → L.D.Ω) (St : L.D.Ω)
    (one : ∀ σ, act 1 σ = σ)
    (mul : ∀ a b σ, act a (act b σ) = act (a*b) σ)
    (stein : ∀ η σ, twistSignLabel η (D.label σ) ↔ σ = act (-η) St)

def twistSignSet (a η : ℤˣ) : Set L.D.Ω :=
  {σ | twistSignLabel η (D.label (act a σ))}

include one mul stein in
theorem twist_sign_preimage (a η : ℤˣ) (σ : L.D.Ω) :
    act (-1) σ ∈ twistSignSet w L D act a η ↔ σ ∈ twistSignSet w L D act a (-η) := by
  simp only [twistSignSet,Set.mem_setOf_eq,stein,mul,mul_neg_one,neg_neg]
  have inv (x) : act (-1) (act (-1) x) = x := by rw [mul,neg_mul_neg,one_mul,one]
  have hf := (show Function.Involutive (act (-1)) from inv).injective
  rw [← hf.eq_iff,mul,mul,neg_mul_neg,neg_mul_neg,one_mul,one_mul]

include one mul stein in
theorem twist_sign_set_eq (a η : ℤˣ) :
    twistSignSet w L D act a η = {σ | twistSignLabel (a * η) (D.label σ)} := by
  have inv (x) : act a (act a x) = x := by
    rw [mul,Int.units_mul_self,one]
  ext σ
  simp only [twistSignSet,Set.mem_setOf_eq,stein]
  rw [← (show Function.Involutive (act a) from inv).injective.eq_iff,inv,mul,mul_neg]

include hc unused one mul stein in
theorem twist_sign_mass (a η : ℤˣ)
    (ξ : L.D.G → ℂ) (hl : IsLocallyConstant ξ) (h1 : ξ 1 = 1)
    (U : ∀ σ, L.D.X σ ≃ₗᵢ[ℂ] L.D.X (act (-1) σ))
    (inter : ∀ σ g v, L.D.ρ (act (-1) σ) g (U σ v) = ξ g • U σ (L.D.ρ σ g v)) :
    L.pl.real (twistSignSet w L D act a (-η)) = L.pl.real (twistSignSet w L D act a η) := by
  let δ : ℕ → ℝ := fun n => (1/2:ℝ)^n
  have hd : Tendsto δ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have pos (n) : 0 < δ n := by unfold δ; positivity
  have approx (b : ℤˣ) := harmonic_local_limits w L D hc id 0 1
    (fun p => twistSignLabel (a*b) p.1) δ (fun n => (pos n).le) hd
      (fun n => twist_sign_approx w L D hc unused (a*b) (pos n))
  obtain ⟨B,_,sub,_,err,lim,_⟩ := approx η
  obtain ⟨_,meas,_⟩ := approx (-η)
  let S := twistSignSet w L D act a (-η)
  let T := {σ | (D.label (act (-1) σ)).1 ≤ 2}
  have hs : NullMeasurableSet S L.pl := by
    unfold S
    rw [twist_sign_set_eq w L D act St one mul stein]
    exact meas
  have ht := twist_support_finite w L D hc ξ hl h1 (act (-1)) U inter
  have key (σ) : twistSignLabel (a*η) (D.label (act (-1) σ)) ↔ σ ∈ S := by
    have h := twist_sign_preimage w L D act St one mul stein a η σ
    rw [twist_sign_set_eq w L D act St one mul stein a η] at h
    exact h
  have hsub : S ⊆ T := fun σ h => sub (show twistSignLabel (a*η)
    (D.label (act (-1) σ)) from (key σ).mpr h)
  rw [twist_sign_set_eq w L D act St one mul stein a η]
  apply tendsto_nhds_unique _ lim
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [((hd.mul_const (L.pl.real T)).eventually_lt_const
    (by simpa : 0 * L.pl.real T < ε))] with n hn
  obtain ⟨hi,eq⟩ := twist_plancherel_mass L.D L.h ξ hl (act (-1)) U inter
    L.pl L.H.unit L.hp h1 (B n)
  have bound := harmonic_local_error hs hsub ht hi 1 (δ n) (pos n).le
    (fun σ h => (err n (act (-1) σ)).2.1 h) (fun σ => by
      rw [← key σ]
      exact (err n (act (-1) σ)).2.2)
  rw [one_mul,eq] at bound
  exact bound.trans_lt hn

open Multiplicative
local notation "v₀" => (Valued.v : Valuation K ℤₘ₀)

/-- Extend the unramified quadratic character by zero. The completion
valuation uses minus the order as additive coordinate. -/
def twistUnramified : K →*₀ ℂ :=
  (WithZero.lift' (show Multiplicative ℤ →* ℂ from
    { toFun := fun x => (-1 : ℂ) ^ (-x.toAdd)
      map_one' := by simp
      map_mul' := by
        intro x y
        rw [toAdd_mul,neg_add,zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)] })).comp
    (v₀).toMonoidWithZeroHom

theorem twist_unramified_shell (x : K) (n : ℤ) (hx : v₀ x = ↑(ofAdd (-n))) :
    twistUnramified w x = (-1:ℂ)^n := by
  unfold twistUnramified
  simp only [MonoidWithZeroHom.comp_apply,Valuation.toMonoidWithZeroHom_coe_eq_coe,hx,
    WithZero.lift'_coe,MonoidHom.coe_mk,OneHom.coe_mk,toAdd_ofAdd,neg_neg]

theorem twist_unramified_square (x : K) (hx : x ≠ 0) :
    twistUnramified w x ^ 2 = 1 := by
  have hv := (Valuation.ne_zero_iff v₀).mpr hx
  have he : v₀ x = ↑(ofAdd (-(-(WithZero.unzero hv).toAdd))) := by
    rw [neg_neg,ofAdd_toAdd,WithZero.coe_unzero]
  rw [twist_unramified_shell w _ _ he,pow_two,← mul_zpow]
  simp

theorem twist_unramified_local :
    IsLocallyConstant (fun x : {y : K // y ≠ 0} => twistUnramified w x.val) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hv := (Valuation.ne_zero_iff v₀).mpr x.property
  have ho : IsOpen {y : K | v₀ y = v₀ x.val} := Valued.isOpen_sphere K hv
  filter_upwards [(ho.preimage continuous_subtype_val).mem_nhds
    (show x ∈ Subtype.val ⁻¹' {y : K | v₀ y = v₀ x.val} from rfl)] with y hy
  unfold twistUnramified
  simp only [MonoidWithZeroHom.comp_apply,Valuation.toMonoidWithZeroHom_coe_eq_coe,
    show v₀ y.val = v₀ x.val from hy]

include hc unused one mul stein in
theorem twist_steinberg_mass (a η : ℤˣ)
    (U : ∀ σ, L.D.X σ ≃ₗᵢ[ℂ] L.D.X (act (-1) σ))
    (inter : ∀ σ (m : InvertibleAt w) v,
      L.D.ρ (act (-1) σ) (L.H.e (projAt w m)) (U σ v) =
        twistUnramified w m.val.det • U σ (L.D.ρ σ (L.H.e (projAt w m)) v)) :
    L.pl.real (twistSignSet w L D act a (-η)) = L.pl.real (twistSignSet w L D act a η) := by
  obtain ⟨ξ,hl,h1,hξ⟩ := twist_determinant w L (twistUnramified w)
    (twist_unramified_square w) (twist_unramified_local w)
  refine twist_sign_mass w L D hc unused act St one mul stein a η ξ hl h1 U ?_
  intro σ g v
  obtain ⟨z,rfl⟩ := L.H.e.surjective g
  obtain ⟨m,rfl⟩ := Quotient.exists_rep z
  unfold projAt at hξ
  rw [hξ]
  exact inter σ m v


/-- The constant C absorbs all fixed factors outside the pattern.
The coordinates away from p₀ can have arbitrary local masses M. -/
def twistPatternMass {S : Type} [Fintype S] (p₀ : S) (a : ℤˣ) (C : ℝ)
    (M : S → ℤˣ → ℝ) (η : S → ℤˣ) : ℝ :=
  C * ∏ p, if p = p₀ then L.pl.real (twistSignSet w L D act a (η p)) else M p (η p)

include hc unused one mul stein in
theorem twist_pattern_flip {S : Type} [Fintype S] (p₀ : S) (a : ℤˣ) (C : ℝ)
    (M : S → ℤˣ → ℝ)
    (U : ∀ σ, L.D.X σ ≃ₗᵢ[ℂ] L.D.X (act (-1) σ))
    (inter : ∀ σ (m : InvertibleAt w) v,
      L.D.ρ (act (-1) σ) (L.H.e (projAt w m)) (U σ v) =
        twistUnramified w m.val.det • U σ (L.D.ρ σ (L.H.e (projAt w m)) v)) :
    ∀ η : S → ℤˣ, twistPatternMass w L D act p₀ a C M (Function.update η p₀ (-η p₀)) =
      twistPatternMass w L D act p₀ a C M η := by
  intro η
  unfold twistPatternMass
  congr 1
  apply Finset.prod_congr rfl
  intro p _
  by_cases h : p = p₀
  · subst p
    simp only [if_true,Function.update_self]
    exact twist_steinberg_mass w L D hc unused act St one mul stein a (η p₀) U inter
  simp only [if_neg h,Function.update_of_ne h]

end QuadraticTwists.Hilbert.Hecke
