import HilbertAdjointTwistConductor

/-! §29, v1 lines 6840–6841 and 6877–6878. "In our family there are O(1)
dihedral forms for each k." The ray quotients of the inducing quadratic
extensions used by `adjoint_lift_dihedral` are constructed: every number
field has a finite quotient of its idèle classes whose kernel is
represented by idèles that are ray units of the prescribed level at all
finite places, for a level supported on a finite set. The dihedral rows
are then bounded by a constant that does not depend on the family, the
weights or the rows. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem adjoint_ball_div {K : Type} [NormedField K] [IsUltrametricDist K] (r : ℝ)
    (u u' : Kˣ) (h : ‖u.val‖ = 1 ∧ ‖u.val - 1‖ ≤ r) (h' : ‖u'.val‖ = 1 ∧ ‖u'.val - 1‖ ≤ r) :
    ‖(u⁻¹ * u' : Kˣ).val‖ = 1 ∧ ‖(u⁻¹ * u' : Kˣ).val - 1‖ ≤ r := by
  refine ⟨adjoint_ratio_norm u u' h.1 h'.1,?_⟩
  rw [adjoint_unit_ratio u u' h.1]
  have e : u'.val - u.val = (u'.val - 1) + -(u.val - 1) := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h'.2 (by rw [norm_neg]; exact h.2))

/-- Finitely many classes of local units modulo ray units of level n,
for any number field. -/
theorem adjoint_unit_code {K : Type} [Field K] [NumberField K] (w : FinitePlace K) (n : ℕ) :
    ∃ (C : Type) (_ : Finite C) (c : (fieldAt w)ˣ → C), ∀ u u' : (fieldAt w)ˣ,
      ‖u.val‖ = 1 → ‖u'.val‖ = 1 → c u = c u' →
      ‖(u⁻¹ * u' : (fieldAt w)ˣ).val‖ = 1 ∧ ‖(u⁻¹ * u' : (fieldAt w)ˣ).val - 1‖ ≤
        ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹) ^ n := by
  haveI := completion_proper w.maximalIdeal
  have hq : (1:ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hr : 0 < ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹) ^ n :=
    pow_pos (inv_pos.mpr (zero_lt_one.trans hq)) n
  obtain ⟨T,_,hTf,hcov⟩ := (isCompact_sphere (0 : fieldAt w) 1).finite_cover_balls hr
  haveI : Fintype T := hTf.fintype
  let c : (fieldAt w)ˣ → Option T := fun u =>
    if h : ∃ a : T, u.val ∈ Metric.ball a.val
      (((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹) ^ n) then some h.choose else none
  refine ⟨Option T,inferInstance,c,?_⟩
  intro u u' hu hu' hcode
  have ex (x : (fieldAt w)ˣ) (hx : ‖x.val‖ = 1) : ∃ a : T, x.val ∈ Metric.ball a.val
      (((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹) ^ n) := by
    obtain ⟨a,ha,hb⟩ := Set.mem_iUnion₂.mp (hcov (mem_sphere_zero_iff_norm.mpr hx))
    exact ⟨⟨a,ha⟩,hb⟩
  have h := ex u hu
  have h' := ex u' hu'
  simp only [c,dif_pos h,dif_pos h',Option.some.injEq] at hcode
  have b := mem_ball_iff_norm.mp h.choose_spec
  have b' := mem_ball_iff_norm.mp h'.choose_spec
  rw [← hcode] at b'
  refine ⟨adjoint_ratio_norm u u' hu hu',?_⟩
  rw [adjoint_unit_ratio u u' hu]
  have e : u'.val - u.val = (u'.val - h.choose.val) + -(u.val - h.choose.val) := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le b'.le (by rw [norm_neg]; exact b.le))

/-- Idèles that are ray units of level m at every finite place. -/
def adjointFiniteRay {K : Type} [Field K] [NumberField K] (m : FinitePlace K → ℕ)
    (y : (AdeleRing (𝓞 K) K)ˣ) : Prop :=
  ∀ w : FinitePlace K, ‖(mellinFiniteUnit w y).val‖ = 1 ∧
    ‖(mellinFiniteUnit w y).val - 1‖ ≤ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹) ^ (m w)

theorem adjoint_finite_ray_one {K : Type} [Field K] [NumberField K] (m : FinitePlace K → ℕ) :
    adjointFiniteRay m (1 : (AdeleRing (𝓞 K) K)ˣ) := by
  intro w
  have e : mellinFiniteUnit w 1 = 1 := map_one (Units.map (finiteAxisCoord w).toMonoidHom)
  rw [e,Units.val_one,norm_one,sub_self,norm_zero]
  exact ⟨rfl,pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _⟩

theorem adjoint_finite_ray_div {K : Type} [Field K] [NumberField K] (m : FinitePlace K → ℕ)
    (a b : (AdeleRing (𝓞 K) K)ˣ) (ha : adjointFiniteRay m a) (hb : adjointFiniteRay m b) :
    adjointFiniteRay m (a⁻¹ * b) := by
  intro w
  rw [adjoint_finite_div]
  exact adjoint_ball_div _ _ _ (ha w) (hb w)

def adjointFiniteRayIdeles {K : Type} [Field K] [NumberField K] (m : FinitePlace K → ℕ) :
    Subgroup (AdeleRing (𝓞 K) K)ˣ where
  carrier := {y | adjointFiniteRay m y}
  one_mem' := adjoint_finite_ray_one m
  mul_mem' := by
    intro a b ha hb
    have h := adjoint_finite_ray_div m _ _
      (adjoint_finite_ray_div m _ _ ha (adjoint_finite_ray_one m)) hb
    rwa [mul_one,inv_inv] at h
  inv_mem' := by
    intro a ha
    have h := adjoint_finite_ray_div m _ _ ha (adjoint_finite_ray_one m)
    rwa [mul_one] at h

set_option maxHeartbeats 9000000 in
/-- The finite ray quotient of an arbitrary number field, for a level
supported on a finite set of places and no condition at infinity. -/
theorem adjoint_field_ray {K : Type} [Field K] [NumberField K] (T : Finset (FinitePlace K))
    (m : FinitePlace K → ℕ) (hm : ∀ w ∉ T, m w = 0) :
    ∃ (R : Type) (_ : CommGroup R) (_ : Fintype R) (π : mellinClass K →* R),
      Function.Surjective π ∧ ∀ x, π x = 1 → ∃ y : (AdeleRing (𝓞 K) K)ˣ,
        (y : mellinClass K) = x ∧ ∀ w : FinitePlace K, ‖(mellinFiniteUnit w y).val‖ = 1 ∧
          ‖(mellinFiniteUnit w y).val - 1‖ ≤
            ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹) ^ (m w) := by
  obtain ⟨R₀,gr,fr,π₀,hπ⟩ := adjoint_class_quotient (F := K)
  choose C hC c hc using fun w : FinitePlace K => adjoint_unit_code w (m w)
  let N : Subgroup (mellinClass K) := (adjointFiniteRayIdeles m).map
    (QuotientGroup.mk' (Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom).range)
  let s : R₀ → mellinClass K := fun r => if h : ∃ ξ, π₀ ξ = r then h.choose else 1
  have hs (ξ : mellinClass K) : π₀ (ξ * (s (π₀ ξ))⁻¹) = 1 := by
    have h : ∃ ζ, π₀ ζ = π₀ ξ := ⟨ξ,rfl⟩
    simp only [s]
    rw [dif_pos h,map_mul,map_inv,h.choose_spec,mul_inv_cancel]
  choose y hy using fun ξ => hπ _ (hs ξ)
  let code : mellinClass K → R₀ × (∀ w : ↥T, C w.val) :=
    fun ξ => (π₀ ξ,fun w => c w.val (mellinFiniteUnit w.val (y ξ)))
  have key (ξ ζ : mellinClass K) (h : code ξ = code ζ) : ξ⁻¹ * ζ ∈ N := by
    have h1 : π₀ ξ = π₀ ζ := congrArg Prod.fst h
    have h3 (w : ↥T) : c w.val (mellinFiniteUnit w.val (y ξ)) =
        c w.val (mellinFiniteUnit w.val (y ζ)) :=
      congrFun (congrArg Prod.snd h) w
    have mem : adjointFiniteRay m ((y ξ)⁻¹ * y ζ) := by
      intro w
      rw [adjoint_finite_div]
      by_cases hw : w ∈ T
      · exact hc w _ _ ((hy ξ).2 w) ((hy ζ).2 w) (h3 ⟨w,hw⟩)
      · have hn := adjoint_ratio_norm _ _ ((hy ξ).2 w) ((hy ζ).2 w)
        refine ⟨hn,?_⟩
        rw [hm w hw,pow_zero,sub_eq_add_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le hn.le (by rw [norm_neg,norm_one]))
    refine Subgroup.mem_map.mpr ⟨(y ξ)⁻¹ * y ζ,mem,?_⟩
    rw [map_mul,map_inv]
    change ((y ξ : mellinClass K))⁻¹ * (y ζ : mellinClass K) = _
    rw [(hy ξ).1,(hy ζ).1,h1]
    exact adjoint_comm_cancel _ _ _
  haveI : ∀ w : ↥T, Finite (C w.val) := fun w => hC w.val
  obtain ⟨R,gR,fR,π,hsurj,hker⟩ := adjoint_code_quotient N code key
  refine ⟨R,gR,fR,π,hsurj,?_⟩
  intro x hx
  obtain ⟨y0,hy0,hx0⟩ := Subgroup.mem_map.mp (hker x hx)
  exact ⟨y0,hx0,hy0⟩

set_option maxHeartbeats 9000000 in
/-- O(1) dihedral rows: the bound of `adjoint_lift_dihedral` with the ray
quotients of the inducing extensions constructed. The constant depends
only on the twist list, the extensions and the conductor levels. -/
theorem adjoint_dihedral_bound {F : Type} [Field F] [NumberField F]
    (X : Finset (mellinClass F →* ℂˣ))
    (K₀ : (mellinClass F →* ℂˣ) → Type) [∀ e, Field (K₀ e)] [∀ e, NumberField (K₀ e)]
    (T : ∀ e, Finset (FinitePlace (K₀ e)))
    (m : ∀ e, FinitePlace (K₀ e) → ℕ) (hm : ∀ e, ∀ w ∉ T e, m e w = 0) :
    ∃ B : ℕ, ∀ (ι : Type) (Ω : Finset ι)
      (twisted : (mellinClass F →* ℂˣ) → ι → ι → Prop),
    (∀ i ∈ Ω, ∀ χ, twisted χ i i → χ ∈ X) →
    ∀ (D : Finset ι), D ⊆ Ω → ∀ (ext : ι → (mellinClass F →* ℂˣ)),
    (∀ i ∈ D, ext i ≠ 1 ∧ twisted (ext i) i i) →
    ∀ (sign : ι → InfinitePlace F → Bool),
    (∀ e ∈ (X.erase 1),
      let s := D.filter (fun i => ext i = e)
      ∃ (χ : ι → mellinClass (K₀ e) →* ℂˣ)
        (arch : (InfinitePlace F → Bool) → InfiniteAdeleRing (K₀ e) → ℂˣ)
        (ν : ι → ∀ w : FinitePlace (K₀ e), (fieldAt w)ˣ →* ℂˣ),
        Set.InjOn χ s ∧
        (∀ i ∈ s, ∀ y : (AdeleRing (𝓞 (K₀ e)) (K₀ e))ˣ,
          χ i (y : mellinClass (K₀ e)) =
            arch (sign i) y.val.1 * ∏ᶠ w, ν i w (mellinFiniteUnit w y)) ∧
        (∀ i ∈ s, ∀ w, ∀ u : (fieldAt w)ˣ, ‖u.val‖ = 1 →
          ‖u.val - 1‖ ≤ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹)^(m e w) →
          ν i w u = 1)) →
    D.card ≤ B := by
  choose R gR fR π hp hr using fun e => adjoint_field_ray (T e) (m e) (hm e)
  letI : ∀ e, CommGroup (R e) := gR
  letI : ∀ e, Fintype (R e) := fR
  refine ⟨2 ^ Fintype.card (InfinitePlace F) * ∑ e ∈ (X.erase 1), Fintype.card (R e),?_⟩
  intro ι Ω twisted hX D sub ext self sign induce
  exact adjoint_lift_dihedral Ω X twisted hX K₀ R π (fun e _ => hp e) m
    (fun e _ => hr e) D sub ext self sign induce

end QuadraticTwists.Hilbert.Hecke
