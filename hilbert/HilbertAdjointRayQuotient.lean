import HilbertAdjointCharConductor

/-! §29, v1 lines 6850–6854: "so all such characters factor through a
fixed ray class group, allowing the real places in the modulus". The
narrow ray quotient of the idèle classes for a modulus supported in E is
finite. It is deduced from the idelic form of the finiteness of the
class group (a finite quotient whose kernel is represented by idèles that
are units at every finite place), by compactness of the local unit
spheres and the finitely many sign patterns. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem adjoint_unit_ratio {K : Type} [NormedField K] (u u' : Kˣ) (hu : ‖u.val‖ = 1) :
    ‖(u⁻¹ * u' : Kˣ).val - 1‖ = ‖u'.val - u.val‖ := by
  have e : (u⁻¹ * u' : Kˣ).val - 1 = (u⁻¹ : Kˣ).val * (u'.val - u.val) := by
    rw [Units.val_mul,mul_sub,Units.inv_mul]
  rw [e,norm_mul,Units.val_inv_eq_inv_val,norm_inv,hu,inv_one,one_mul]

theorem adjoint_ratio_norm {K : Type} [NormedField K] (u u' : Kˣ) (hu : ‖u.val‖ = 1)
    (hu' : ‖u'.val‖ = 1) : ‖(u⁻¹ * u' : Kˣ).val‖ = 1 := by
  rw [Units.val_mul,norm_mul,Units.val_inv_eq_inv_val,norm_inv,hu,hu',inv_one,one_mul]

theorem adjoint_ray_div {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (w : FinitePlace F) (n : ℕ) (u u' : (fieldAt w)ˣ) (h : adjointRayUnit w n u)
    (h' : adjointRayUnit w n u') : adjointRayUnit w n (u⁻¹ * u') := by
  refine ⟨adjoint_ratio_norm u u' h.1 h'.1,?_⟩
  rw [adjoint_unit_ratio u u' h.1]
  have e : u'.val - u.val = (u'.val - 1) + -(u.val - 1) := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h'.2 (by rw [norm_neg]; exact h.2))

theorem adjoint_ray_one {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (w : FinitePlace F) (n : ℕ) : adjointRayUnit w n (1 : (fieldAt w)ˣ) := by
  refine ⟨by rw [Units.val_one,norm_one],?_⟩
  rw [Units.val_one,sub_self,norm_zero]
  exact pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _

theorem adjoint_ray_level_zero {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (w : FinitePlace F) (u : (fieldAt w)ˣ) (h : ‖u.val‖ = 1) : adjointRayUnit w 0 u := by
  refine ⟨h,?_⟩
  rw [pow_zero,sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le h.le (by rw [norm_neg,norm_one]))

/-- Finitely many classes of local units modulo ray units of level n. -/
theorem adjoint_ray_code {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (w : FinitePlace F) (n : ℕ) :
    ∃ (C : Type) (_ : Finite C) (c : (fieldAt w)ˣ → C), ∀ u u' : (fieldAt w)ˣ,
      ‖u.val‖ = 1 → ‖u'.val‖ = 1 → c u = c u' → adjointRayUnit w n (u⁻¹ * u') := by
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

/-- Idèles positive at every real place and ray units of level m at
every finite place. -/
def adjointRayIdele {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (m : FinitePlace F → ℕ) (y : (AdeleRing (𝓞 F) F)ˣ) : Prop :=
  (∀ v, 0 < (mellinRealUnit v y).val) ∧ ∀ w, adjointRayUnit w (m w) (mellinFiniteUnit w y)

theorem adjoint_finite_div {F : Type} [Field F] [NumberField F]
    (w : FinitePlace F) (a b : (AdeleRing (𝓞 F) F)ˣ) :
    mellinFiniteUnit w (a⁻¹ * b) = (mellinFiniteUnit w a)⁻¹ * mellinFiniteUnit w b := by
  unfold mellinFiniteUnit
  rw [map_mul,map_inv]

theorem adjoint_real_div {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (v : InfinitePlace F) (a b : (AdeleRing (𝓞 F) F)ˣ) :
    mellinRealUnit v (a⁻¹ * b) = (mellinRealUnit v a)⁻¹ * mellinRealUnit v b := by
  unfold mellinRealUnit
  rw [map_mul,map_inv]

theorem adjoint_ray_idele_one {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (m : FinitePlace F → ℕ) : adjointRayIdele m (1 : (AdeleRing (𝓞 F) F)ˣ) := by
  refine ⟨fun v => ?_,fun w => ?_⟩
  · unfold mellinRealUnit
    rw [map_one,Units.val_one]
    exact zero_lt_one
  · unfold mellinFiniteUnit
    rw [map_one]
    exact adjoint_ray_one w _

theorem adjoint_ray_idele_div {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (m : FinitePlace F → ℕ) (a b : (AdeleRing (𝓞 F) F)ˣ) (ha : adjointRayIdele m a)
    (hb : adjointRayIdele m b) : adjointRayIdele m (a⁻¹ * b) := by
  refine ⟨fun v => ?_,fun w => ?_⟩
  · rw [adjoint_real_div,Units.val_mul,Units.val_inv_eq_inv_val]
    exact mul_pos (inv_pos.mpr (ha.1 v)) (hb.1 v)
  · rw [adjoint_finite_div]
    exact adjoint_ray_div w _ _ _ (ha.2 w) (hb.2 w)

def adjointRayIdeles {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (m : FinitePlace F → ℕ) : Subgroup (AdeleRing (𝓞 F) F)ˣ where
  carrier := {y | adjointRayIdele m y}
  one_mem' := adjoint_ray_idele_one m
  mul_mem' := by
    intro a b ha hb
    have h := adjoint_ray_idele_div m _ _
      (adjoint_ray_idele_div m _ _ ha (adjoint_ray_idele_one m)) hb
    rwa [mul_one,inv_inv] at h
  inv_mem' := by
    intro a ha
    have h := adjoint_ray_idele_div m _ _ ha (adjoint_ray_idele_one m)
    rwa [mul_one] at h

theorem adjoint_comm_cancel {G : Type} [CommGroup G] (x z a : G) :
    (x * a⁻¹)⁻¹ * (z * a⁻¹) = x⁻¹ * z := by
  rw [inv_mul_eq_div,mul_div_mul_right_eq_div,div_eq_inv_mul]

/-- A subgroup separated by a finite code has a finite quotient. -/
theorem adjoint_code_quotient {G C : Type} [CommGroup G] [Finite C] (N : Subgroup G)
    (code : G → C) (key : ∀ ξ ζ : G, code ξ = code ζ → ξ⁻¹ * ζ ∈ N) :
    ∃ (R : Type) (_ : CommGroup R) (_ : Fintype R) (π : G →* R),
      Function.Surjective π ∧ ∀ x, π x = 1 → x ∈ N := by
  have inj : Function.Injective (fun ρ : G ⧸ N => code ρ.out) := by
    intro ρ ρ' h
    have hk := key _ _ h
    exact ((QuotientGroup.out_eq' ρ).symm.trans (QuotientGroup.eq.mpr hk)).trans
      (QuotientGroup.out_eq' ρ')
  haveI : Finite (G ⧸ N) := Finite.of_injective _ inj
  exact ⟨G ⧸ N,inferInstance,Fintype.ofFinite _,QuotientGroup.mk' N,
    QuotientGroup.mk'_surjective N,fun x hx => (QuotientGroup.eq_one_iff x).mp hx⟩

set_option maxHeartbeats 9000000 in
/-- The hypothesis `ray` of `adjoint_lift_fiber` from the finiteness of
the idelic class group. -/
theorem adjoint_ray_quotient {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (E : Finset (FinitePlace F))
    (cl : ∃ (R₀ : Type) (_ : CommGroup R₀) (_ : Fintype R₀) (π₀ : mellinClass F →* R₀),
      ∀ x, π₀ x = 1 → ∃ y : (AdeleRing (𝓞 F) F)ˣ, (y : mellinClass F) = x ∧
        ∀ w, ‖(mellinFiniteUnit w y).val‖ = 1) :
    ∀ m : FinitePlace F → ℕ, (∀ w ∉ E, m w = 0) →
      ∃ (R : Type) (_ : CommGroup R) (_ : Fintype R) (π : mellinClass F →* R),
        Function.Surjective π ∧ ∀ x, π x = 1 → ∃ y : (AdeleRing (𝓞 F) F)ˣ,
          (y : mellinClass F) = x ∧ (∀ v, 0 < (mellinRealUnit v y).val) ∧
          ∀ w, adjointRayUnit w (m w) (mellinFiniteUnit w y) := by
  obtain ⟨R₀,gr,fr,π₀,hπ⟩ := cl
  intro m hm
  choose C hC c hc using fun w : FinitePlace F => adjoint_ray_code w (m w)
  let N : Subgroup (mellinClass F) := (adjointRayIdeles m).map
    (QuotientGroup.mk' (Units.map (algebraMap F (AdeleRing (𝓞 F) F)).toMonoidHom).range)
  let s : R₀ → mellinClass F := fun r => if h : ∃ ξ, π₀ ξ = r then h.choose else 1
  have hs (ξ : mellinClass F) : π₀ (ξ * (s (π₀ ξ))⁻¹) = 1 := by
    have h : ∃ ζ, π₀ ζ = π₀ ξ := ⟨ξ,rfl⟩
    simp only [s]
    rw [dif_pos h,map_mul,map_inv,h.choose_spec,mul_inv_cancel]
  choose y hy using fun ξ => hπ _ (hs ξ)
  let code : mellinClass F → R₀ × (InfinitePlace F → Bool) × (∀ w : ↥E, C w.val) :=
    fun ξ => (π₀ ξ,fun v => decide (0 < (mellinRealUnit v (y ξ)).val),
      fun w => c w.val (mellinFiniteUnit w.val (y ξ)))
  have key (ξ ζ : mellinClass F) (h : code ξ = code ζ) : ξ⁻¹ * ζ ∈ N := by
    have h1 : π₀ ξ = π₀ ζ := congrArg Prod.fst h
    have h2 (v : InfinitePlace F) : decide (0 < (mellinRealUnit v (y ξ)).val) =
        decide (0 < (mellinRealUnit v (y ζ)).val) :=
      congrFun (congrArg (fun z => z.2.1) h) v
    have h3 (w : ↥E) : c w.val (mellinFiniteUnit w.val (y ξ)) =
        c w.val (mellinFiniteUnit w.val (y ζ)) :=
      congrFun (congrArg (fun z => z.2.2) h) w
    have mem : adjointRayIdele m ((y ξ)⁻¹ * y ζ) := by
      refine ⟨fun v => ?_,fun w => ?_⟩
      · rw [adjoint_real_div,Units.val_mul,Units.val_inv_eq_inv_val]
        have hd := decide_eq_decide.mp (h2 v)
        by_cases hp : 0 < (mellinRealUnit v (y ξ)).val
        · exact mul_pos (inv_pos.mpr hp) (hd.mp hp)
        · have n1 : (mellinRealUnit v (y ξ)).val < 0 :=
            lt_of_le_of_ne (not_lt.mp hp) (Units.ne_zero _)
          have n2 : (mellinRealUnit v (y ζ)).val < 0 :=
            lt_of_le_of_ne (not_lt.mp (mt hd.mpr hp)) (Units.ne_zero _)
          exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr n1) n2
      · rw [adjoint_finite_div]
        by_cases hw : w ∈ E
        · exact hc w _ _ ((hy ξ).2 w) ((hy ζ).2 w) (h3 ⟨w,hw⟩)
        · rw [hm w hw]
          exact adjoint_ray_level_zero w _ (adjoint_ratio_norm _ _ ((hy ξ).2 w) ((hy ζ).2 w))
    refine Subgroup.mem_map.mpr ⟨(y ξ)⁻¹ * y ζ,mem,?_⟩
    rw [map_mul,map_inv]
    change ((y ξ : mellinClass F))⁻¹ * (y ζ : mellinClass F) = _
    rw [(hy ξ).1,(hy ζ).1,h1]
    exact adjoint_comm_cancel _ _ _
  haveI : ∀ w : ↥E, Finite (C w.val) := fun w => hC w.val
  obtain ⟨R,gR,fR,π,hsurj,hker⟩ := adjoint_code_quotient N code key
  refine ⟨R,gR,fR,π,hsurj,?_⟩
  intro x hx
  obtain ⟨y0,hy0,hx0⟩ := Subgroup.mem_map.mp (hker x hx)
  have h0 : adjointRayIdele m y0 := hy0
  exact ⟨y0,hx0,h0.1,h0.2⟩

end QuadraticTwists.Hilbert.Hecke
