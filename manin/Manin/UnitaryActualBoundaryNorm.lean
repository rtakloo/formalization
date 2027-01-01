import Manin.UnitaryActualTorusLattice
import Manin.UnitaryActualTorusDuality
import Manin.UnitaryActualTorusMeasure

/-! §§7–8, v1 lines 2410–2516. For an adelic point `an`, the canonical
boundary sections are evaluated at `an` and the rational characters at `a`.
The principal trivialization and the geometric restriction of the boundary
torus map to the positive archimedean diagonal are supplied separately. -/

namespace Manin

open NumberField IsDedekindDomain Multiplicative Filter
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

/-- The normalized archimedean absolute value includes the local degree. -/
noncomputable def unitaryBoundaryArchAbs (x : NarrowIdele F) (v : InfinitePlace F) : ℝ :=
  mixedEmbedding.normAtPlace v (InfiniteAdeleRing.ringEquiv_mixedSpace F x.val.1) ^
    InfinitePlace.mult v

private theorem boundary_arch_abs_pos (x : NarrowIdele F) (v : InfinitePlace F) :
    0 < unitaryBoundaryArchAbs x v := by
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace F
  have h : e x.val.1 * e x.inv.1 = 1 := by
    rw [← map_mul, show x.val.1 * x.inv.1 = 1 from congrArg Prod.fst x.val_inv, map_one]
  have h' : mixedEmbedding.normAtPlace v (e x.val.1) *
      mixedEmbedding.normAtPlace v (e x.inv.1) = 1 := by
    rw [← map_mul, h, map_one]
  exact pow_pos ((mixedEmbedding.normAtPlace_nonneg v _).lt_of_ne
    (left_ne_zero_of_mul (h'.trans_ne one_ne_zero)).symm) _

private theorem boundary_val_inv (x : NarrowIdele F) (v : HeightOneSpectrum (𝓞 F)) :
    Valued.v (x.val.2 v) * Valued.v (x.inv.2 v) = 1 := by
  have h : x.val.2 v * x.inv.2 v = 1 :=
    congrArg (fun a : AdeleRing (𝓞 F) F ↦ a.2 v) x.val_inv
  rw [← map_mul, h, map_one]

/-- The value group records minus the order, so a uniformizer contributes
the inverse residue-field cardinality. -/
noncomputable def unitaryBoundaryFiniteAbs (x : NarrowIdele F)
    (v : HeightOneSpectrum (𝓞 F)) : ℝ :=
  (Ideal.absNorm v.asIdeal : ℝ) ^
    (WithZero.unzero (left_ne_zero_of_mul ((boundary_val_inv x v).trans_ne one_ne_zero))).toAdd

private theorem boundary_finite_abs_pos (x : NarrowIdele F) (v : HeightOneSpectrum (𝓞 F)) :
    0 < unitaryBoundaryFiniteAbs x v :=
  zpow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot))) _

private theorem boundary_finite_abs_support (x : NarrowIdele F) :
    (Function.mulSupport (unitaryBoundaryFiniteAbs x)).Finite := by
  change ∀ᶠ v in cofinite, unitaryBoundaryFiniteAbs x v = 1
  filter_upwards [x.val.2.property, x.inv.2.property] with v hv hi
  change Valued.v (x.inv.2 v) ≤ 1 at hi
  have he : Valued.v (x.val.2 v) = 1 := by
    refine le_antisymm hv ?_
    calc
      1 = Valued.v (x.val.2 v) * Valued.v (x.inv.2 v) := (boundary_val_inv x v).symm
      _ ≤ Valued.v (x.val.2 v) * 1 := mul_le_mul_left' hi _
      _ = Valued.v (x.val.2 v) := mul_one _
  have hu : WithZero.unzero (he.trans_ne one_ne_zero) = 1 :=
    WithZero.coe_inj.mp ((WithZero.coe_unzero _).trans he)
  unfold unitaryBoundaryFiniteAbs
  rw [hu, toAdd_one, zpow_zero]

/-- Logarithms of the actual local factors recover the idèle module. -/
theorem unitary_boundary_log_module (x : NarrowIdele F) :
    -Real.log (unitaryNorm x) =
      (∑ v, -Real.log (unitaryBoundaryArchAbs x v)) +
      ∑ᶠ v, -Real.log (unitaryBoundaryFiniteAbs x v) := by
  have hs := boundary_finite_abs_support x
  have hl : Function.support (fun v ↦ -Real.log (unitaryBoundaryFiniteAbs x v)) ⊆
      (hs.toFinset : Set _) := by
    intro v hv
    apply hs.mem_toFinset.mpr
    exact fun he ↦ hv (by simp [he])
  rw [unitaryNorm, Real.log_mul (unitaryArchNorm_pos x).ne' (unitaryFiniteNorm_pos x).ne',
    neg_add, finsum_eq_sum_of_support_subset _ hl]
  change -Real.log (∏ v, unitaryBoundaryArchAbs x v) +
    -Real.log (∏ᶠ v, unitaryBoundaryFiniteAbs x v) = _
  rw [finprod_eq_prod _ hs, Real.log_prod _ _ (fun v _ ↦ (boundary_arch_abs_pos x v).ne'),
    Real.log_prod _ _ (fun v _ ↦ (boundary_finite_abs_pos x v).ne'),
    Finset.sum_neg_distrib, Finset.sum_neg_distrib]

variable {Γ M I : Type*} [Group Γ] [AddCommGroup M] [Fintype I]
    (ρ : Representation ℤ Γ M) (w : I → Module.Dual ℤ M)

/-- At a fixed point `an` and place, the boundary bundle norms induce the
tensor norm of the principal divisor. Its canonical section is sent to
`aᵐ` in the trivial metric. -/
def UnitaryBoundaryMetric (s : I → ℝ) (absVal : UnitaryTorusCharacters ρ → ℝ) : Prop :=
  (∀ i, 0 < s i) ∧ ∃ tensorNorm : UnitaryTorusCharacters ρ → ℝ,
    (∀ m, tensorNorm m = ∏ i, s i ^ w i m.val) ∧
    ∀ m, tensorNorm m = absVal m

/-- Pairing the local negative log norms with the divisor of a rational
character gives the negative log of its normalized absolute value. -/
theorem unitary_torus_boundary_place {s : I → ℝ} {absVal : UnitaryTorusCharacters ρ → ℝ}
    (h : UnitaryBoundaryMetric ρ w s absVal) (m : UnitaryTorusCharacters ρ) :
    unitaryTorusRealBoundary ρ w (fun i ↦ -Real.log (s i)) m = -Real.log (absVal m) := by
  obtain ⟨hp, tensorNorm, ht, he⟩ := h
  rw [unitary_torus_real_boundary_eval, ← he m, ht m,
    Real.log_prod _ _ (fun i _ ↦ (zpow_pos (hp i) _).ne'), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.log_zpow, neg_mul, mul_comm]

variable {A : Type*} [CommGroup A] [TopologicalSpace A]
    (ev : UnitaryTorusCharacters ρ → A →ₜ* NarrowIdele F)
    (a : A) (sArch : InfinitePlace F → I → ℝ) (sf : HeightOneSpectrum (𝓞 F) → I → ℝ)

/-- The global height vector sums the archimedean and finite contributions
to each boundary coordinate. -/
noncomputable def unitaryBoundaryHeight : I → ℝ :=
  fun i ↦ (∑ v, -Real.log (sArch v i)) + ∑ᶠ v, -Real.log (sf v i)

theorem unitary_torus_boundary_global {J : Type*} (b : Basis J ℤ (UnitaryTorusCharacters ρ))
    (hadd : ∀ m n x, ev (m + n) x = ev m x * ev n x)
    (hArch : ∀ v, UnitaryBoundaryMetric ρ w (sArch v) (fun m ↦ unitaryBoundaryArchAbs (ev m a) v))
    (hf : ∀ v, UnitaryBoundaryMetric ρ w (sf v) (fun m ↦ unitaryBoundaryFiniteAbs (ev m a) v))
    (hs : ∀ i, (Function.mulSupport (fun v ↦ sf v i)).Finite) :
    unitaryTorusRealBoundary ρ w (unitaryBoundaryHeight sArch sf) =
      (unitaryTorusLogCoordinates b).symm (unitaryTorusLog ev b a).toAdd := by
  apply LinearMap.ext
  intro m
  rw [unitary_torus_log_eval ev b hadd, unitary_boundary_log_module,
    unitary_torus_real_boundary_eval]
  simp only [unitaryBoundaryHeight, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hsupport (i : I) :
      (Function.support (fun v ↦ -Real.log (sf v i))).Finite :=
    (hs i).subset fun v hv he ↦ hv (by simp [he])
  have hmul (i : I) : (∑ᶠ v, -Real.log (sf v i)) * (w i m.val : ℝ) =
      ∑ᶠ v, -Real.log (sf v i) * (w i m.val : ℝ) :=
    finsum_mul _ _ (hsupport i)
  simp_rw [hmul]
  rw [sum_finsum_comm _ _ (fun i _ ↦
    (hsupport i).subset fun v hv he ↦ hv (by simp [he]))]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun v _ ↦ ?_) (finsum_congr fun v ↦ ?_)
  · exact (unitary_torus_real_boundary_eval ρ w _ m).symm.trans
      (unitary_torus_boundary_place ρ w (hArch v) m)
  · exact (unitary_torus_real_boundary_eval ρ w _ m).symm.trans
      (unitary_torus_boundary_place ρ w (hf v) m)

section PositiveDiagonal

variable {G J L : Type*} [CommGroup G] [Fintype L] [DecidableEq I]
    (K : I → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, Algebra F (K i)] [∀ i, IsScalarTower ℚ F (K i)]
    (b : Basis J ℤ (UnitaryTorusCharacters ρ)) (d : G →* A)
    (r : UnitaryTorusCharacters ρ → G →* Fˣ)
    (hd : ∀ m x, ev m (d x) = narrowDiagonal F (r m x))
    (q : (∀ i, NarrowIdele (K i)) →ₜ* A)
    (c : L → Multiplicative ℝ →ₜ* A) (k : L → UnitaryTorusCharacters ρ →+ ℤ)
    (η : I → L → ℝ)
    (hc : ∀ l m t, ev m (c l (ofAdd t)) =
      unitaryArch F (-t / (Module.finrank ℚ F : ℝ)) ^ (k l m))
    (harch : ∀ i t, q (Pi.mulSingle i (unitaryArch (K i) t)) =
      ∏ l, c l (ofAdd (-(Module.finrank ℚ F : ℝ) * t * η i l)))
    (hpair : ∀ i m, ∑ l, η i l * (k l m : ℝ) =
      (Module.finrank F (K i) : ℝ) * (w i m.val : ℝ))

omit [Fintype I] in
include hc harch hpair in
/-- The sum of the conjugate cocharacters pairs with a rational character
as the relative degree times its boundary valuation. The base field degree
in the section then gives the absolute degree of the labelled field. -/
theorem unitary_boundary_arch_log (i : I) (t : ℝ) :
    (unitaryTorusClassLog ev b d r hd
      (QuotientGroup.mk (q (Pi.mulSingle i (unitaryArch (K i) t))))).toAdd =
    fun j ↦ -(Module.finrank ℚ (K i) : ℝ) * t * (w i (b j).val : ℝ) := by
  funext j
  rw [unitary_torus_class_log_mk, harch, map_prod, toAdd_prod, Finset.sum_apply]
  calc
    _ = ∑ l, (-(Module.finrank ℚ F : ℝ) * t * η i l) * (k l (b j) : ℝ) :=
      Finset.sum_congr rfl fun l _ ↦ unitary_torus_arch_pair ev c k hc l (b j) _
    _ = _ := by
      simp_rw [mul_assoc (-(Module.finrank ℚ F : ℝ) * t)]
      rw [← Finset.mul_sum, hpair i (b j), ← Module.finrank_mul_finrank ℚ F (K i),
        Nat.cast_mul]
      ring

variable (R : (J → ℝ) →ₗ[ℝ] (L → ℝ))
    (hR : ∀ y, R (fun j ↦ ∑ l, y l * (k l (b j) : ℝ)) = y)
    (σ : Multiplicative (J → ℝ) →ₜ* (A ⧸ d.range))
    (hsection : ∀ u, σ (ofAdd u) = unitaryTorusMeasureSection d c R u)

omit [Fintype I] [∀ i, Algebra F (K i)] [∀ i, IsScalarTower ℚ F (K i)] in
include hc harch hR hsection in
/-- The image of the positive diagonal lies in the chosen section.
The real pairing is inverted on the entire cocharacter space. -/
theorem unitary_boundary_arch_section (i : I) (t : ℝ) :
    let x : A ⧸ d.range := QuotientGroup.mk (q (Pi.mulSingle i (unitaryArch (K i) t)))
    σ (unitaryTorusClassLog ev b d r hd x) = x := by
  let y := fun l ↦ -(Module.finrank ℚ F : ℝ) * t * η i l
  let u := fun j ↦ ∑ l, y l * (k l (b j) : ℝ)
  have he : unitaryTorusClassLog ev b d r hd
      (QuotientGroup.mk (q (Pi.mulSingle i (unitaryArch (K i) t)))) = ofAdd u := by
    apply toAdd.injective
    funext j
    rw [unitary_torus_class_log_mk, harch, map_prod, toAdd_prod, Finset.sum_apply]
    exact Finset.sum_congr rfl fun l _ ↦ unitary_torus_arch_pair ev c k hc l (b j) _
  dsimp only
  rw [he, hsection, unitaryTorusMeasureSection, show R u = y from hR y, harch]

omit [Fintype I] [∀ i, Algebra F (K i)] [∀ i, IsScalarTower ℚ F (K i)] in
include hc harch hR hsection in
/-- The extended character is trivial on the positive diagonal at infinity
of each labelled field. This uses the section for any norm-one character. -/
theorem unitary_boundary_arch_trivial [IsTopologicalGroup (A ⧸ d.range)]
    (hσ : ∀ u, unitaryTorusClassLog ev b d r hd (σ u) = u)
    (χ : Additive ((unitaryTorusClassLog ev b d r hd).toMonoidHom.ker →ₜ* Circle))
    (i : I) (t : ℝ) :
    unitaryBoundaryCharacter K d q
      (unitaryTorusExtend (unitaryTorusClassLog ev b d r hd) σ hσ χ).toMul
      i (unitaryArch (K i) t) = 1 := by
  let x : A ⧸ d.range := QuotientGroup.mk (q (Pi.mulSingle i (unitaryArch (K i) t)))
  let ℓ := unitaryTorusClassLog ev b d r hd
  change χ.toMul (unitaryTorusNormalize ℓ σ hσ x) = 1
  have he : unitaryTorusNormalize ℓ σ hσ x = 1 := by
    apply Subtype.ext
    change x / σ (ℓ x) = 1
    rw [show σ (ℓ x) = x from unitary_boundary_arch_section ρ ev K b d r hd q c k η
      hc harch R hR σ hsection i t, div_self']
  rw [he, map_one]

end PositiveDiagonal

end Manin
