import Manin.HomOrbitHeightCompatibility
import Manin.HomRationalOrbitBridge

/-! Rational orbits and heights together, for U = T\SL₂ over a number field.

`HomRationalOrbits` (the orbits and stabilizers of the rational points) and `HomHeightMatch` (the
heights as orbit coordinates) are two interfaces for §13. Here both are constructed for one and the
same data: U is the quadric of 2 × 2 matrices of trace one and determinant zero, with the right
action M·g = g⁻¹Mg, the points U(F) and U(𝔸), the diagonal embeddings of U(F) and SL₂(F), and the
two metrized bundles of `HomOrbitHeightCompatibility`.

* SL₂ acts transitively on U(k) for every field k, so U(F)/SL₂(F) is one point.
* The stabilizer of the base point z₀ = diag(1, 0) is the diagonal torus T, and U(F) = T(F)\SL₂(F).
* For x = z₀·γ the height 𝐡_k(x) is (u(z₀·γk), a(γk)), so a sum over U(F) of a function of the
  height and of the adelic point is a sum over T(F)\SL₂(F) of the function of γk.

The transitivity and the stabilizer are proved by matrices. They are not hypotheses. -/

namespace Manin

open Function Set Matrix MulOpposite
open scoped RightActions ENNReal

/-! ### The orbit and the stabilizer over a field -/

section Field

variable {k : Type*} [Field k]

/-- **Transitivity.** Every matrix of trace one and determinant zero over k is z₀·g with g ∈ SL₂(k).
The first row of g spans the line of row vectors p with pM = p. -/
theorem hom_qoh_transitive (M : HomOhcQuadric k) :
    ∃ g : SpecialLinearGroup (Fin 2) k, (homOhcBase k).pt <• g = M := by
  have h1 := M.2.1
  have h2 := M.2.2
  rw [trace_fin_two] at h1
  rw [det_fin_two] at h2
  by_cases h : M.1 0 0 = 0
  · have h3 : M.1 1 1 = 1 := by linear_combination h1 - h
    have h4 : M.1 0 1 * M.1 1 0 = 0 := by linear_combination M.1 1 1 * h - h2
    refine ⟨⟨!![M.1 1 0, 1; -1, M.1 0 1], ?_⟩, Subtype.ext ?_⟩
    · rw [det_fin_two_of]
      linear_combination h4
    · rw [hom_ohc_base_act]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h, h3, h4]
  · refine ⟨⟨!![M.1 0 0, M.1 0 1; -(M.1 1 0 / M.1 0 0), 1], ?_⟩, Subtype.ext ?_⟩
    · rw [det_fin_two_of]
      field_simp
      linear_combination M.1 0 0 * h1 - h2
    · rw [hom_ohc_base_act]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h]
      field_simp
      linear_combination -h2

/-- The stabilizer of z₀ is the group of diagonal matrices. -/
theorem hom_qoh_stabilizer (g : SpecialLinearGroup (Fin 2) k) :
    (homOhcBase k).pt <• g = (homOhcBase k).pt ↔ g.1 0 1 = 0 ∧ g.1 1 0 = 0 := by
  have hd := g.2
  rw [det_fin_two] at hd
  constructor
  · intro h
    have h1 := (hom_ohc_base_act g).symm.trans (congrArg Subtype.val h)
    have e0 : g.1 1 1 * g.1 0 0 = 1 := by simpa [homOhcBase] using congrFun (congrFun h1 0) 0
    have e1 : g.1 1 1 * g.1 0 1 = 0 := by simpa [homOhcBase] using congrFun (congrFun h1 0) 1
    have e2 : -g.1 1 0 * g.1 0 0 = 0 := by simpa [homOhcBase] using congrFun (congrFun h1 1) 0
    exact ⟨by linear_combination g.1 0 0 * e1 - g.1 0 1 * e0,
      by linear_combination -g.1 1 1 * e2 - g.1 1 0 * e0⟩
  · rintro ⟨h1, h2⟩
    rw [h1, zero_mul, sub_zero] at hd
    refine Subtype.ext ((hom_ohc_base_act g).trans ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [homOhcBase, h1, h2, mul_comm, hd]

/-- The diagonal torus T, as t ↦ diag(t, t⁻¹). -/
def homQohTorus (k : Type*) [Field k] : kˣ →* SpecialLinearGroup (Fin 2) k where
  toFun t := ⟨!![(t : k), 0; 0, ((t⁻¹ : kˣ) : k)], by simp [det_fin_two_of]⟩
  map_one' := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  map_mul' s t := Subtype.ext (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, mul_comm])

/-- T(k) → SL₂(k) is injective. -/
theorem hom_qoh_torus_injective : Injective (homQohTorus k) := fun s t h =>
  Units.ext (by simpa [homQohTorus] using congrFun (congrFun (congrArg Subtype.val h) 0) 0)

/-- The stabilizer of z₀ is T(k). -/
theorem hom_qoh_stabilizer_torus (g : SpecialLinearGroup (Fin 2) k) :
    (homOhcBase k).pt <• g = (homOhcBase k).pt ↔ g ∈ (homQohTorus k).range := by
  rw [hom_qoh_stabilizer]
  constructor
  · rintro ⟨h1, h2⟩
    have hd := g.2
    rw [det_fin_two, h1, zero_mul, sub_zero] at hd
    refine ⟨⟨g.1 0 0, g.1 1 1, hd, by rw [mul_comm, hd]⟩, Subtype.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [homQohTorus, h1, h2, inv_eq_of_mul_eq_one_right hd]
  · rintro ⟨t, rfl⟩
    simp [homQohTorus]

end Field

/-! ### The two interfaces on the same data -/

section Adelic

variable {F : Type*} [Field F] {I : Type*} {K : I → Type*} [∀ v, Field (K v)]
  (Pl : HomOhcPlaces F K)

/-- The diagonal map U(F) → U(𝔸). -/
abbrev homQohDiag : HomOhcQuadric F → HomOhcAdelicQuadric Pl := (homOhcQuadricAdelic Pl).diag

/-- G(F) = SL₂(F), as a subgroup of SL₂(𝔸). -/
abbrev homQohGroup : Subgroup (homOhcAdelicGroup Pl) := (homOhcRational Pl).range

/-- T(F), as a subgroup of SL₂(𝔸). -/
def homQohStab : Subgroup (homOhcAdelicGroup Pl) := ((homOhcRational Pl).comp (homQohTorus F)).range

variable [Nonempty I]

/-- U(F) → U(𝔸) is injective. -/
theorem hom_qoh_diag_injective : Injective (homQohDiag Pl) := by
  obtain ⟨v⟩ := ‹Nonempty I›
  intro x y h
  have h1 := congrArg (fun z => (z.1 v).1) h
  exact Subtype.ext (Matrix.map_injective (Pl.emb v).injective h1)

/-- SL₂(F) ≃ its image in SL₂(𝔸). -/
noncomputable def homQohEquiv : SpecialLinearGroup (Fin 2) F ≃* homQohGroup Pl :=
  MonoidHom.ofInjective (hom_ohc_rational_injective Pl)

/-- The right action of G(F) ⊂ SL₂(𝔸) on U(F). It is the action of SL₂(F) by conjugation. -/
noncomputable instance homQohAction : MulAction (homQohGroup Pl)ᵐᵒᵖ (HomOhcQuadric F) where
  smul γ x := x <• (homQohEquiv Pl).symm γ.unop
  one_smul x := by
    show x <• (homQohEquiv Pl).symm 1 = x
    rw [map_one, op_one, one_smul]
  mul_smul γ δ x := by
    show x <• (homQohEquiv Pl).symm (δ.unop * γ.unop) = _
    rw [map_mul, op_mul, MulAction.mul_smul]
    rfl

/-- The action of the image of g ∈ SL₂(F) is the action of g. -/
theorem hom_qoh_act (x : HomOhcQuadric F) (g : SpecialLinearGroup (Fin 2) F) :
    op (homQohEquiv Pl g) • x = x <• g :=
  congrArg (fun h : SpecialLinearGroup (Fin 2) F => x <• h) ((homQohEquiv Pl).symm_apply_apply g)

/-- U(F) → U(𝔸) is equivariant for G(F). -/
theorem hom_qoh_equivariant (x : HomOhcQuadric F) (γ : homQohGroup Pl) :
    homQohDiag Pl (op γ • x) = op (γ : homOhcAdelicGroup Pl) • homQohDiag Pl x := by
  refine (hom_ohc_diag (homOhcQuadricAdelic Pl) x ((homQohEquiv Pl).symm γ)).trans ?_
  rw [show homOhcRational Pl ((homQohEquiv Pl).symm γ) = γ from
    congrArg Subtype.val ((homQohEquiv Pl).apply_symm_apply γ)]

/-- **U(F) is one orbit** of SL₂(F). -/
theorem hom_qoh_orbit : MulAction.orbit (homQohGroup Pl)ᵐᵒᵖ (homOhcBase F).pt = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨g, rfl⟩ := hom_qoh_transitive x
  exact ⟨op (homQohEquiv Pl g), hom_qoh_act Pl _ g⟩

/-- **G_{z₀}(F) = T(F)**, as subgroups of SL₂(𝔸). -/
theorem hom_qoh_stab : homRobStab (homQohGroup Pl) (homOhcBase F).pt = homQohStab Pl := by
  ext g
  rw [hom_rob_stab_mem]
  constructor
  · rintro ⟨⟨γ, rfl⟩, h⟩
    obtain ⟨t, rfl⟩ := (hom_qoh_stabilizer_torus γ).1 ((hom_qoh_act Pl _ γ).symm.trans h)
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨⟨_, rfl⟩, (hom_qoh_act Pl _ (homQohTorus F t)).trans
      ((hom_qoh_stabilizer_torus _).2 ⟨t, rfl⟩)⟩

/-- T(F) is the intersection of SL₂(F) with the stabilizer of z₀ in SL₂(𝔸). -/
theorem hom_qoh_stab_adelic : homQohStab Pl =
    homRobFull (homOhcAdelicGroup Pl) (homQohDiag Pl (homOhcBase F).pt) ⊓ homQohGroup Pl := by
  rw [← hom_qoh_stab, hom_rob_stab_adelic (hom_qoh_diag_injective Pl) (hom_qoh_equivariant Pl)]

omit [Nonempty I] in
/-- The stabilizer of z₀ in SL₂(𝔸) is the group of adelic diagonal matrices, T(𝔸). -/
theorem hom_qoh_full (g : homOhcAdelicGroup Pl) :
    g ∈ homRobFull (homOhcAdelicGroup Pl) (homQohDiag Pl (homOhcBase F).pt) ↔
      ∀ v, (homOhcComponent Pl v g).1 0 1 = 0 ∧ (homOhcComponent Pl v g).1 1 0 = 0 := by
  rw [hom_rob_full_mem, Subtype.ext_iff, funext_iff]
  refine forall_congr' fun v => ?_
  rw [← hom_qoh_stabilizer, ← hom_ohc_base_map (Pl.emb v)]
  rfl

/-- **The orbit interface.** `HomRationalOrbits` for U(F), with one orbit, the representative z₀ and
the stabilizer T(F). -/
theorem hom_qoh_orbits : HomRationalOrbits (homQohGroup Pl) (fun _ : Unit => homQohStab Pl)
    (fun _ γ => op γ • (homOhcBase F).pt) := by
  have h1 := (hom_rob_reps_iff (Γ := homQohGroup Pl) fun _ : Unit => (homOhcBase F).pt).2
    ⟨fun _ _ _ => rfl, by
      rintro ⟨x⟩
      have h2 : x ∈ MulAction.orbit (homQohGroup Pl)ᵐᵒᵖ (homOhcBase F).pt := by
        rw [hom_qoh_orbit]; trivial
      exact ⟨(), (Quotient.sound h2).symm⟩⟩
  simpa only [hom_qoh_stab] using h1

/-- **U(F) = T(F)\SL₂(F)**, by T(F)γ ↦ z₀·γ. -/
noncomputable def homQohPoints : HomRobCosets (homQohGroup Pl) (homQohStab Pl) ≃ HomOhcQuadric F :=
  (Equiv.uniqueSigma (fun _ : Unit => HomRobCosets (homQohGroup Pl) (homQohStab Pl))).symm.trans
    (homRobPoints (hom_qoh_orbits Pl))

/-- The bijection on the coset of γ. -/
theorem hom_qoh_points (γ : homQohGroup Pl) :
    homQohPoints Pl (Quotient.mk _ γ) = op γ • (homOhcBase F).pt := rfl

variable {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (b : V ≃L[ℝ] (Unit ⊕ Unit → ℝ))
  (ξ : HomOhcAdelicQuadric Pl → A)

/-- The height 𝐡_k(x) of a rational point, from the two metrized bundles. -/
noncomputable abbrev homQohHeight (k : homOhcAdelicGroup Pl) (x : HomOhcQuadric F) : V :=
  homOhcVector b (homOhcQuadricBundle Pl) k x

/-- The coordinates λ(g) = (u(z₀·g), a(g)) of g ∈ SL₂(𝔸). -/
noncomputable def homQohCoord (g : homOhcAdelicGroup Pl) : V :=
  (homOhcSplit b).symm (homOhcQuadricBoundary Pl (homQohDiag Pl (homOhcBase F).pt <• g),
    homOhcQuadricCharacter Pl (fun _ : Unit => homOhcBase F) () g)

/-- **The height interface**, for the points op γ • z₀ of `hom_qoh_orbits`. -/
theorem hom_qoh_match : HomHeightMatch (W := Unit → ℝ) (Z := Unit → ℝ) (homOhcSplit b) ξ
    (homOhcQuadricBoundary Pl) (fun (_ : Unit) g => homQohDiag Pl (homOhcBase F).pt <• g)
    (homOhcQuadricCharacter Pl fun _ : Unit => homOhcBase F)
    (fun _ (γ : homQohGroup Pl) => op γ • (homOhcBase F).pt)
    (homQohHeight Pl b) (fun k x => ξ (homQohDiag Pl x <• k)) :=
  hom_ohc_quadric_match Pl b ξ fun _ => homOhcBase F

/-- **Both interfaces for the same data, and the sum over U(F).**

1. U(F) is one orbit of SL₂(F), with stabilizer T(F).
2. The heights and the adelic points of the same z₀·γ are the coordinates of γk.
3. For every f ≥ 0, the sum over x ∈ U(F) of f at the height 𝐡_k(x) and the adelic point x·k is the
   sum over T(F)\SL₂(F) of f at λ(γk) and z₀·γk. -/
theorem hom_qoh_package :
    HomRationalOrbits (homQohGroup Pl) (fun _ : Unit => homQohStab Pl)
      (fun _ γ => op γ • (homOhcBase F).pt) ∧
    HomHeightMatch (W := Unit → ℝ) (Z := Unit → ℝ) (homOhcSplit b) ξ
      (homOhcQuadricBoundary Pl) (fun (_ : Unit) g => homQohDiag Pl (homOhcBase F).pt <• g)
      (homOhcQuadricCharacter Pl fun _ : Unit => homOhcBase F)
      (fun _ (γ : homQohGroup Pl) => op γ • (homOhcBase F).pt)
      (homQohHeight Pl b) (fun k x => ξ (homQohDiag Pl x <• k)) ∧
    ∀ (f : V → A → ℝ≥0∞) (k : homOhcAdelicGroup Pl),
      ∑' x : HomOhcQuadric F, f (homQohHeight Pl b k x) (ξ (homQohDiag Pl x <• k)) =
        ∑' c : HomRobCosets (homQohGroup Pl) (homQohStab Pl),
          f (homQohCoord Pl b (c.out * k))
            (ξ (homQohDiag Pl (homOhcBase F).pt <• ((c.out : homOhcAdelicGroup Pl) * k))) := by
  refine ⟨hom_qoh_orbits Pl, hom_qoh_match Pl b ξ, fun f k => ?_⟩
  rw [← (homQohPoints Pl).tsum_eq]
  refine tsum_congr fun c => ?_
  have h1 : homQohPoints Pl c = op c.out • (homOhcBase F).pt := by
    conv_lhs => rw [← c.out_eq]
    rfl
  rw [h1]
  exact congrArg₂ f ((hom_qoh_match Pl b ξ).height () c.out k)
    ((hom_qoh_match Pl b ξ).point () c.out k)

/-- The summand for any γ in the coset: the height and the adelic point of z₀·γ. -/
theorem hom_qoh_summand (γ : homQohGroup Pl) (k : homOhcAdelicGroup Pl) :
    homQohHeight Pl b k (homQohPoints Pl (Quotient.mk _ γ)) = homQohCoord Pl b (γ * k) ∧
      homQohDiag Pl (homQohPoints Pl (Quotient.mk _ γ)) <• k =
        homQohDiag Pl (homOhcBase F).pt <• ((γ : homOhcAdelicGroup Pl) * k) :=
  ⟨(hom_qoh_match Pl b id).height () γ k, (hom_qoh_match Pl b id).point () γ k⟩

/-- λ(δg) = λ(g) for δ ∈ T(F), so the summand depends only on the coset. Here the character part
vanishes by the product formula. -/
theorem hom_qoh_coord_invariant (δ : homQohStab Pl) (g : homOhcAdelicGroup Pl) :
    homQohCoord Pl b (δ * g) = homQohCoord Pl b g := by
  have hδ : (δ : homOhcAdelicGroup Pl) ∈ homQohGroup Pl := (hom_qoh_orbits Pl).le () δ.2
  have h1 := (hom_qoh_summand Pl b ⟨δ, hδ⟩ g).1
  have h2 := (hom_qoh_summand Pl b 1 g).1
  rw [hom_qoh_points] at h1 h2
  have h3 : op (⟨δ, hδ⟩ : homQohGroup Pl) • (homOhcBase F).pt =
      op (1 : homQohGroup Pl) • (homOhcBase F).pt := by
    have h4 : (δ : homOhcAdelicGroup Pl) ∈ homRobStab (homQohGroup Pl) (homOhcBase F).pt := by
      rw [hom_qoh_stab]; exact δ.2
    rw [op_one, one_smul]
    exact (hom_rob_stab_mem.1 h4).2
  have h5 := h1.symm.trans ((congrArg (homQohHeight Pl b g) h3).trans h2)
  rwa [OneMemClass.coe_one, one_mul] at h5

/-- **The summand of the smoothed sum** (TeX 4610–4615). At x = z₀·γ the term
exp(−κ(𝐡_k(x))) φ(x·k) g(𝐡_k(x) − t) is the test I(γk) of `homUnfoldTest`. -/
theorem hom_qoh_weight (κ : V →L[ℝ] ℝ) (φ : A → ℂ) (g : V → ℝ) (t : V) (γ : homQohGroup Pl)
    (k : homOhcAdelicGroup Pl) :
    transportedWeight κ (homQohHeight Pl b) (fun k x => ξ (homQohDiag Pl x <• k)) φ g t k
        (homQohPoints Pl (Quotient.mk _ γ)) =
      homUnfoldTest (W := Unit → ℝ) (Z := Unit → ℝ) (homOhcSplit b) κ ξ
        (homOhcQuadricBoundary Pl)
        (fun (_ : Unit) g => homQohDiag Pl (homOhcBase F).pt <• g)
        (homOhcQuadricCharacter Pl fun _ : Unit => homOhcBase F) φ g t () (γ * k) := by
  have h1 := (hom_qoh_match Pl b ξ).height () γ k
  have h2 := (hom_qoh_match Pl b ξ).point () γ k
  rw [hom_qoh_points]
  unfold transportedWeight homUnfoldTest
  beta_reduce
  rw [h1, h2]

/-- The smoothed sum over U(F) as a sum over T(F)\SL₂(F). No convergence is assumed, since this is a
bijection of the index sets. If the series does not converge absolutely, both sides are 0 by the
convention for `tsum`. -/
theorem hom_qoh_weight_sum (κ : V →L[ℝ] ℝ) (φ : A → ℂ) (g : V → ℝ) (t : V)
    (k : homOhcAdelicGroup Pl) :
    transportedSum κ (homQohHeight Pl b) (fun k x => ξ (homQohDiag Pl x <• k)) φ g t k =
      ∑' c : HomRobCosets (homQohGroup Pl) (homQohStab Pl),
        homUnfoldTest (W := Unit → ℝ) (Z := Unit → ℝ) (homOhcSplit b) κ ξ
        (homOhcQuadricBoundary Pl)
          (fun (_ : Unit) g => homQohDiag Pl (homOhcBase F).pt <• g)
          (homOhcQuadricCharacter Pl fun _ : Unit => homOhcBase F) φ g t () (c.out * k) := by
  unfold transportedSum
  rw [← (homQohPoints Pl).tsum_eq]
  refine tsum_congr fun c => ?_
  rw [← hom_qoh_weight Pl b ξ κ φ g t c.out k, c.out_eq]

end Adelic

/-! ### A rational point over a number field -/

section Test

variable (F : Type*) [Field F]

/-- The point x₁ = (2, 2; −1, −1) of U(F). -/
def homQohPoint : HomOhcQuadric F :=
  ⟨!![2, 2; -1, -1], by rw [trace_fin_two_of]; norm_num, by rw [det_fin_two_of]; norm_num⟩

/-- The matrix γ₁ = (1, 1; 1, 2) in SL₂(F). -/
def homQohMatrix : SpecialLinearGroup (Fin 2) F :=
  ⟨!![1, 1; 1, 2], by rw [det_fin_two_of]; norm_num⟩

/-- x₁ = z₀·γ₁. -/
theorem hom_qoh_point_act : (homOhcBase F).pt <• homQohMatrix F = homQohPoint F := by
  refine Subtype.ext ((hom_ohc_base_act _).trans ?_)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [homQohMatrix, homQohPoint]

/-- **The test point.** Over a number field F, x₁ is not z₀, its coset T(F)γ₁ is not T(F), and the
height is (u, a) = (H, 0) at x₁, with H = ∑_v log max(1, |2|_v) > 0, and (0, 0) at z₀. -/
theorem hom_qoh_point_test [NumberField F] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : V ≃L[ℝ] (Unit ⊕ Unit → ℝ)) :
    let Pl := homOhcNumberField F
    homQohPoint F ≠ (homOhcBase F).pt ∧
      homQohPoints Pl (Quotient.mk _ (homQohEquiv Pl (homQohMatrix F))) = homQohPoint F ∧
      (Quotient.mk _ (homQohEquiv Pl (homQohMatrix F)) :
        HomRobCosets (homQohGroup Pl) (homQohStab Pl)) ≠ Quotient.mk _ 1 ∧
      0 < homOhcTwo Pl ∧
      homQohHeight Pl b 1 (homQohPoint F) = b.symm (Sum.elim (fun _ => homOhcTwo Pl) 0) ∧
      homQohHeight Pl b 1 (homOhcBase F).pt = 0 := by
  intro Pl
  have h1 : homQohPoint F ≠ (homOhcBase F).pt := fun h => by
    simpa [homQohPoint, homOhcBase] using congrFun (congrFun (congrArg Subtype.val h) 1) 0
  have h2 : homQohPoints Pl (Quotient.mk _ (homQohEquiv Pl (homQohMatrix F))) = homQohPoint F :=
    (hom_qoh_points Pl _).trans ((hom_qoh_act Pl _ _).trans (hom_qoh_point_act F))
  have h3 : homQohPoints Pl (Quotient.mk _ 1) = (homOhcBase F).pt :=
    (hom_qoh_points Pl 1).trans (one_smul _ _)
  have hp : 0 < homOhcTwo Pl := by
    obtain ⟨w⟩ : Nonempty (NumberField.InfinitePlace F) := inferInstance
    refine finsum_pos' (fun v => Real.log_nonneg (le_max_left _ _))
      ⟨.inl w, Real.log_pos (lt_max_of_lt_right (hom_ohc_abs_two F w))⟩ (hom_ohc_log_finite ?_)
    refine (hom_ohc_integral_rational Pl (fun _ _ => 2)).mono fun v h => ?_
    exact max_eq_left (h 0 0)
  have hr (γ : SpecialLinearGroup (Fin 2) F) (i : Fin 2) : homOhcRow Pl (homOhcRational Pl γ) i =
      ∑ᶠ v, Real.log (max (Pl.abs v (Pl.emb v (γ.1 i 0))) (Pl.abs v (Pl.emb v (γ.1 i 1)))) := rfl
  have hh (γ : SpecialLinearGroup (Fin 2) F) :
      homQohHeight Pl b 1 (homQohPoints Pl (Quotient.mk _ (homQohEquiv Pl γ))) =
        b.symm (Sum.elim (fun _ => homOhcRow Pl (homOhcRational Pl γ) 0 +
          homOhcRow Pl (homOhcRational Pl γ) 1)
            fun _ => -homOhcRow Pl (homOhcRational Pl γ) 0) := by
    have h4 := hom_ohc_quadric_rows Pl (homOhcRational Pl γ)
    rw [(hom_qoh_summand Pl b (homQohEquiv Pl γ) 1).1, mul_one, homQohCoord, hom_ohc_split_symm]
    exact congrArg (fun q => b.symm q) (congrArg₂ Sum.elim (funext fun _ => h4.1)
      (funext fun _ => h4.2))
  refine ⟨h1, h2, fun h => h1 (h2.symm.trans ((congrArg _ h).trans h3)), hp, ?_, ?_⟩
  · rw [← h2, hh]
    congr 1
    funext i
    rcases i with i | i <;> simp [hr, homQohMatrix, homOhcTwo]
  · have h5 := hh 1
    rw [map_one, h3] at h5
    rw [h5, ← map_zero b.symm]
    congr 1
    funext i
    rcases i with i | i <;> simp only [hr] <;> simp

end Test

end Manin
