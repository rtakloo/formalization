import Manin.HomSmoothedUnfolding
import Mathlib.Algebra.Group.Action.Opposite
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.NumberField.Completion
import Mathlib.NumberTheory.NumberField.ProductFormula

/-! Heights of rational points as transported orbit coordinates, (13.1)–(13.2).

`HomHeightMatch` asks that 𝐡_k(z·γ) = λ_z(γk), where λ_z(g) = (u(z·g), a_z(g)). Here it is derived
from local data: the product formula, linearized line bundles with local metrics, and invariant
sections of the boundary bundles.

A line bundle L is represented by its punctured total space L^×, the set of pairs of a point and a
nonzero vector over it. It carries commuting actions of the scalars and of the group, and the
nonzero vectors over one rational point form one orbit of F^×. The logarithmic coordinate is
λ(e, g) = −∑_v log ‖e·g_v‖_v for a nonzero rational vector e.

Conventions, as in the manuscript. All actions are on the right, written `x <• g`. The transported
norm is ‖e‖_k = ‖e·k‖ and the height has a negative logarithm. So e·(hg) = χ(h)(e·g) gives
λ(e, hg) = λ(e, g) − log |χ(h)|. No inverse occurs in (13.1)–(13.2).

The last part treats the torus quotient T\SL₂ over a number field. All its data are constructed. -/

namespace Manin

open Function Set
open scoped RightActions

/-! ### Places and the product formula -/

/-- Normalized absolute values on fields `K v` that contain F, in the application the completions of
F. Completeness is not required. Almost every absolute value is nonarchimedean, every x ≠ 0 in F has
absolute value one almost everywhere, and the product formula holds. The absolute values are
multiplicative, and no triangle inequality is asked, since the normalized value at a complex place
is the square of the usual one (TeX 1040–1041). -/
structure HomOhcPlaces (F : Type*) [Field F] {I : Type*} (K : I → Type*) [∀ v, Field (K v)] where
  abs : ∀ v, K v →*₀ ℝ
  emb : ∀ v, F →+* K v
  nonneg : ∀ v x, 0 ≤ abs v x
  ultra : ∀ᶠ v in Filter.cofinite, ∀ x y, abs v (x + y) ≤ max (abs v x) (abs v y)
  finite : ∀ x : F, x ≠ 0 → (mulSupport fun v => abs v (emb v x)).Finite
  product : ∀ x : F, x ≠ 0 → ∏ᶠ v, abs v (emb v x) = 1

section General

variable {F : Type*} [Field F] {I : Type*} {K : I → Type*} [∀ v, Field (K v)]

/-- The absolute value of a unit is positive. -/
theorem hom_ohc_abs_pos (Pl : HomOhcPlaces F K) (v : I) (c : (K v)ˣ) : 0 < Pl.abs v c :=
  lt_of_le_of_ne (Pl.nonneg v _) ((map_ne_zero (Pl.abs v)).mpr c.ne_zero).symm

/-- The support of the logarithms of a family with almost all members one is finite. -/
theorem hom_ohc_log_finite {f : I → ℝ} (hf : (mulSupport f).Finite) :
    (support fun v => Real.log (f v)).Finite :=
  hf.subset fun v hv h => hv (by simp [show f v = 1 from h])

/-- The additive product formula ∑_v log |c|_v = 0 for c ∈ F^×. -/
theorem hom_ohc_product_log (Pl : HomOhcPlaces F K) (c : Fˣ) :
    ∑ᶠ v, Real.log (Pl.abs v (Units.map (Pl.emb v).toMonoidHom c : (K v)ˣ)) = 0 := by
  have hf := Pl.finite c c.ne_zero
  have h1 := Pl.product c c.ne_zero
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hf.toFinset) (by simp)] at h1
  rw [finsum_eq_sum_of_support_subset _ (s := hf.toFinset) (fun v hv => by
    simpa using fun h => hv (by simp [h])), ← Real.log_one, ← h1, Real.log_prod]
  · rfl
  · exact fun v _ => (hom_ohc_abs_pos Pl v (Units.map (Pl.emb v).toMonoidHom c)).ne'

/-! ### Linearized metrized line bundles -/

variable {G R P : Type*} [Group G] [Group R] [MulAction Rᵐᵒᵖ P]
  {Gv X : I → Type*} [∀ v, Group (Gv v)] [∀ v, MulAction (Gv v)ᵐᵒᵖ (X v)]

/-- A line bundle on U with a linearization and an adelic metric. `E` is the set L^×(F) of pairs of
a rational point and a nonzero rational vector over it, and `Ev v` is L^×(F_v).

The geometric content is the existence of rational vectors, the fact that fibers of L are lines, and
the compatibility of the two actions. The metric content is ‖ce‖ = |c| ‖e‖ and that, for rational e
and adelic g, almost all norms ‖e·g_v‖ are one. No field relates norms at different group elements
or mentions a sum over places. The norms of two rational vectors over one point differ at single
places, by |c|_v. -/
structure HomOhcBundle (Pl : HomOhcPlaces F K) (pr : ∀ v, G →* Gv v) (r : R →* G)
    (loc : ∀ v, P → X v) (E : Type*) (Ev : I → Type*) [MulAction Fˣ E]
    [∀ v, MulAction (K v)ˣ (Ev v)] [MulAction Rᵐᵒᵖ E] [∀ v, MulAction (Gv v)ᵐᵒᵖ (Ev v)] where
  base : E → P
  baseV : ∀ v, Ev v → X v
  map : ∀ v, E → Ev v
  norm : ∀ v, Ev v → ℝ
  /-- The line L_x(F) has a nonzero vector. -/
  frame : ∀ x, ∃ e, base e = x
  /-- Two nonzero vectors on a line are proportional, over F and over each completion. -/
  line : ∀ e e', base e = base e' → ∃ c : Fˣ, e' = c • e
  lineV : ∀ v e e', baseV v e = baseV v e' → ∃ c : (K v)ˣ, e' = c • e
  base_act : ∀ (e : E) (γ : R), base (e <• γ) = base e <• γ
  baseV_act : ∀ v (e : Ev v) (g : Gv v), baseV v (e <• g) = baseV v e <• g
  baseV_map : ∀ v e, baseV v (map v e) = loc v (base e)
  map_smul : ∀ v (c : Fˣ) (e : E), map v (c • e) = Units.map (Pl.emb v).toMonoidHom c • map v e
  map_act : ∀ v (e : E) (γ : R), map v (e <• γ) = map v e <• pr v (r γ)
  /-- The group acts linearly on the fibers. -/
  linear : ∀ v (c : (K v)ˣ) (e : Ev v) (g : Gv v), (c • e) <• g = c • (e <• g)
  norm_pos : ∀ v e, 0 < norm v e
  norm_smul : ∀ v (c : (K v)ˣ) (e : Ev v), norm v (c • e) = Pl.abs v c * norm v e
  norm_finite : ∀ e (g : G), (mulSupport fun v => norm v (map v e <• pr v g)).Finite

section Bundle

variable {Pl : HomOhcPlaces F K} {pr : ∀ v, G →* Gv v} {r : R →* G} {loc : ∀ v, P → X v}
  {E : Type*} {Ev : I → Type*} [MulAction Fˣ E] [∀ v, MulAction (K v)ˣ (Ev v)]
  [MulAction Rᵐᵒᵖ E] [∀ v, MulAction (Gv v)ᵐᵒᵖ (Ev v)]

/-- λ(e, g) = −∑_v log ‖e·g_v‖_v for a nonzero rational vector e and g ∈ G(𝔸) (TeX 3920). -/
noncomputable def homOhcLog (B : HomOhcBundle Pl pr r loc E Ev) (e : E) (g : G) : ℝ :=
  -∑ᶠ v, Real.log (B.norm v (B.map v e <• pr v g))

/-- Multiplication of the vectors by local scalars c_v, almost all of absolute value one, changes
the sum of the logarithms by ∑ log |c_v|. -/
theorem hom_ohc_sum_smul (B : HomOhcBundle Pl pr r loc E Ev) (e : E) (g : G)
    (c : ∀ v, (K v)ˣ) (hc : (mulSupport fun v => Pl.abs v (c v)).Finite) :
    -∑ᶠ v, Real.log (B.norm v (c v • (B.map v e <• pr v g))) =
      homOhcLog B e g - ∑ᶠ v, Real.log (Pl.abs v (c v)) := by
  have h1 (v : I) : Real.log (B.norm v (c v • (B.map v e <• pr v g))) =
      Real.log (Pl.abs v (c v)) + Real.log (B.norm v (B.map v e <• pr v g)) := by
    rw [B.norm_smul, Real.log_mul (hom_ohc_abs_pos Pl v _).ne' (B.norm_pos v _).ne']
  rw [finsum_congr h1, finsum_add_distrib (hom_ohc_log_finite hc)
    (hom_ohc_log_finite (B.norm_finite e g)), homOhcLog]
  ring

/-- λ(ce, g) = λ(e, g) for c ∈ F^×, by the product formula. -/
theorem hom_ohc_log_smul (B : HomOhcBundle Pl pr r loc E Ev) (c : Fˣ) (e : E) (g : G) :
    homOhcLog B (c • e) g = homOhcLog B e g := by
  have h1 := hom_ohc_sum_smul B e g (fun v => Units.map (Pl.emb v).toMonoidHom c)
    (Pl.finite c c.ne_zero)
  rw [hom_ohc_product_log, sub_zero] at h1
  simpa only [homOhcLog, B.map_smul, B.linear] using h1

/-- λ(e, g) depends only on the rational point below e. -/
theorem hom_ohc_log_fiber (B : HomOhcBundle Pl pr r loc E Ev) {e e' : E}
    (h : B.base e = B.base e') (g : G) : homOhcLog B e' g = homOhcLog B e g := by
  obtain ⟨c, rfl⟩ := B.line e e' h
  exact hom_ohc_log_smul B c e g

/-- λ(e·γ, k) = λ(e, γk) for γ ∈ G(F). This is associativity of the action on vectors. -/
theorem hom_ohc_log_act (B : HomOhcBundle Pl pr r loc E Ev) (e : E) (γ : R) (k : G) :
    homOhcLog B (e <• γ) k = homOhcLog B e (r γ * k) := by
  simp only [homOhcLog, B.map_act, map_mul, MulOpposite.op_mul, mul_smul]

/-- The transported height ⟨L, 𝐡_k(x)⟩ = −∑_v log ‖e_x·k_v‖_v of a rational point x, for a choice of
e_x (TeX 1650). At k = 1 it is the height of §1. -/
noncomputable def homOhcHeight (B : HomOhcBundle Pl pr r loc E Ev) (x : P) (k : G) : ℝ :=
  homOhcLog B (B.frame x).choose k

/-- The transported height can be computed with any nonzero rational vector over x. -/
theorem hom_ohc_height_eq (B : HomOhcBundle Pl pr r loc E Ev) (e : E) (k : G) :
    homOhcHeight B (B.base e) k = homOhcLog B e k :=
  hom_ohc_log_fiber B (B.frame (B.base e)).choose_spec.symm k

/-- One coordinate of 𝐡_k(z·γ) = λ_z(γk), for every nonzero rational vector e over z (TeX 3943). -/
theorem hom_ohc_height_orbit (B : HomOhcBundle Pl pr r loc E Ev) (e : E) (γ : R) (k : G) :
    homOhcHeight B (B.base e <• γ) k = homOhcLog B e (r γ * k) := by
  rw [← B.base_act, hom_ohc_height_eq, hom_ohc_log_act]

/-- 𝐡_{γk}(x) = 𝐡_k(x·γ) for γ ∈ G(F) (TeX 1655–1656). -/
theorem hom_ohc_height_transport (B : HomOhcBundle Pl pr r loc E Ev) (x : P) (γ : R) (k : G) :
    homOhcHeight B x (r γ * k) = homOhcHeight B (x <• γ) k := by
  obtain ⟨e, rfl⟩ := B.frame x
  rw [hom_ohc_height_orbit, hom_ohc_height_eq]

/-- The shift (13.2) in one coordinate. If h ∈ G(𝔸) fixes the point z at every place, then it acts
on the vectors over z by scalars χ_v(h), almost all of absolute value one, and
λ_z(hg) = λ_z(g) − ∑_v log |χ_v(h)|. -/
theorem hom_ohc_shift (B : HomOhcBundle Pl pr r loc E Ev) (e : E) (h : G)
    (hh : ∀ v, loc v (B.base e) <• pr v h = loc v (B.base e)) :
    ∃ c : ∀ v, (K v)ˣ, (∀ v, B.map v e <• pr v h = c v • B.map v e) ∧
      (mulSupport fun v => Pl.abs v (c v)).Finite ∧
      ∀ g, homOhcLog B e (h * g) = homOhcLog B e g - ∑ᶠ v, Real.log (Pl.abs v (c v)) := by
  have h1 (v : I) := B.lineV v (B.map v e) (B.map v e <• pr v h)
    (by rw [B.baseV_act, B.baseV_map, hh])
  choose c hc using h1
  have hf : (mulSupport fun v => Pl.abs v (c v)).Finite := by
    refine ((B.norm_finite e h).union (B.norm_finite e 1)).subset fun v hv => ?_
    by_contra h2
    simp only [mem_union, mem_mulSupport, not_or, not_not, map_one, MulOpposite.op_one,
      one_smul] at h2
    rw [hc, B.norm_smul, h2.2, mul_one] at h2
    exact hv h2.1
  refine ⟨c, hc, hf, fun g => ?_⟩
  rw [← hom_ohc_sum_smul B e g c hf]
  simp only [homOhcLog, map_mul, MulOpposite.op_mul, mul_smul, hc, B.linear]

/-- The effect of a multiplier of a section. Suppose the values s(x·g_v) of a local section are
d_v (s(x)·g_v), where s(x) is the rational vector e. Then the coordinate of s at x·g is
λ(e, g) − ∑_v log |d_v|. -/
theorem hom_ohc_semi (B : HomOhcBundle Pl pr r loc E Ev) (e : E) (g : G) (s : ∀ v, X v → Ev v)
    (d : ∀ v, (K v)ˣ) (hd : (mulSupport fun v => Pl.abs v (d v)).Finite)
    (hs : ∀ v, s v (loc v (B.base e) <• pr v g) = d v • (B.map v e <• pr v g)) :
    -∑ᶠ v, Real.log (B.norm v (s v (loc v (B.base e) <• pr v g))) =
      homOhcLog B e g - ∑ᶠ v, Real.log (Pl.abs v (d v)) := by
  simp only [hs]
  exact hom_ohc_sum_smul B e g d hd

/-- A section of L over U without zeros, over F and over the completions, that is invariant under
the group. For L = 𝒪(D_j) this is the canonical section (TeX 893–895). -/
structure HomOhcSection (B : HomOhcBundle Pl pr r loc E Ev) where
  sec : P → E
  secV : ∀ v, X v → Ev v
  base_sec : ∀ x, B.base (sec x) = x
  map_sec : ∀ v x, B.map v (sec x) = secV v (loc v x)
  invariant : ∀ v x (g : Gv v), secV v (x <• g) = secV v x <• g

/-- The boundary coordinate is −∑_v log ‖s(z·g_v)‖_v = λ(s(z), g), since s is invariant
(TeX 3937–3938). This is the case of multiplier one of `hom_ohc_semi`. -/
theorem hom_ohc_boundary (B : HomOhcBundle Pl pr r loc E Ev) (s : HomOhcSection B) (z : P)
    (g : G) : -∑ᶠ v, Real.log (B.norm v (s.secV v (loc v z <• pr v g))) =
      homOhcLog B (s.sec z) g := by
  have h1 := hom_ohc_semi B (s.sec z) g s.secV 1 (by simp [mulSupport]) fun v => by
    rw [s.base_sec, s.invariant, s.map_sec, Pi.one_apply, one_smul]
  simpa [s.base_sec] using h1

end Bundle

/-! ### The height match -/

/-- The adelic points U(𝔸), given by their components, with the action of G(𝔸) and the diagonal
embedding of U(F). -/
structure HomOhcAdelic (pr : ∀ v, G →* Gv v) (r : R →* G) (loc : ∀ v, P → X v) (Y : Type*)
    [MulAction Gᵐᵒᵖ Y] where
  coord : Y → ∀ v, X v
  injective : Injective coord
  coord_act : ∀ y (g : G) v, coord (y <• g) v = coord y v <• pr v g
  diag : P → Y
  coord_diag : ∀ x v, coord (diag x) v = loc v x
  loc_act : ∀ v x (γ : R), loc v (x <• γ) = loc v x <• pr v (r γ)

/-- The diagonal embedding is equivariant for G(F). -/
theorem hom_ohc_diag {pr : ∀ v, G →* Gv v} {r : R →* G} {loc : ∀ v, P → X v} {Y : Type*}
    [MulAction Gᵐᵒᵖ Y] (T : HomOhcAdelic pr r loc Y) (x : P) (γ : R) :
    T.diag (x <• γ) = T.diag x <• r γ :=
  T.injective (funext fun v => by rw [T.coord_act, T.coord_diag, T.coord_diag, T.loc_act])

variable {V J S : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype J] [Fintype S]

/-- The splitting t ↦ (t_D, t_U) of the dual Picard space, from the values of t on the boundary
classes and on the chosen lifts (TeX 920). -/
noncomputable def homOhcSplit (b : V ≃L[ℝ] (J ⊕ S → ℝ)) : V ≃L[ℝ] (J → ℝ) × (S → ℝ) :=
  b.trans (LinearEquiv.sumArrowLequivProdArrow J S ℝ ℝ).toContinuousLinearEquiv

/-- The inverse of the splitting. -/
theorem hom_ohc_split_symm (b : V ≃L[ℝ] (J ⊕ S → ℝ)) (f : J → ℝ) (g : S → ℝ) :
    (homOhcSplit b).symm (f, g) = b.symm (Sum.elim f g) := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  simp only [homOhcSplit, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply]
  rfl

variable {Pl : HomOhcPlaces F K} {pr : ∀ v, G →* Gv v} {r : R →* G} {loc : ∀ v, P → X v}
  {E : J ⊕ S → Type*} {Ev : J ⊕ S → I → Type*} [∀ i, MulAction Fˣ (E i)]
  [∀ i v, MulAction (K v)ˣ (Ev i v)] [∀ i, MulAction Rᵐᵒᵖ (E i)]
  [∀ i v, MulAction (Gv v)ᵐᵒᵖ (Ev i v)] {Y A O : Type*} [MulAction Gᵐᵒᵖ Y]

/-- The boundary coordinates u_j(y) = −∑_v log ‖s_j(y_v)‖_v of an adelic point (TeX 1102–1104).

The data give finite support of this sum only at the points y = z·g with z rational. At any other
point where the support is infinite, the value of the sum `∑ᶠ` is 0 by convention. -/
noncomputable def homOhcBoundary (B : ∀ i, HomOhcBundle Pl pr r loc (E i) (Ev i))
    (s : ∀ j : J, HomOhcSection (B (.inl j))) (T : HomOhcAdelic pr r loc Y) (y : Y) (j : J) : ℝ :=
  -∑ᶠ v, Real.log ((B (.inl j)).norm v ((s j).secV v (T.coord y v)))

/-- The character coordinates a_z(g) = −∑_v log ‖e_{z,i}·g_v‖_v, for fixed rational vectors e_{z,i}
over z (TeX 3920, 3939). -/
noncomputable def homOhcCharacter (B : ∀ i, HomOhcBundle Pl pr r loc (E i) (Ev i))
    (w : O → ∀ i : S, E (.inr i)) (z : O) (g : G) (i : S) : ℝ :=
  homOhcLog (B (.inr i)) (w z i) g

/-- The vector 𝐡_k(x) with ⟨L_i, 𝐡_k(x)⟩ = −∑_v log ‖e_{x,i}·k_v‖_v for every basis bundle. Here `b`
takes the values of a functional on the basis. -/
noncomputable def homOhcVector (b : V ≃L[ℝ] (J ⊕ S → ℝ))
    (B : ∀ i, HomOhcBundle Pl pr r loc (E i) (Ev i)) (k : G) (x : P) : V :=
  b.symm fun i => homOhcHeight (B i) x k

/-- **Compatibility of heights, (13.1).** `HomHeightMatch` holds for the heights, boundary
coordinates and character coordinates defined by linearized metrized line bundles L_i, i ∈ J ⊕ S, if
those with i ∈ J have invariant sections. The group Γ is the image of G(F) in G(𝔸). The rational
representatives z and the vectors over them are arbitrary. -/
theorem hom_ohc_height_match (b : V ≃L[ℝ] (J ⊕ S → ℝ))
    (B : ∀ i, HomOhcBundle Pl pr r loc (E i) (Ev i)) (s : ∀ j : J, HomOhcSection (B (.inl j)))
    (T : HomOhcAdelic pr r loc Y) (hr : Injective r) (ξ : Y → A) (rep : O → P)
    (w : O → ∀ i : S, E (.inr i)) (hw : ∀ z i, (B (.inr i)).base (w z i) = rep z) :
    HomHeightMatch (W := J → ℝ) (Z := S → ℝ) (homOhcSplit b) ξ
      (homOhcBoundary B s T) (fun z g => T.diag (rep z) <• g)
      (homOhcCharacter B w) (fun z (γ : r.range) => rep z <• (r.ofInjective hr).symm γ)
      (homOhcVector b B) (fun k x => ξ (T.diag x <• k)) := by
  have hγ (γ : r.range) : r ((r.ofInjective hr).symm γ) = γ :=
    congrArg Subtype.val ((r.ofInjective hr).apply_symm_apply γ)
  refine ⟨fun z γ k => ?_, fun z γ k => ?_⟩
  · have h1 (i : J ⊕ S) : homOhcHeight (B i) (rep z <• (r.ofInjective hr).symm γ) k =
        Sum.elim (homOhcBoundary B s T (T.diag (rep z) <• ((γ : G) * k)))
          (homOhcCharacter B w z (γ * k)) i := by
      rcases i with j | i
      · have h2 := hom_ohc_height_orbit (B (.inl j)) ((s j).sec (rep z))
          ((r.ofInjective hr).symm γ) k
        rw [(s j).base_sec, hγ, ← hom_ohc_boundary] at h2
        simpa only [Sum.elim_inl, homOhcBoundary, T.coord_act, T.coord_diag] using h2
      · have h2 := hom_ohc_height_orbit (B (.inr i)) (w z i) ((r.ofInjective hr).symm γ) k
        rwa [hw, hγ] at h2
    exact (congrArg b.symm (funext h1)).trans (hom_ohc_split_symm b _ _).symm
  · rw [hom_ohc_diag, hγ, MulOpposite.op_mul, mul_smul]

end General

/-! ### Number fields -/

section NumberField

open NumberField IsDedekindDomain

variable (F : Type*) [Field F] [NumberField F]

/-- The completion of a number field at an infinite place, or at a maximal ideal. -/
def HomOhcCompletion : InfinitePlace F ⊕ HeightOneSpectrum (𝓞 F) → Type _
  | .inl w => w.Completion
  | .inr w => w.adicCompletion F

/-- The completions are normed fields. -/
noncomputable instance homOhcCompletionField : ∀ v, NormedField (HomOhcCompletion F v)
  | .inl w => inferInstanceAs (NormedField w.Completion)
  | .inr w => inferInstanceAs (NormedField (w.adicCompletion F))

/-- The normalized absolute value: the norm at a finite or real place, and its square at a complex
place. -/
noncomputable def homOhcAbs : ∀ v, HomOhcCompletion F v →*₀ ℝ
  | .inl w => (powMonoidWithZeroHom (InfinitePlace.mult_ne_zero (w := w))).comp normHom
  | .inr _ => normHom

/-- The embedding of F in its completions. -/
noncomputable def homOhcEmb : ∀ v, F →+* HomOhcCompletion F v
  | .inl w => (UniformSpace.Completion.coeRingHom (α := WithAbs w.1)).comp
      (WithAbs.equiv w.1).symm.toRingHom
  | .inr w => FinitePlace.embedding w

/-- The normalized value at an infinite place. -/
theorem hom_ohc_abs_inl (w : InfinitePlace F) (x : F) :
    homOhcAbs F (.inl w) (homOhcEmb F (.inl w) x) = w x ^ w.mult :=
  congrArg (· ^ w.mult) (InfinitePlace.Completion.norm_coe w ((WithAbs.equiv w.1).symm x))

/-- The value at a finite place. -/
theorem hom_ohc_abs_inr (w : HeightOneSpectrum (𝓞 F)) (x : F) :
    homOhcAbs F (.inr w) (homOhcEmb F (.inr w) x) = FinitePlace.mk w x := rfl

/-- A nonzero element of F has value one at almost all finite places. -/
theorem hom_ohc_finite_inr {x : F} (hx : x ≠ 0) :
    (mulSupport fun w => homOhcAbs F (.inr w) (homOhcEmb F (.inr w) x)).Finite :=
  (FinitePlace.mulSupport_finite hx).preimage
    (FinitePlace.equivHeightOneSpectrum (K := F)).symm.injective.injOn

/-- The places of a number field. The product formula is the theorem of Mathlib. -/
noncomputable def homOhcNumberField : HomOhcPlaces F (HomOhcCompletion F) where
  abs := homOhcAbs F
  emb := homOhcEmb F
  nonneg := by
    rintro (w | w) x
    · exact pow_nonneg (norm_nonneg (E := HomOhcCompletion F (.inl w)) x) _
    · exact norm_nonneg (E := HomOhcCompletion F (.inr w)) x
  ultra := by
    refine ((finite_range Sum.inl).subset fun v hv => ?_)
    rcases v with w | w
    · exact mem_range_self w
    · exact absurd (fun x y : w.adicCompletion F => IsUltrametricDist.norm_add_le_max x y) hv
  finite x hx := by
    rw [← finite_preimage_inl_and_inr]
    exact ⟨toFinite _, hom_ohc_finite_inr F hx⟩
  product x hx := by
    have hf := hom_ohc_finite_inr F hx
    have h1 : ∏ᶠ w, homOhcAbs F (.inr w) (homOhcEmb F (.inr w) x) = ∏ᶠ w : FinitePlace F, w x :=
      finprod_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := F)).symm (f := fun w => w x)
    rw [← finprod_mem_univ, ← range_inl_union_range_inr,
      finprod_mem_union' isCompl_range_inl_range_inr.disjoint ((finite_range _).inter_of_left _)
        ((hf.image Sum.inr).subset ?_),
      finprod_mem_range Sum.inl_injective, finprod_mem_range Sum.inr_injective, h1,
      finprod_eq_prod_of_fintype]
    · simp only [hom_ohc_abs_inl]
      exact prod_abs_eq_one hx
    · rintro _ ⟨⟨w, rfl⟩, hw⟩
      exact ⟨w, hw, rfl⟩

/-- The normalized value of 2 at an infinite place is greater than one. -/
theorem hom_ohc_abs_two (w : InfinitePlace F) :
    1 < (homOhcNumberField F).abs (.inl w) ((homOhcNumberField F).emb (.inl w) 2) := by
  have h1 : w (2 : F) = 2 := by rw [← w.norm_embedding_eq, map_ofNat]; norm_num
  exact (hom_ohc_abs_inl F w 2).symm ▸ h1.symm ▸
    one_lt_pow₀ one_lt_two (InfinitePlace.mult_ne_zero (w := w))

end NumberField

/-! ### The torus quotient T\SL₂ -/

section Quadric

open Matrix Filter

/-- The variety U = T\SL₂ as the affine quadric of 2 × 2 matrices M with trace one and determinant
zero. Such an M is the projection on a line p of row vectors along another line q. So U is
ℙ¹ × ℙ¹ without the diagonal. -/
def HomOhcQuadric (k : Type*) [Field k] := {M : Matrix (Fin 2) (Fin 2) k // M.trace = 1 ∧ M.det = 0}

/-- The boundary bundle 𝒪(D) on U, D the diagonal. The element `⟨M, c⟩` is the vector c·s_D(M),
where s_D is the canonical section. -/
@[ext] structure HomOhcDiagonal (k : Type*) [Field k] where
  pt : HomOhcQuadric k
  coef : kˣ

/-- The bundle 𝒪(−1, 0) on U. A nonzero vector over M is a nonzero row vector on the line p, that is
w·M = w. The stabilizer of a point acts on it by a generator of the characters of T. -/
@[ext] structure HomOhcLine (k : Type*) [Field k] where
  pt : HomOhcQuadric k
  vec : Fin 2 → k
  ne : vec ≠ 0
  fix : vec ᵥ* pt.1 = vec

section Field

variable {k l : Type*} [Field k] [Field l]

/-- The right action M·g = g⁻¹Mg. -/
instance homOhcQuadricAction : MulAction (SpecialLinearGroup (Fin 2) k)ᵐᵒᵖ (HomOhcQuadric k) where
  smul g M := ⟨(g.unop⁻¹).1 * M.1 * g.unop.1, by
    rw [trace_mul_comm, ← mul_assoc, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
      SpecialLinearGroup.coe_one, one_mul, M.2.1], by rw [det_mul, det_mul, M.2.2]; simp⟩
  one_smul M := Subtype.ext (by
    show ((1 : SpecialLinearGroup (Fin 2) k)⁻¹).1 * M.1 * (1 : SpecialLinearGroup (Fin 2) k).1 = M.1
    rw [inv_one, SpecialLinearGroup.coe_one, one_mul, mul_one])
  mul_smul g h M := Subtype.ext (by
    show ((h.unop * g.unop)⁻¹).1 * M.1 * (h.unop * g.unop).1 =
      (g.unop⁻¹).1 * ((h.unop⁻¹).1 * M.1 * h.unop.1) * g.unop.1
    simp only [_root_.mul_inv_rev, SpecialLinearGroup.coe_mul, mul_assoc])

/-- The matrix of M·g. -/
theorem hom_ohc_quadric_act (M : HomOhcQuadric k) (g : SpecialLinearGroup (Fin 2) k) :
    (M <• g).1 = (g⁻¹).1 * M.1 * g.1 := rfl

/-- Scalars act on the coefficient of s_D. -/
instance homOhcDiagonalScalar : MulAction kˣ (HomOhcDiagonal k) where
  smul c e := ⟨e.pt, c * e.coef⟩
  one_smul _ := HomOhcDiagonal.ext rfl (one_mul _)
  mul_smul _ _ _ := HomOhcDiagonal.ext rfl (mul_assoc _ _ _)

/-- The linearization that fixes the canonical section. -/
instance homOhcDiagonalAction :
    MulAction (SpecialLinearGroup (Fin 2) k)ᵐᵒᵖ (HomOhcDiagonal k) where
  smul g e := ⟨g • e.pt, e.coef⟩
  one_smul _ := HomOhcDiagonal.ext (one_smul _ _) rfl
  mul_smul _ _ _ := HomOhcDiagonal.ext (mul_smul _ _ _) rfl

/-- Scalars act on the vector. -/
instance homOhcLineScalar : MulAction kˣ (HomOhcLine k) where
  smul c e := ⟨e.pt, (c : k) • e.vec, smul_ne_zero c.ne_zero e.ne, by rw [vecMul_smul, e.fix]⟩
  one_smul _ := HomOhcLine.ext rfl (one_smul k _)
  mul_smul c d _ := HomOhcLine.ext rfl (mul_smul (c : k) (d : k) _)

/-- A row vector is recovered from its translate. -/
theorem hom_ohc_vec_cancel (w : Fin 2 → k) (g : SpecialLinearGroup (Fin 2) k) :
    (w ᵥ* g.1) ᵥ* (g⁻¹).1 = w := by
  rw [vecMul_vecMul, ← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one,
    vecMul_one]

/-- The linear action w·g on row vectors. -/
instance homOhcLineAction : MulAction (SpecialLinearGroup (Fin 2) k)ᵐᵒᵖ (HomOhcLine k) where
  smul g e := ⟨g • e.pt, e.vec ᵥ* g.unop.1, fun h => e.ne (by
      rw [← hom_ohc_vec_cancel e.vec g.unop, h, zero_vecMul]), by
    show (e.vec ᵥ* g.unop.1) ᵥ* ((g.unop⁻¹).1 * e.pt.1 * g.unop.1) = _
    rw [← vecMul_vecMul, ← vecMul_vecMul, hom_ohc_vec_cancel, e.fix]⟩
  one_smul _ := HomOhcLine.ext (one_smul _ _) (vecMul_one _)
  mul_smul g h e := HomOhcLine.ext (mul_smul _ _ _) (by
    show e.vec ᵥ* (h.unop.1 * g.unop.1) = (e.vec ᵥ* h.unop.1) ᵥ* g.unop.1
    rw [vecMul_vecMul])

/-- Every point of U has a nonzero vector on its line: a nonzero row of M. -/
theorem hom_ohc_line_frame (M : HomOhcQuadric k) : ∃ e : HomOhcLine k, e.pt = M := by
  have h1 := M.2.1
  have h2 := M.2.2
  rw [trace_fin_two] at h1
  rw [det_fin_two] at h2
  by_cases h : M.1 0 0 = 0
  · refine ⟨⟨M, M.1 1, fun h3 => ?_, ?_⟩, rfl⟩
    · have h4 : M.1 1 1 = 0 := congrFun h3 1
      simp [h, h4] at h1
    · funext j
      fin_cases j <;> simp only [vecMul, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one]
      · linear_combination M.1 1 0 * h1
      · linear_combination M.1 1 1 * h1 - h2
  · refine ⟨⟨M, M.1 0, fun h3 => h (congrFun h3 0), ?_⟩, rfl⟩
    funext j
    fin_cases j <;> simp only [vecMul, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one]
    · linear_combination M.1 0 0 * h1 - h2
    · linear_combination M.1 0 1 * h1

/-- Two nonzero vectors on the line of M are proportional. -/
theorem hom_ohc_line_line (e e' : HomOhcLine k) (h : e.pt = e'.pt) : ∃ c : kˣ, e' = c • e := by
  have h1 := e.pt.2.1
  rw [trace_fin_two] at h1
  have f0 := congrFun e.fix 0
  have f1 := congrFun e.fix 1
  have g0 := congrFun e'.fix 0
  have g1 := congrFun e'.fix 1
  rw [← h] at g0 g1
  simp only [vecMul, dotProduct, Fin.sum_univ_two] at f0 f1 g0 g1
  have h3 : e.vec 0 * e'.vec 1 = e'.vec 0 * e.vec 1 := by
    linear_combination (e.vec 0 * e'.vec 1 - e'.vec 0 * e.vec 1) * h1 - e.vec 0 * g1 +
      e'.vec 0 * f1 - e'.vec 1 * f0 + e.vec 1 * g0
  have h4 (c : k) (hc : e'.vec = c • e.vec) : ∃ c : kˣ, e' = c • e :=
    ⟨Units.mk0 c fun h => e'.ne (by rw [hc, h, zero_smul]), HomOhcLine.ext h.symm hc⟩
  by_cases h5 : e.vec 0 = 0
  · have h6 : e.vec 1 ≠ 0 := fun h => e.ne (by funext j; fin_cases j <;> simp [h5, h])
    have h7 : e'.vec 0 = 0 := by simpa [h5, h6] using h3.symm
    exact h4 (e'.vec 1 / e.vec 1) (funext fun j => by fin_cases j <;> simp [h5, h6, h7])
  · refine h4 (e'.vec 0 / e.vec 0) (funext fun j => ?_)
    fin_cases j
    · simp [h5]
    · show e'.vec 1 = e'.vec 0 / e.vec 0 * e.vec 1
      rw [div_mul_eq_mul_div, eq_div_iff h5]
      linear_combination h3

/-- Extension of scalars on U. -/
def homOhcQuadricMap (f : k →+* l) (M : HomOhcQuadric k) : HomOhcQuadric l :=
  ⟨M.1.map f, by
    rw [trace_fin_two, map_apply, map_apply, ← map_add, ← trace_fin_two, M.2.1, map_one], by
    have h := congrArg f M.2.2
    rw [det_fin_two, map_sub, map_mul, map_mul, map_zero] at h
    rw [det_fin_two]
    exact h⟩

/-- Extension of scalars is equivariant. -/
theorem hom_ohc_quadric_map (f : k →+* l) (M : HomOhcQuadric k)
    (g : SpecialLinearGroup (Fin 2) k) :
    homOhcQuadricMap f (M <• g) = homOhcQuadricMap f M <• SpecialLinearGroup.map f g :=
  Subtype.ext (by
    rw [hom_ohc_quadric_act, ← map_inv]
    show ((g⁻¹).1 * M.1 * g.1).map f = (g⁻¹).1.map f * M.1.map f * g.1.map f
    rw [Matrix.map_mul, Matrix.map_mul])

/-- Extension of scalars on 𝒪(−1, 0). -/
def homOhcLineMap (f : k →+* l) (e : HomOhcLine k) : HomOhcLine l :=
  ⟨homOhcQuadricMap f e.pt, f ∘ e.vec, fun h => e.ne (funext fun i =>
    f.injective (by simpa using congrFun h i)), by
    show (f ∘ e.vec) ᵥ* e.pt.1.map f = _
    exact funext fun i => (RingHom.map_vecMul f e.pt.1 e.vec i).symm.trans
      (congrArg f (congrFun e.fix i))⟩

/-! ### Maximum norms -/

/-- The maximum norm of a row vector. -/
def homOhcMax (a : k →*₀ ℝ) (w : Fin 2 → k) : ℝ := max (a (w 0)) (a (w 1))

/-- The maximum norm of a matrix. -/
def homOhcMatMax (a : k →*₀ ℝ) (M : Matrix (Fin 2) (Fin 2) k) : ℝ :=
  max (homOhcMax a (M 0)) (homOhcMax a (M 1))

/-- The entries of M are integral. -/
def HomOhcIntegral (a : k →*₀ ℝ) (M : Matrix (Fin 2) (Fin 2) k) : Prop := ∀ i j, a (M i j) ≤ 1

variable {a : k →*₀ ℝ}

/-- Each entry is at most the norm. -/
theorem hom_ohc_le_max (w : Fin 2 → k) (i : Fin 2) : a (w i) ≤ homOhcMax a w := by
  fin_cases i
  exacts [le_max_left _ _, le_max_right _ _]

/-- Each entry of a matrix is at most its norm. -/
theorem hom_ohc_entry_le (M : Matrix (Fin 2) (Fin 2) k) (i j : Fin 2) :
    a (M i j) ≤ homOhcMatMax a M := by
  refine (hom_ohc_le_max (M i) j).trans ?_
  fin_cases i
  exacts [le_max_left _ _, le_max_right _ _]

/-- The norm of a nonzero vector is positive. -/
theorem hom_ohc_max_pos (h0 : ∀ x, 0 ≤ a x) {w : Fin 2 → k} (hw : w ≠ 0) : 0 < homOhcMax a w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  exact (lt_of_le_of_ne (h0 _) ((map_ne_zero a).mpr hi).symm).trans_le (hom_ohc_le_max w i)

/-- ‖cw‖ = |c| ‖w‖ for the maximum norm. -/
theorem hom_ohc_max_smul (h0 : ∀ x, 0 ≤ a x) (c : k) (w : Fin 2 → k) :
    homOhcMax a (c • w) = a c * homOhcMax a w := by
  simp [homOhcMax, mul_max_of_nonneg _ _ (h0 c)]

/-- A matrix of trace one has positive norm. -/
theorem hom_ohc_matMax_pos (h0 : ∀ x, 0 ≤ a x) (M : HomOhcQuadric k) : 0 < homOhcMatMax a M.1 := by
  have h1 := M.2.1
  rw [trace_fin_two] at h1
  have h2 : ∃ i, M.1 i i ≠ 0 := by
    by_contra! h
    simp [h] at h1
  obtain ⟨i, hi⟩ := h2
  exact (lt_of_le_of_ne (h0 _) ((map_ne_zero a).mpr hi).symm).trans_le (hom_ohc_entry_le M.1 i i)

/-- A nonnegative multiplicative function is even. -/
theorem hom_ohc_abs_neg (h0 : ∀ x, 0 ≤ a x) (x : k) : a (-x) = a x := by
  rw [← abs_of_nonneg (h0 (-x)), ← abs_of_nonneg (h0 x), ← sq_eq_sq_iff_abs_eq_abs, ← map_pow,
    ← map_pow, neg_sq]

variable (hu : ∀ x y, a (x + y) ≤ max (a x) (a y)) (h0 : ∀ x, 0 ≤ a x)
include hu h0

/-- Over a nonarchimedean place an integral matrix does not increase the norm of a row vector. -/
theorem hom_ohc_max_mul_le (w : Fin 2 → k) {g : Matrix (Fin 2) (Fin 2) k}
    (hg : HomOhcIntegral a g) : homOhcMax a (w ᵥ* g) ≤ homOhcMax a w := by
  have h1 (j : Fin 2) : a ((w ᵥ* g) j) ≤ homOhcMax a w := by
    simp only [vecMul, dotProduct, Fin.sum_univ_two]
    refine (hu _ _).trans (max_le ?_ ?_) <;> rw [map_mul] <;>
      exact (mul_le_of_le_one_right (h0 _) (hg _ _)).trans (hom_ohc_le_max w _)
  exact max_le (h1 0) (h1 1)

/-- Products of integral matrices are integral. -/
theorem hom_ohc_integral_mul {M N : Matrix (Fin 2) (Fin 2) k} (hM : HomOhcIntegral a M)
    (hN : HomOhcIntegral a N) : HomOhcIntegral a (M * N) := fun i j =>
  (hom_ohc_le_max ((M * N) i) j).trans
    ((congrArg (homOhcMax a) (mul_apply_eq_vecMul M N i)).le.trans
      ((hom_ohc_max_mul_le hu h0 (M i) hN).trans (max_le (hM i 0) (hM i 1))))

omit hu in
/-- The inverse of an integral element of SL₂ is integral. -/
theorem hom_ohc_integral_inv {g : SpecialLinearGroup (Fin 2) k} (hg : HomOhcIntegral a g.1) :
    HomOhcIntegral a (g⁻¹).1 := by
  intro i j
  rw [SpecialLinearGroup.SL2_inv_expl]
  fin_cases i <;> fin_cases j <;> simp [hom_ohc_abs_neg h0, hg _ _]

/-- An integral element of SL₂ preserves the maximum norm. -/
theorem hom_ohc_max_act (w : Fin 2 → k) {g : SpecialLinearGroup (Fin 2) k}
    (hg : HomOhcIntegral a g.1) : homOhcMax a (w ᵥ* g.1) = homOhcMax a w :=
  le_antisymm (hom_ohc_max_mul_le hu h0 w hg) (by
    have h1 := hom_ohc_max_mul_le hu h0 (w ᵥ* g.1) (hom_ohc_integral_inv h0 hg)
    rwa [hom_ohc_vec_cancel] at h1)

omit h0 in
/-- An integral matrix of trace one has norm one. -/
theorem hom_ohc_matMax_one (M : HomOhcQuadric k) (hM : HomOhcIntegral a M.1) :
    homOhcMatMax a M.1 = 1 := by
  refine le_antisymm (max_le (max_le (hM _ _) (hM _ _)) (max_le (hM _ _) (hM _ _))) ?_
  have h1 := hu (M.1 0 0) (M.1 1 1)
  rw [← trace_fin_two, M.2.1, map_one] at h1
  exact h1.trans (max_le (hom_ohc_entry_le _ _ _) (hom_ohc_entry_le _ _ _))

end Field

/-! ### The adelic data of the quadric -/

variable {F : Type*} [Field F] {I : Type*} {K : I → Type*} [∀ v, Field (K v)]
  (Pl : HomOhcPlaces F K)

/-- A matrix over F is integral at almost all places. -/
theorem hom_ohc_integral_rational (M : Matrix (Fin 2) (Fin 2) F) :
    ∀ᶠ v in cofinite, HomOhcIntegral (Pl.abs v) (M.map (Pl.emb v)) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : M i j = 0
  · exact Eventually.of_forall fun v => by simp [h]
  · refine (Pl.finite _ h).subset fun v hv h1 => hv ?_
    exact (show Pl.abs v (Pl.emb v (M i j)) = 1 from h1).le

/-- The group SL₂(𝔸): families of g_v ∈ SL₂(F_v), integral at almost all places. -/
def homOhcAdelicGroup : Subgroup (∀ v, SpecialLinearGroup (Fin 2) (K v)) where
  carrier := {g | ∀ᶠ v in cofinite, HomOhcIntegral (Pl.abs v) (g v).1}
  one_mem' := by
    show ∀ᶠ v in cofinite, HomOhcIntegral (Pl.abs v) (1 : Matrix (Fin 2) (Fin 2) (K v))
    filter_upwards with v i j
    fin_cases i <;> fin_cases j <;> simp
  mul_mem' {g h} hg hh := by
    show ∀ᶠ v in cofinite, HomOhcIntegral (Pl.abs v) ((g v).1 * (h v).1)
    filter_upwards [Pl.ultra, hg, hh] with v hu h1 h2
    exact hom_ohc_integral_mul hu (Pl.nonneg v) h1 h2
  inv_mem' {g} hg := by
    show ∀ᶠ v in cofinite, HomOhcIntegral (Pl.abs v) ((g v)⁻¹).1
    filter_upwards [hg] with v h1
    exact hom_ohc_integral_inv (Pl.nonneg v) h1

/-- The components of an element of SL₂(𝔸). -/
def homOhcComponent (v : I) : homOhcAdelicGroup Pl →* SpecialLinearGroup (Fin 2) (K v) :=
  (Pi.evalMonoidHom _ v).comp (homOhcAdelicGroup Pl).subtype

/-- The diagonal map SL₂(F) → SL₂(𝔸). -/
def homOhcRational : SpecialLinearGroup (Fin 2) F →* homOhcAdelicGroup Pl :=
  (Pi.monoidHom fun v => SpecialLinearGroup.map (Pl.emb v)).codRestrict _
    fun g => hom_ohc_integral_rational Pl g.1

/-- The points U(𝔸): families of points of U(F_v), integral at almost all places. -/
def HomOhcAdelicQuadric :=
  {y : ∀ v, HomOhcQuadric (K v) // ∀ᶠ v in cofinite, HomOhcIntegral (Pl.abs v) (y v).1}

/-- The action of an integral element preserves integral points, at almost all places. -/
theorem hom_ohc_integral_act (y : ∀ v, HomOhcQuadric (K v))
    (hy : ∀ᶠ v in cofinite, HomOhcIntegral (Pl.abs v) (y v).1) (g : homOhcAdelicGroup Pl) :
    ∀ᶠ v in cofinite, HomOhcIntegral (Pl.abs v) (y v <• homOhcComponent Pl v g).1 := by
  filter_upwards [Pl.ultra, hy, g.2] with v hu h1 h2
  exact hom_ohc_integral_mul hu (Pl.nonneg v)
    (hom_ohc_integral_mul hu (Pl.nonneg v) (hom_ohc_integral_inv (Pl.nonneg v) h2) h1) h2

/-- The action of SL₂(𝔸) on U(𝔸), place by place. -/
instance homOhcAdelicAction : MulAction (homOhcAdelicGroup Pl)ᵐᵒᵖ (HomOhcAdelicQuadric Pl) where
  smul g y := ⟨fun v => y.1 v <• homOhcComponent Pl v g.unop, hom_ohc_integral_act Pl y.1 y.2 _⟩
  one_smul y := Subtype.ext (funext fun v => by
    show y.1 v <• homOhcComponent Pl v 1 = y.1 v
    rw [map_one, MulOpposite.op_one, one_smul])
  mul_smul g h y := Subtype.ext (funext fun v => by
    show y.1 v <• homOhcComponent Pl v (h.unop * g.unop) =
      (y.1 v <• homOhcComponent Pl v h.unop) <• homOhcComponent Pl v g.unop
    rw [map_mul, MulOpposite.op_mul, MulAction.mul_smul])

/-- The adelic points of U with the diagonal embedding of U(F). -/
def homOhcQuadricAdelic : HomOhcAdelic (homOhcComponent Pl) (homOhcRational Pl)
    (fun v => homOhcQuadricMap (Pl.emb v)) (HomOhcAdelicQuadric Pl) where
  coord y := y.1
  injective := Subtype.val_injective
  coord_act _ _ _ := rfl
  diag x := ⟨fun v => homOhcQuadricMap (Pl.emb v) x, hom_ohc_integral_rational Pl x.1⟩
  coord_diag _ _ := rfl
  loc_act v x γ := hom_ohc_quadric_map (Pl.emb v) x γ

/-- SL₂(F) embeds in SL₂(𝔸). -/
theorem hom_ohc_rational_injective [Nonempty I] : Injective (homOhcRational Pl) := by
  obtain ⟨v⟩ := ‹Nonempty I›
  intro g h hgh
  have h1 := congrArg (fun x => (homOhcComponent Pl v x).1) hgh
  exact Subtype.ext (Matrix.map_injective (Pl.emb v).injective h1)

/-- The matrix norm of a translate x·g of a rational point is one at almost all places. -/
theorem hom_ohc_matMax_almost (x : HomOhcQuadric F) (g : homOhcAdelicGroup Pl) :
    ∀ᶠ v in cofinite, homOhcMatMax (Pl.abs v)
      (homOhcQuadricMap (Pl.emb v) x <• homOhcComponent Pl v g).1 = 1 := by
  filter_upwards [Pl.ultra, hom_ohc_integral_act Pl (fun v => homOhcQuadricMap (Pl.emb v) x)
    (hom_ohc_integral_rational Pl x.1) g]
    with v hu h1
  exact hom_ohc_matMax_one hu _ h1

/-- The norm of a translate w·g of a nonzero rational vector is one at almost all places. -/
theorem hom_ohc_max_almost {w : Fin 2 → F} (hw : w ≠ 0) (g : homOhcAdelicGroup Pl) :
    ∀ᶠ v in cofinite, homOhcMax (Pl.abs v)
      ((Pl.emb v ∘ w) ᵥ* (homOhcComponent Pl v g).1) = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  have h1 : ∀ᶠ v in cofinite, Pl.abs v (Pl.emb v (w i)) = 1 := Pl.finite _ hi
  filter_upwards [Pl.ultra, g.2, h1, hom_ohc_integral_rational Pl (fun _ => w)] with v hu h2 h3 h4
  exact (hom_ohc_max_act hu (Pl.nonneg v) _ h2).trans <|
    le_antisymm (max_le (h4 0 0) (h4 0 1)) (h3.symm.le.trans (hom_ohc_le_max (_ ∘ w) i))

/-- The boundary bundle 𝒪(D) with the metric ‖s_D(M)‖ = 1 / max |M_ij|. If M is the projection on
the line of p along the line of q, this is |det(p, q)| / (max |p_i| · max |q_i|). -/
noncomputable def homOhcDiagonalBundle : HomOhcBundle Pl (homOhcComponent Pl) (homOhcRational Pl)
    (fun v => homOhcQuadricMap (Pl.emb v)) (HomOhcDiagonal F) (fun v => HomOhcDiagonal (K v)) where
  base e := e.pt
  baseV _ e := e.pt
  map v e := ⟨homOhcQuadricMap (Pl.emb v) e.pt, Units.map (Pl.emb v).toMonoidHom e.coef⟩
  norm v e := Pl.abs v e.coef / homOhcMatMax (Pl.abs v) e.pt.1
  frame x := ⟨⟨x, 1⟩, rfl⟩
  line e e' h := ⟨e'.coef / e.coef, HomOhcDiagonal.ext h.symm (div_mul_cancel _ _).symm⟩
  lineV _ e e' h := ⟨e'.coef / e.coef, HomOhcDiagonal.ext h.symm (div_mul_cancel _ _).symm⟩
  base_act _ _ := rfl
  baseV_act _ _ _ := rfl
  baseV_map _ _ := rfl
  map_smul v c e := HomOhcDiagonal.ext rfl (map_mul (Units.map (Pl.emb v).toMonoidHom) c e.coef)
  map_act v e γ := HomOhcDiagonal.ext (hom_ohc_quadric_map (Pl.emb v) e.pt γ) rfl
  linear _ _ _ _ := rfl
  norm_pos v e := div_pos (hom_ohc_abs_pos Pl v _) (hom_ohc_matMax_pos (Pl.nonneg v) _)
  norm_smul v c e := by
    show Pl.abs v ((c : K v) * e.coef) / _ = Pl.abs v c * (_ / _)
    rw [map_mul, mul_div_assoc]
    rfl
  norm_finite e g := by
    have h1 : ∀ᶠ v in cofinite, Pl.abs v (Pl.emb v e.coef) = 1 := Pl.finite _ e.coef.ne_zero
    refine (h1.and (hom_ohc_matMax_almost Pl e.pt g)).mono fun v h => ?_
    exact (congrArg₂ (· / ·) h.1 h.2).trans (div_one 1)

/-- The bundle 𝒪(−1, 0) with the maximum norm on row vectors. -/
noncomputable def homOhcLineBundle : HomOhcBundle Pl (homOhcComponent Pl) (homOhcRational Pl)
    (fun v => homOhcQuadricMap (Pl.emb v)) (HomOhcLine F) (fun v => HomOhcLine (K v)) where
  base e := e.pt
  baseV _ e := e.pt
  map v e := homOhcLineMap (Pl.emb v) e
  norm v e := homOhcMax (Pl.abs v) e.vec
  frame := hom_ohc_line_frame
  line := hom_ohc_line_line
  lineV _ := hom_ohc_line_line
  base_act _ _ := rfl
  baseV_act _ _ _ := rfl
  baseV_map _ _ := rfl
  map_smul v c e := HomOhcLine.ext rfl (funext fun i => map_mul (Pl.emb v) (c : F) (e.vec i))
  map_act v e γ := HomOhcLine.ext (hom_ohc_quadric_map (Pl.emb v) e.pt γ)
    (funext fun i => RingHom.map_vecMul (Pl.emb v) γ.1 e.vec i)
  linear v c e g := HomOhcLine.ext rfl (vecMul_smul g.1 (c : K v) e.vec)
  norm_pos v e := hom_ohc_max_pos (Pl.nonneg v) e.ne
  norm_smul v c e := hom_ohc_max_smul (Pl.nonneg v) c e.vec
  norm_finite e g := hom_ohc_max_almost Pl e.ne g

/-- The canonical section s_D. It is invariant. -/
noncomputable def homOhcDiagonalSection : HomOhcSection (homOhcDiagonalBundle Pl) where
  sec x := ⟨x, 1⟩
  secV _ x := ⟨x, 1⟩
  base_sec _ := rfl
  map_sec v _ := HomOhcDiagonal.ext rfl (map_one (Units.map (Pl.emb v).toMonoidHom))
  invariant _ _ _ := rfl

/-- The vectors of the two basis bundles 𝒪(D) and 𝒪(−1, 0). -/
def HomOhcTotal (k : Type*) [Field k] : Unit ⊕ Unit → Type _
  | .inl _ => HomOhcDiagonal k
  | .inr _ => HomOhcLine k

/-- Scalars act on both bundles. -/
instance homOhcTotalScalar (k : Type*) [Field k] : ∀ i, MulAction kˣ (HomOhcTotal k i)
  | .inl _ => homOhcDiagonalScalar
  | .inr _ => homOhcLineScalar

/-- The linearizations of both bundles. -/
instance homOhcTotalAction (k : Type*) [Field k] :
    ∀ i, MulAction (SpecialLinearGroup (Fin 2) k)ᵐᵒᵖ (HomOhcTotal k i)
  | .inl _ => homOhcDiagonalAction
  | .inr _ => homOhcLineAction

/-- The two metrized bundles 𝒪(D) and 𝒪(−1, 0). Their classes (1, 1) and (−1, 0) form a basis of
Pic(ℙ¹ × ℙ¹). -/
noncomputable def homOhcQuadricBundle : ∀ i, HomOhcBundle Pl (homOhcComponent Pl)
    (homOhcRational Pl) (fun v => homOhcQuadricMap (Pl.emb v)) (HomOhcTotal F i)
    (fun v => HomOhcTotal (K v) i)
  | .inl _ => homOhcDiagonalBundle Pl
  | .inr _ => homOhcLineBundle Pl

/-- The boundary coordinate u(y) = ∑_v log max |(y_v)_ij|_v. -/
noncomputable def homOhcQuadricBoundary (y : HomOhcAdelicQuadric Pl) : Unit → ℝ :=
  fun _ => ∑ᶠ v, Real.log (homOhcMatMax (Pl.abs v) (y.1 v).1)

/-- On the quadric the sum that defines u(y) has finite support at every y ∈ U(𝔸), not only on the
orbits of rational points. -/
theorem hom_ohc_quadric_boundary_finite (y : HomOhcAdelicQuadric Pl) :
    (support fun v => Real.log (homOhcMatMax (Pl.abs v) (y.1 v).1)).Finite := by
  refine hom_ohc_log_finite ?_
  show ∀ᶠ v in cofinite, _
  filter_upwards [Pl.ultra, y.2] with v h1 h2
  exact hom_ohc_matMax_one h1 _ h2

/-- The character coordinate a_z(g) = −∑_v log max |(w_z·g_v)_i|_v, for a rational vector w_z on the
line of z. -/
noncomputable def homOhcQuadricCharacter {O : Type*} (w : O → HomOhcLine F) (z : O)
    (g : homOhcAdelicGroup Pl) : Unit → ℝ :=
  fun _ => -∑ᶠ v, Real.log (homOhcMax (Pl.abs v)
    ((Pl.emb v ∘ (w z).vec) ᵥ* (homOhcComponent Pl v g).1))

/-- **The height match for T\SL₂.** The coordinates u and a_z are the explicit sums above, and the
heights are those of the two metrized bundles. No geometric hypothesis remains. -/
theorem hom_ohc_quadric_match [Nonempty I] {V A O : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (b : V ≃L[ℝ] (Unit ⊕ Unit → ℝ)) (ξ : HomOhcAdelicQuadric Pl → A)
    (w : O → HomOhcLine F) :
    HomHeightMatch (W := Unit → ℝ) (Z := Unit → ℝ) (homOhcSplit b) ξ (homOhcQuadricBoundary Pl)
      (fun z g => (homOhcQuadricAdelic Pl).diag (w z).pt <• g) (homOhcQuadricCharacter Pl w)
      (fun z (γ : (homOhcRational Pl).range) =>
        (w z).pt <• (MonoidHom.ofInjective (hom_ohc_rational_injective Pl)).symm γ)
      (homOhcVector b (homOhcQuadricBundle Pl))
      (fun k x => ξ ((homOhcQuadricAdelic Pl).diag x <• k)) := by
  have h1 := hom_ohc_height_match b (homOhcQuadricBundle Pl) (fun _ => homOhcDiagonalSection Pl)
    (homOhcQuadricAdelic Pl) (hom_ohc_rational_injective Pl) ξ (fun z => (w z).pt)
    (fun z _ => w z) (fun _ _ => rfl)
  have h2 : homOhcBoundary (homOhcQuadricBundle Pl) (fun _ => homOhcDiagonalSection Pl)
      (homOhcQuadricAdelic Pl) = homOhcQuadricBoundary Pl := by
    funext y j
    rw [homOhcBoundary, homOhcQuadricBoundary, ← finsum_neg_distrib]
    refine finsum_congr fun v => ?_
    show -Real.log (Pl.abs v ((1 : (K v)ˣ) : K v) / homOhcMatMax (Pl.abs v) (y.1 v).1) = _
    rw [Units.val_one, map_one, one_div, Real.log_inv, neg_neg]
  rw [h2] at h1
  exact h1

/-! ### Values of the coordinates -/

/-- The base point: the projection on the first coordinate line, with the vector (1, 0). -/
def homOhcBase (k : Type*) [Field k] : HomOhcLine k :=
  ⟨⟨!![1, 0; 0, 0], by simp [trace_fin_two], by simp⟩, ![1, 0], fun h => by
    simpa using congrFun h 0, by ext i; fin_cases i <;> simp [vecMul, dotProduct]⟩

/-- The sum ∑_v log max(1, |2|_v), the logarithmic height of the point [1 : 2]. -/
noncomputable def homOhcTwo : ℝ := ∑ᶠ v, Real.log (max 1 (Pl.abs v (Pl.emb v 2)))

/-- The logarithmic height h(w) = ∑_v log max |w_i|_v of a row i of g ∈ SL₂(𝔸). -/
noncomputable def homOhcRow (g : homOhcAdelicGroup Pl) (i : Fin 2) : ℝ :=
  ∑ᶠ v, Real.log (homOhcMax (Pl.abs v) ((homOhcComponent Pl v g).1 i))

/-- The matrix of z₀·g. Its rows are multiples of the first row of g. -/
theorem hom_ohc_base_act {k : Type*} [Field k] (g : SpecialLinearGroup (Fin 2) k) :
    ((homOhcBase k).pt <• g).1 = ![g.1 1 1 • g.1 0, (-g.1 1 0) • g.1 0] := by
  rw [hom_ohc_quadric_act, SpecialLinearGroup.SL2_inv_expl]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [homOhcBase, mul_apply, Fin.sum_univ_two]

/-- The base point is compatible with extension of scalars. -/
theorem hom_ohc_base_map {k l : Type*} [Field k] [Field l] (f : k →+* l) :
    homOhcQuadricMap f (homOhcBase k).pt = (homOhcBase l).pt :=
  Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [homOhcQuadricMap, homOhcBase])

/-- The matrix norm of the point z₀·g is the product of the norms of the rows of g. -/
theorem hom_ohc_base_norm {k : Type*} [Field k] {a : k →*₀ ℝ} (h0 : ∀ x, 0 ≤ a x)
    (g : SpecialLinearGroup (Fin 2) k) : homOhcMatMax a ((homOhcBase k).pt <• g).1 =
      homOhcMax a (g.1 0) * homOhcMax a (g.1 1) := by
  rw [hom_ohc_base_act, homOhcMatMax]
  show max (homOhcMax a (g.1 1 1 • g.1 0)) (homOhcMax a ((-g.1 1 0) • g.1 0)) = _
  rw [hom_ohc_max_smul h0, hom_ohc_max_smul h0, hom_ohc_abs_neg h0,
    ← max_mul_of_nonneg _ _ ((h0 _).trans (hom_ohc_le_max (g.1 0) 0)), mul_comm, max_comm]
  rfl

/-- The coordinates on the orbit of z₀. Let p and q be the rows of g ∈ SL₂(𝔸). Then
u(z₀·g) = h(p) + h(q) and a(g) = −h(p). -/
theorem hom_ohc_quadric_rows (g : homOhcAdelicGroup Pl) :
    homOhcQuadricBoundary Pl ((homOhcQuadricAdelic Pl).diag (homOhcBase F).pt <• g) () =
      homOhcRow Pl g 0 + homOhcRow Pl g 1 ∧
    homOhcQuadricCharacter Pl (fun _ : Unit => homOhcBase F) () g () = -homOhcRow Pl g 0 := by
  have h1 (v : I) (i : Fin 2) : (Pl.emb v ∘ Pi.single i 1) ᵥ* (homOhcComponent Pl v g).1 =
      (homOhcComponent Pl v g).1 i := by
    have h2 : Pl.emb v ∘ Pi.single i 1 = Pi.single i 1 := by
      funext j
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    rw [h2, single_one_vecMul]
  have h3 (i : Fin 2) : (support fun v => Real.log (homOhcMax (Pl.abs v)
      ((homOhcComponent Pl v g).1 i))).Finite := by
    refine hom_ohc_log_finite ?_
    have h4 := hom_ohc_max_almost Pl (w := Pi.single i 1) (by simp) g
    simp only [h1] at h4
    exact h4
  constructor
  · rw [homOhcRow, homOhcRow, ← finsum_add_distrib (h3 0) (h3 1)]
    refine finsum_congr fun v => ?_
    have h6 (i : Fin 2) : (homOhcComponent Pl v g).1 i ≠ 0 := fun h => by
      have h7 := (homOhcComponent Pl v g).2
      rw [det_fin_two] at h7
      fin_cases i <;> simp_all
    show Real.log (homOhcMatMax (Pl.abs v) (homOhcQuadricMap (Pl.emb v) (homOhcBase F).pt <•
      homOhcComponent Pl v g).1) = _
    rw [hom_ohc_base_map, hom_ohc_base_norm (Pl.nonneg v),
      Real.log_mul (hom_ohc_max_pos (Pl.nonneg v) (h6 0)).ne'
        (hom_ohc_max_pos (Pl.nonneg v) (h6 1)).ne']
  · have h8 : ![(1 : F), 0] = Pi.single 0 1 := by ext i; fin_cases i <;> simp
    simp only [homOhcQuadricCharacter, homOhcBase, h8, h1, homOhcRow]

/-- The shift (13.2) for the adelic points h = diag(t, t⁻¹) of the stabilizer of z₀. The point
z₀·(hg) is z₀·g, and a(hg) = a(g) − ∑_v log |t_v|_v, with one factor for each place. -/
theorem hom_ohc_quadric_torus (h g : homOhcAdelicGroup Pl)
    (hh : ∀ v, (homOhcComponent Pl v h).1 0 1 = 0 ∧ (homOhcComponent Pl v h).1 1 0 = 0) :
    (homOhcQuadricAdelic Pl).diag (homOhcBase F).pt <• (h * g) =
      (homOhcQuadricAdelic Pl).diag (homOhcBase F).pt <• g ∧
    homOhcQuadricCharacter Pl (fun _ : Unit => homOhcBase F) () (h * g) () =
      homOhcQuadricCharacter Pl (fun _ : Unit => homOhcBase F) () g () -
        ∑ᶠ v, Real.log (Pl.abs v ((homOhcComponent Pl v h).1 0 0)) := by
  have h1 (v : I) : homOhcQuadricMap (Pl.emb v) (homOhcBase F).pt <• homOhcComponent Pl v h =
      homOhcQuadricMap (Pl.emb v) (homOhcBase F).pt := by
    have h2 := (homOhcComponent Pl v h).2
    rw [det_fin_two, (hh v).1, zero_mul, sub_zero] at h2
    rw [hom_ohc_base_map]
    refine Subtype.ext ((hom_ohc_base_act _).trans ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [homOhcBase, hh v, h2, mul_comm]
  constructor
  · rw [MulOpposite.op_mul, MulAction.mul_smul]
    congr 1
    exact Subtype.ext (funext h1)
  · obtain ⟨c, hc, -, h3⟩ := hom_ohc_shift (homOhcLineBundle Pl) (homOhcBase F) h h1
    have h4 (v : I) : ((c v : (K v)ˣ) : K v) = (homOhcComponent Pl v h).1 0 0 := by
      have h5 : ((Pl.emb v ∘ ![1, 0]) ᵥ* (homOhcComponent Pl v h).1) 0 =
          (c v : K v) * Pl.emb v 1 := congrFun (congrArg HomOhcLine.vec (hc v)) 0
      simpa [vecMul, dotProduct, Fin.sum_univ_two] using h5.symm
    simp only [← h4]
    exact h3 g

/-- **Both coordinates vary, independently.** Over a number field there are a rational point z₀,
elements γ₁, γ₂ of SL₂(F), and a real number H > 0, such that (u, a) takes the values (0, 0),
(H, −H) and (H, 0) at 1, γ₁ and γ₂. By `hom_ohc_quadric_match` these are the coordinates of the
heights of the rational points z₀, z₀·γ₁ and z₀·γ₂. So the heights of rational points are not
contained in a line of V. -/
theorem hom_ohc_quadric_values (F : Type*) [Field F] [NumberField F] :
    ∃ (γ₁ γ₂ : SpecialLinearGroup (Fin 2) F) (H : ℝ), 0 < H ∧
      let Pl := homOhcNumberField F
      let u := fun γ => homOhcQuadricBoundary Pl
        ((homOhcQuadricAdelic Pl).diag (homOhcBase F).pt <• homOhcRational Pl γ) ()
      let a := fun γ => homOhcQuadricCharacter Pl (fun _ : Unit => homOhcBase F) ()
        (homOhcRational Pl γ) ()
      (u 1 = 0 ∧ a 1 = 0) ∧ (u γ₁ = H ∧ a γ₁ = -H) ∧ (u γ₂ = H ∧ a γ₂ = 0) := by
  let Pl := homOhcNumberField F
  have hr (γ : SpecialLinearGroup (Fin 2) F) (i : Fin 2) : homOhcRow Pl (homOhcRational Pl γ) i =
      ∑ᶠ v, Real.log (max (Pl.abs v (Pl.emb v (γ.1 i 0))) (Pl.abs v (Pl.emb v (γ.1 i 1)))) := rfl
  have hp : 0 < homOhcTwo Pl := by
    obtain ⟨w⟩ : Nonempty (NumberField.InfinitePlace F) := inferInstance
    refine finsum_pos' (fun v => Real.log_nonneg (le_max_left _ _))
      ⟨.inl w, Real.log_pos (lt_max_of_lt_right (hom_ohc_abs_two F w))⟩ (hom_ohc_log_finite ?_)
    refine (hom_ohc_integral_rational Pl (fun _ _ => 2)).mono fun v h => ?_
    exact max_eq_left (h 0 0)
  refine ⟨⟨!![1, 2; 0, 1], by simp⟩, ⟨!![1, 0; 2, 1], by simp⟩, homOhcTwo Pl, hp, ?_⟩
  intro Pl' u a
  have hu (γ) : u γ = _ := (hom_ohc_quadric_rows Pl (homOhcRational Pl γ)).1
  have ha (γ) : a γ = _ := (hom_ohc_quadric_rows Pl (homOhcRational Pl γ)).2
  simp only [hu, ha, hr]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [homOhcTwo, max_comm]

end Quadric

end Manin
