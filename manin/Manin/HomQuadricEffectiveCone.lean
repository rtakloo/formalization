import Manin.HomQuadricOpenPicard
import Manin.HomQuadricActualAnticanonicalHeight
import Mathlib.Analysis.Convex.Cone.Closure
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Convex.Extreme

/-!
# Effective and nef classes on the split quadric

Work with the intrinsic Picard group of the scheme, over an arbitrary field.
For a twist, compare section coordinates on the overlaps inside the Laurent
ring. Opposite corners bound the support. Positive bidegrees have sections
whose nonvanishing opens are exactly the four affine charts. We take the nef
cone in the closure-of-the-ample-cone convention.
-/

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite Multiplicative TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra homQatGroup homQopGroup
universe u
local notation "I₄" => Fin 2 × Fin 2

section Sections
variable (k : Type u) [Field k]

abbrev HomQecField := FractionRing (HomQpgLaurent k)

/-- The actual transitions on the scheme opens of the twist of bidegree n. -/
def homQecGlue (n : ℤ × ℤ) : homQpiGlue k :=
  (MulEquiv.ofBijective _ (hom_qpi_bijective k (HomQecField k))).symm
    (homQpgTwistCocycle k (HomQecField k) (ofAdd n))

theorem hom_qec_glue (n : ℤ × ℤ) :
    homQpiToCocycle k (HomQecField k) (homQecGlue k n) =
      homQpgTwistCocycle k _ (ofAdd n) :=
  (MulEquiv.ofBijective _ (hom_qpi_bijective k (HomQecField k))).apply_symm_apply _

abbrev homQecTwist (n : ℤ × ℤ) := homQgpRealize k (homQecGlue k n)
abbrev homQecFrame (n : ℤ × ℤ) := homQgpLocal (homQgpCycle k (homQecGlue k n))
abbrev homQecClass (n : ℤ × ℤ) := homQatBundle k (homQecGlue k n)

theorem hom_qec_degree (n : ℤ × ℤ) :
    homQatDegree k (homQecClass k n) = ofAdd n := by
  change homQpiDegree k (HomQecField k) (homQgpEquiv k (homQgpBundle k (homQecGlue k n))) = _
  rw [hom_qgp_bundle, homQpiDegree, MulEquiv.trans_apply, hom_qpi_compare,
    hom_qec_glue, hom_qpg_bidegree_twist]

def homQecPoly (i : I₄) : HomQgpR (homQgpOpen k i) ≃+* homQpgChart k i :=
  (homQgpA k i).trans (homQpiCoord k i)

theorem hom_qec_value (i : I₄) (s : HomQgpR (homQgpOpen k i)) :
    homQpiValue k (HomQecField k) (homQpgChart k i) (homQgpA k i s) =
      homQpgIncl k (HomQecField k) (homQecPoly k i s) := by
  rw [← hom_qpi_eval, homQecPoly, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]

/-- An equality in the Laurent ring detects precisely the gluing condition
on the scheme overlap, in both directions. -/
theorem hom_qec_overlap (n : ℤ × ℤ) (i j : I₄)
    (s : HomQgpR (homQgpOpen k i)) (t : HomQgpR (homQgpOpen k j)) :
    homQgpRes (show homQgpOpen k i ⊓ homQgpOpen k j ≤ _ from inf_le_left) s =
      (homQgpCycle k (homQecGlue k n)).g i j _ inf_le_left inf_le_right *
      homQgpRes inf_le_right t ↔
    (homQecPoly k i s).val =
      AddMonoidAlgebra.single (homQpgShift n i j) 1 * (homQecPoly k j t).val := by
  have h : homQpiValue k (HomQecField k) (homQpgOverlap k i j)
      ((homQecGlue k n).1 i j) =
      homQpgIncl k (HomQecField k) (AddMonoidAlgebra.single (homQpgShift n i j) 1) := by
    change (homQpiUnit k (HomQecField k) _ ((homQecGlue k n).1 i j)).val = _
    rw [← hom_qpi_cocycle, hom_qec_glue]
    rfl
  rw [← (homQgpE k i j).injective.eq_iff, map_mul, hom_qgp_coeff, homQgpE,
    hom_qgp_pull_res (homQpsChart k i) rfl (homQgpPair k i j) (hom_qgp_pair k i j)
      (homQscRes le_sup_left) rfl,
    hom_qgp_pull_res (homQpsChart k j) rfl (homQgpPair k i j) (hom_qgp_pair k i j)
      (homQscRes le_sup_right) (hom_qps_pair k i j).symm]
  rw [← (hom_qpi_injective k (HomQecField k) (homQpgOverlap k i j)).eq_iff, map_mul,
    hom_qpi_restrict, hom_qpi_restrict, h, hom_qec_value, hom_qec_value, ← map_mul,
    (hom_qpg_incl_injective k _).eq_iff]

/-- Normalized coordinates of p_{j₁}^a q_{j₂}^b on the ith chart. -/
def homQecMonomial (a b : ℕ) (i j : I₄) : homQpgChart k i :=
  homQscDen k i (j.1,i.2) ^ a * homQscDen k i (i.1,j.2) ^ b

theorem hom_qec_monomial (a b : ℕ) (i j : I₄) :
    (homQecMonomial k a b i j).val =
      AddMonoidAlgebra.single (homQpgShift (a,b) i j) 1 := by
  rw [homQecMonomial, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_pow,
    hom_qsc_den, hom_qsc_den, hom_qpg_mono_val, hom_qpg_mono_val,
    AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single]
  simp [homQpgShift, homQpgVec, Prod.mk_sub_mk]

def homQecLocal (a b : ℕ) (i j : I₄) : HomQgpR (homQgpOpen k i) :=
  (homQecPoly k i).symm (homQecMonomial k a b i j)

theorem hom_qec_local (a b : ℕ) (i j l : I₄) (V : (homQpsX k).Opens)
    (hi : V ≤ homQgpOpen k i) (hj : V ≤ homQgpOpen k j) :
    homQgpRes hi (homQecLocal k a b i l) =
    (homQgpCycle k (homQecGlue k (a,b))).g i j V hi hj * homQgpRes hj (homQecLocal k a b j l) := by
  have h := (hom_qec_overlap k (a,b) i j (homQecLocal k a b i l)
    (homQecLocal k a b j l)).mpr (by
      simp only [homQecLocal, RingEquiv.apply_symm_apply, hom_qec_monomial,
        AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1
      ext <;> simp only [homQpgShift, Prod.fst_add, Prod.snd_add] <;> ring)
  have e := congrArg (homQgpRes (le_inf hi hj)) h
  simp only [map_mul, hom_qgp_trans, HomQgpCycle.res] at e
  exact e

/-- Specialize to (1,0) and (0,1) for the two pairs of ruling sections. -/
def homQecSection (a b : ℕ) (j : I₄) :
    (homQecTwist k (a,b)).val.obj (op ⊤) :=
  ⟨fun i => homQgpRes inf_le_right (homQecLocal k a b i j), by
    intro i l V _ hi hl
    rw [hom_qgp_trans, hom_qgp_trans]
    exact hom_qec_local k a b i l j V hi hl⟩

theorem hom_qec_coord (a b : ℕ) (i j : I₄) :
    (homQecFrame k (a,b)).coord i _ le_rfl
      (homQgpMap _ le_top (homQecSection k a b j)) = homQecLocal k a b i j := by
  change homQgpRes (le_inf le_rfl le_rfl) (homQgpRes (inf_le_inf_right _ le_top)
    (homQgpRes inf_le_right (homQecLocal k a b i j))) = _
  rw [hom_qgp_trans, hom_qgp_trans, hom_qgp_refl]

theorem hom_qec_generator (a b : ℕ) (i : I₄) :
    (homQecFrame k (a,b)).coord i _ le_rfl
      (homQgpMap _ le_top (homQecSection k a b i)) = 1 := by
  rw [hom_qec_coord]
  simp [homQecLocal, homQecMonomial, homQscDen]


theorem hom_qec_nonzero (a b : ℕ) (i : I₄) : homQecSection k a b i ≠ 0 := by
  intro h
  have e := hom_qec_generator k a b i
  rw [h, homQgpMap, map_zero, map_zero] at e
  letI := hom_qap_chart_domain k i
  exact zero_ne_one e

/-- Compare the two extreme charts 00 and 11. Every surviving exponent
belongs to the closed rectangle with corners (0,0) and n. -/
theorem hom_qec_bounds (n : ℤ × ℤ) (f : homQpgChart k (0,0)) (g : homQpgChart k (1,1))
    (h : f.val = AddMonoidAlgebra.single n 1 * g.val) (m : ℤ × ℤ) (hm : m ∈ f.val.support) :
    0 ≤ m.1 ∧ m.1 ≤ n.1 ∧ 0 ≤ m.2 ∧ m.2 ≤ n.2 := by
  have side (i : I₄) (p : HomQpgLaurent k) (hp : p ∈ homQpgChart k i) :
      p ∈ homQpgCone k i i := by rwa [← hom_qpg_overlap_eq, hom_qpg_overlap_self]
  have hf := side _ _ f.property
  have hg := side _ _ g.property
  have hz : -n + m ∈ g.val.support := by
    rw [Finsupp.mem_support_iff, h, AddMonoidAlgebra.single_mul_apply, one_mul] at hm
    exact Finsupp.mem_support_iff.mpr hm
  have a := hf m hm
  have b := hg _ hz
  have b₁ : -n.1 + m.1 ≤ 0 := b.1.2 rfl rfl
  have b₂ : -n.2 + m.2 ≤ 0 := b.2.2 rfl rfl
  exact ⟨a.1.1 rfl rfl, by omega, a.2.1 rfl rfl, by omega⟩

theorem hom_qec_necessary (n : ℤ × ℤ) (s : (homQecTwist k n).val.obj (op ⊤)) (hs : s ≠ 0) :
    0 ≤ n.1 ∧ 0 ≤ n.2 := by
  let t : homQgpSections (homQgpCycle k (homQecGlue k n)) ⊤ := s
  let c (i : I₄) := homQgpRes (le_inf le_top (le_refl (homQgpOpen k i))) (t.1 i)
  let f (i : I₄) := homQecPoly k i (c i)
  have h (i j : I₄) :
      (f i).val = AddMonoidAlgebra.single (homQpgShift n i j) 1 * (f j).val := by
    apply (hom_qec_overlap k n i j (c i) (c j)).mp
    simp only [c, hom_qgp_trans]
    exact t.2 i j _ le_top inf_le_left inf_le_right
  have hz : (f (0,0)).val ≠ 0 := by
    intro e
    apply hs
    refine Subtype.ext (funext fun i => ?_)
    have hi : f i = 0 := Subtype.ext (by rw [h i (0,0), e, mul_zero]; rfl)
    have hc : c i = 0 := (homQecPoly k i).injective (hi.trans (map_zero _).symm)
    have he := congrArg (homQgpRes (show ⊤ ⊓ homQgpOpen k i ≤ _ from inf_le_right)) hc
    simp only [c, hom_qgp_trans, hom_qgp_refl, map_zero] at he
    exact he
  obtain ⟨m,hm⟩ := Finsupp.support_nonempty_iff.mpr hz
  have e : homQpgShift n (0,0) (1,1) = n := by simp [homQpgShift, homQpgVec]
  obtain ⟨a,b,c',d⟩ := hom_qec_bounds k n _ _ (e ▸ h (0,0) (1,1)) m hm
  exact ⟨a.trans b,c'.trans d⟩


/-- The nonzero-section criterion for an arbitrary locally free line on X. -/
theorem hom_qec_sections {M : (homQpsX k).Modules} (h : HomQgpRankOne M) :
    (∃ s : M.val.obj (op ⊤), s ≠ 0) ↔
      0 ≤ (homQatDegree k (homQatClass k h)).toAdd.1 ∧
      0 ≤ (homQatDegree k (homQatClass k h)).toAdd.2 := by
  let n := (homQatDegree k (homQatClass k h)).toAdd
  have he : homQatClass k h = homQecClass k n :=
    (homQatDegree k).injective (hom_qec_degree k n).symm
  obtain ⟨e⟩ : Nonempty (M ≅ homQecTwist k n) := Quotient.exact he
  let f := homQgpOn ⊤ e
  refine ⟨fun ⟨s,hs⟩ => hom_qec_necessary k n (f s) (f.map_ne_zero_iff.mpr hs), ?_⟩
  rintro ⟨ha,hb⟩
  have hex (m : ℤ × ℤ) (a : 0 ≤ m.1) (b : 0 ≤ m.2) :
      ∃ s : (homQecTwist k m).val.obj (op ⊤), s ≠ 0 := by
    rw [← show ((m.1.toNat : ℤ),(m.2.toNat : ℤ)) = m by
      rw [Int.toNat_of_nonneg a, Int.toNat_of_nonneg b]]
    exact ⟨_,hom_qec_nonzero k _ _ (0,0)⟩
  obtain ⟨s,hs⟩ := hex n ha hb
  exact ⟨f.symm s, f.symm.map_ne_zero_iff.mpr hs⟩

def HomQecEffective (x : HomQgpIntrinsic k) : Prop :=
  ∃ (M : (homQpsX k).Modules) (h : HomQgpRankOne M), homQatClass k h = x ∧
    ∃ s : M.val.obj (op ⊤), s ≠ 0

theorem hom_qec_effective (x : HomQgpIntrinsic k) :
    HomQecEffective k x ↔ 0 ≤ (homQatDegree k x).toAdd.1 ∧ 0 ≤ (homQatDegree k x).toAdd.2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨M,h,rfl,s⟩
    exact (hom_qec_sections k h).mp s
  · intro h
    let n := (homQatDegree k x).toAdd
    have e : homQecClass k n = x := (homQatDegree k).injective (hom_qec_degree k n)
    refine ⟨_,hom_qgp_rank (hom_qgp_cover k) (homQecFrame k n),e,?_⟩
    rw [hom_qec_sections]
    change 0 ≤ (homQatDegree k (homQecClass k n)).toAdd.1 ∧
      0 ≤ (homQatDegree k (homQecClass k n)).toAdd.2
    rwa [e]

end Sections


section Ample
variable (k : Type u) [Field k]

/-- Nonvanishing locus of a section, computed in local frames by the
invertibility of its coordinate in the local ring. -/
def homQecOpen {M : (homQpsX k).Modules} (f : HomQgpFrame (homQgpOpen k) M)
    (s : M.val.obj (op ⊤)) : (homQpsX k).Opens :=
  ⨆ i, (homQpsX k).basicOpen (f.coord i _ le_rfl (homQgpMap M le_top s))

/-- Ampleness by an affine cover of nonvanishing loci of sections of
positive tensor powers. Frames exist on these charts by the affine theorem. -/
def HomQecAmple (x : HomQgpIntrinsic k) : Prop :=
  ∀ p : homQpsX k, ∃ (m : ℕ) (_ : 0 < m) (M : (homQpsX k).Modules)
    (f : HomQgpFrame (homQgpOpen k) M) (s : M.val.obj (op ⊤)),
    homQatClass k (hom_qgp_rank (hom_qgp_cover k) f) = x ^ m ∧
    p ∈ homQecOpen k f s ∧ IsAffineOpen (homQecOpen k f s)

theorem hom_qec_ample_nonneg (x : HomQgpIntrinsic k) (hx : HomQecAmple k x) :
    0 ≤ (homQatDegree k x).toAdd.1 ∧ 0 ≤ (homQatDegree k x).toAdd.2 := by
  obtain ⟨p⟩ := (hom_qon_integral k).nonempty
  obtain ⟨m,hm,M,f,s,he,hp,_⟩ := hx p
  have hn : s ≠ 0 := by
    intro h
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hp
    rw [h, homQgpMap, map_zero, map_zero, Scheme.basicOpen_zero] at hi
    exact hi
  have e := (hom_qec_sections k (hom_qgp_rank (hom_qgp_cover k) f)).mp ⟨s,hn⟩
  rw [he, map_pow, toAdd_pow] at e
  simp only [Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul] at e
  exact ⟨nonneg_of_mul_nonneg_right e.1 (Int.ofNat_pos.mpr hm),
    nonneg_of_mul_nonneg_right e.2 (Int.ofNat_pos.mpr hm)⟩

theorem hom_qec_preimage (i : I₄) (s : HomQgpR (homQgpOpen k i)) :
    homQpsChart k i ⁻¹ᵁ (homQpsX k).basicOpen s =
      PrimeSpectrum.basicOpen (homQecPoly k i s) := by
  rw [← basicOpen_eq_of_affine (R := .of (homQpgChart k i))]
  change _ = (homQpsA k i).basicOpen ((homQpiCoord k i).symm
    (homQpiCoord k i (homQgpA k i s)))
  rw [RingEquiv.symm_apply_apply]
  exact ((Scheme.basicOpen_appLE (homQpsChart k i) ⊤ (homQgpOpen k i)
    (hom_qgp_pre _ rfl) s).trans (top_inf_eq _)).symm

theorem hom_qec_denom (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (i j : I₄) :
    PrimeSpectrum.basicOpen (homQecMonomial k a b i j) =
      PrimeSpectrum.basicOpen (homQscDen k i j) := by
  rw [homQecMonomial, PrimeSpectrum.basicOpen_mul, PrimeSpectrum.basicOpen_pow _ _ ha,
    PrimeSpectrum.basicOpen_pow _ _ hb]
  simp only [homQscDen, PrimeSpectrum.basicOpen_mul, if_true,
    PrimeSpectrum.basicOpen_one, inf_top_eq, top_inf_eq]

theorem hom_qec_image {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    [IsOpenImmersion f] [IsOpenImmersion (g ≫ f)] {U V : X.Opens}
    (hU : U ≤ f.opensRange) (hV : (g ≫ f).opensRange ≤ V)
    (he : (f ⁻¹ᵁ U).1 = Set.range g.base) : U ≤ V := by
  intro x hx
  obtain ⟨p,rfl⟩ := hU hx
  have h : p ∈ (f ⁻¹ᵁ U).1 := hx
  rw [he] at h
  obtain ⟨y,rfl⟩ := h
  exact hV ⟨y,rfl⟩

theorem hom_qec_chart_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (i j : I₄) :
    (homQpsX k).basicOpen (homQecLocal k a b i j) ≤ homQgpOpen k j := by
  let g := homQscRes (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left)
  haveI : IsOpenImmersion (g ≫ homQpsChart k i) := homQgpPairOpen k i j
  refine hom_qec_image (homQpsChart k i) g ((homQpsX k).basicOpen_le _)
    ((hom_qgp_pair k i j).le.trans inf_le_right) ?_
  have he : homQecPoly k i (homQecLocal k a b i j) = homQecMonomial k a b i j :=
    (homQecPoly k i).apply_symm_apply _
  have e := (hom_qec_preimage k i (homQecLocal k a b i j)).trans
    ((congrArg PrimeSpectrum.basicOpen he).trans (hom_qec_denom k a b ha hb i j))
  exact (congrArg Opens.carrier e).trans (hom_qps_pair_range k i j).symm

/-- For positive bidegrees, a corner monomial cuts out precisely one chart
as its nonvanishing locus. In particular that locus is affine. -/
theorem hom_qec_open (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (j : I₄) :
    homQecOpen k (homQecFrame k (a,b)) (homQecSection k a b j) = homQgpOpen k j := by
  unfold homQecOpen
  apply le_antisymm
  · refine iSup_le fun i => ?_
    exact (congrArg (fun s : HomQgpR (homQgpOpen k i) => (homQpsX k).basicOpen s)
      (hom_qec_coord k a b i j)).le.trans (hom_qec_chart_le k a b ha hb i j)
  · refine le_iSup_of_le j ?_
    exact ((congrArg (fun s : HomQgpR (homQgpOpen k j) => (homQpsX k).basicOpen s)
      (hom_qec_generator k a b j)).trans ((homQpsX k).basicOpen_one)).symm.le

theorem hom_qec_ample (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    HomQecAmple k (homQecClass k (a,b)) := by
  intro p
  obtain ⟨j,hj⟩ := hom_qps_cover k p
  refine ⟨1,one_pos,_,homQecFrame k (a,b),homQecSection k a b j,(pow_one _).symm,?_⟩
  rw [hom_qec_open k a b ha hb]
  exact ⟨hj,isAffineOpen_opensRange (homQpsChart k j)⟩

end Ample


section Canonical
variable (k : Type u) [Field k]

/-- The determinant of the relative differential sheaf. -/
def homQecK : HomQgpIntrinsic k :=
  homQatClass k (M := homQicOmega k) (hom_qgp_rank (hom_qgp_cover k)
    ⟨(homQicOmegaFrame k).coord, (homQicOmegaFrame k).natural⟩)

/-- Its actual dual. -/
def homQecAnti : HomQgpIntrinsic k :=
  homQatClass k (M := homQicAnti k) (hom_qgp_rank (hom_qgp_cover k)
    ⟨(homQicAntiFrame k).coord, (homQicAntiFrame k).natural⟩)

def homQecPower (n : ℕ) : HomQgpIntrinsic k :=
  homQatClass k (hom_qgp_rank (hom_qgp_cover k) (homQdiGpPower k n))

def homQecDual (n : ℕ) : HomQgpIntrinsic k :=
  homQatClass k (hom_qgp_rank (hom_qgp_cover k) (homQdiGpDual k n))

theorem hom_qec_inverse (n : ℕ) : homQecPower k n = (homQecDual k n)⁻¹ := by
  obtain ⟨_,h⟩ := hom_qat_mul k (hom_qgp_rank (hom_qgp_cover k) (homQdiGpDual k n))
    (hom_qgp_rank (hom_qgp_cover k) (homQdiGpPower k n)) _ (hom_qdi_inverse k n)
  have e : homQecDual k n * homQecPower k n = 1 := h.symm.trans (hom_qat_one k)
  exact eq_inv_of_mul_eq_one_right e

theorem hom_qec_square : homQecPower k 2 = (homQodDiagonal k ^ 2)⁻¹ := by
  obtain ⟨_,h⟩ := hom_qat_mul k (hom_qgp_rank (hom_qgp_cover k) (homQdiGpPower k 1))
    (hom_qgp_rank (hom_qgp_cover k) (homQdiGpPower k 1)) _ (hom_qdi_tensor k 1 1)
  change homQecPower k 2 = homQecPower k 1 * homQecPower k 1 at h
  rw [h, hom_qec_inverse, ← pow_two, inv_pow]
  rfl

/-- Change signs on the determinant frames just as for their duals. -/
def homQecOmegaIso : homQicOmega k ≅ homQdiPower k 2 :=
  homQidIso (c := homQgcTwist (homQgcDual (homQgcDiv k 2))) (homQicOmegaFrame k)
    (by
      intro i j W hi hj s
      rw [hom_qic_omega_matches k i j W hi hj s]
      change homQgcE W i * homQgcE W j * _ * _ = homQgcE W j * homQgcE W i * _ * _
      rw [mul_comm (homQgcE W i)]
      rfl) (hom_qgc_cover k) ≪≫
    homQgcIso (homQgcDual (homQgcDiv k 2)) ≪≫ (homQdiPowerIso k 2).symm

theorem hom_qec_canonical :
    homQecK k = (homQodDiagonal k ^ 2)⁻¹ ∧ homQecAnti k = homQodDiagonal k ^ 2 := by
  have hc : homQecK k = homQecPower k 2 := Quotient.sound
    (show Nonempty (homQicOmega k ≅ homQdiPower k 2) from ⟨homQecOmegaIso k⟩)
  have ha : homQecAnti k = homQecDual k 2 := Quotient.sound
    (show Nonempty (homQicAnti k ≅ homQdiDual k 2) from
      ⟨homQahIso k⟩)
  have e := hom_qec_square k
  rw [hom_qec_inverse] at e
  exact ⟨hc.trans (hom_qec_square k),ha.trans (inv_injective e)⟩

theorem hom_qec_degrees :
    homQatDegree k (homQodDiagonal k) = ofAdd (1,1) ∧
    homQatDegree k (homQecK k) = ofAdd (-2,-2) ∧
    homQatDegree k (homQecAnti k) = ofAdd (2,2) := by
  rw [(hom_qec_canonical k).1, (hom_qec_canonical k).2, map_inv, map_pow, hom_qod_degree]
  exact ⟨rfl,rfl,rfl⟩

theorem hom_qec_boundary :
    homQopRestriction k (homQodDiagonal k) = 1 ∧ homQopRestriction k (homQecAnti k) = 1 := by
  constructor <;> apply (homQopDegree k).injective <;>
    rw [hom_qop_restrict, map_one] <;>
    simp [(hom_qec_degrees k).1, (hom_qec_degrees k).2.2]

end Canonical


section Cones
open Filter
open scoped Topology

/-- Closed conical hull, as an intersection of closed convex cones containing zero. -/
def homQecHull (s : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | ∀ C : PointedCone ℝ (ℝ × ℝ), IsClosed (C : Set (ℝ × ℝ)) → s ⊆ C → p ∈ C}

def homQecQuadrant : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2}

theorem hom_qec_hull (s : Set (ℝ × ℝ)) (hs : s ⊆ homQecQuadrant)
    (hp : ∀ a b : ℕ, 0 < a → 0 < b → ((a : ℝ),(b : ℝ)) ∈ s) :
    homQecHull s = homQecQuadrant := by
  apply Set.Subset.antisymm
  · intro p h
    let C : PointedCone ℝ (ℝ × ℝ) :=
      { carrier := homQecQuadrant
        zero_mem' := ⟨le_rfl,le_rfl⟩
        add_mem' := fun hx hy => ⟨add_nonneg hx.1 hy.1,add_nonneg hx.2 hy.2⟩
        smul_mem' := fun a p hp => ⟨mul_nonneg a.2 hp.1,mul_nonneg a.2 hp.2⟩ }
    exact h C ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd)) hs
  · rintro ⟨x,y⟩ ⟨hx,hy⟩ C hC h
    have scale {p : ℝ × ℝ} (a : ℝ) (ha : 0 ≤ a) (h : p ∈ C) : a • p ∈ C :=
      C.smul_mem ⟨a,ha⟩ h
    have ue : ((1,0) : ℝ × ℝ) ∈ C := by
      apply hC.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat)
      refine Eventually.of_forall fun n => ?_
      have e := scale (1 / ((n : ℝ) + 1)) (by positivity)
        (h (hp (n+1) 1 (Nat.succ_pos _) one_pos))
      simpa [Prod.smul_mk, inv_mul_cancel₀ (show (n : ℝ) + 1 ≠ 0 by positivity)] using e
    have ve : ((0,1) : ℝ × ℝ) ∈ C := by
      apply hC.mem_of_tendsto (tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds
        tendsto_const_nhds)
      refine Eventually.of_forall fun n => ?_
      have e := scale (1 / ((n : ℝ) + 1)) (by positivity)
        (h (hp 1 (n+1) one_pos (Nat.succ_pos _)))
      simpa [Prod.smul_mk, inv_mul_cancel₀ (show (n : ℝ) + 1 ≠ 0 by positivity)] using e
    simpa [Prod.smul_mk, Prod.mk_add_mk] using C.add_mem (scale x hx ue) (scale y hy ve)

variable (k : Type u) [Field k]

/-- Real coordinates in the integral ruling basis of the intrinsic Picard group. -/
def homQecReal (x : HomQgpIntrinsic k) : ℝ × ℝ :=
  ((homQatDegree k x).toAdd.1,(homQatDegree k x).toAdd.2)

def homQecEff : Set (ℝ × ℝ) := homQecHull (homQecReal k '' {x | HomQecEffective k x})
def homQecNef : Set (ℝ × ℝ) := homQecHull (homQecReal k '' {x | HomQecAmple k x})

theorem hom_qec_real (n : ℤ × ℤ) : homQecReal k (homQecClass k n) = ((n.1 : ℝ),(n.2 : ℝ)) := by
  simp [homQecReal, hom_qec_degree]

theorem hom_qec_eff : homQecEff k = homQecQuadrant := by
  apply hom_qec_hull
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,b⟩ := (hom_qec_effective k x).mp hx
    exact ⟨Int.cast_nonneg.mpr a,Int.cast_nonneg.mpr b⟩
  · intro a b _ _
    refine ⟨homQecClass k (a,b), (hom_qec_effective k _).mpr ?_, ?_⟩
    · simp [hom_qec_degree]
    · simp [hom_qec_real]

theorem hom_qec_nef : homQecNef k = homQecQuadrant := by
  apply hom_qec_hull
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,b⟩ := hom_qec_ample_nonneg k x hx
    exact ⟨Int.cast_nonneg.mpr a,Int.cast_nonneg.mpr b⟩
  · intro a b ha hb
    exact ⟨_,hom_qec_ample k a b ha hb,by simp [hom_qec_real]⟩

end Cones


section Invariants
variable (k : Type u) [Field k]

theorem hom_qec_classes :
    homQecReal k (homQodDiagonal k) = (1,1) ∧ homQecReal k (homQecK k) = (-2,-2) ∧
    homQecReal k (homQecAnti k) = (2,2) := by
  obtain ⟨d,c,a⟩ := hom_qec_degrees k
  norm_num [homQecReal,d,c,a]

theorem hom_qec_positive :
    homQecReal k (homQecAnti k) ∈ interior (homQecEff k) ∧
    homQecReal k (homQecAnti k) ∈ homQecNef k := by
  rw [(hom_qec_classes k).2.2,hom_qec_eff,hom_qec_nef]
  let s : Set (ℝ × ℝ) := {x | 0 < x.1} ∩ {x | 0 < x.2}
  have ho : IsOpen s := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const continuous_snd)
  have hs : s ⊆ homQecQuadrant := fun _ h => ⟨h.1.le,h.2.le⟩
  have h : ((2,2) : ℝ × ℝ) ∈ s := ⟨show (0 : ℝ) < 2 by norm_num, show (0 : ℝ) < 2 by norm_num⟩
  exact ⟨mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ho.mem_nhds h) hs),hs h⟩

/-- A functional in the dual ruling basis. -/
def homQecPair (x t : ℝ × ℝ) : ℝ := x.1 * t.1 + x.2 * t.2

def homQecPolar : Set (ℝ × ℝ) := {t | ∀ x ∈ homQecEff k, 0 ≤ homQecPair x t}

theorem hom_qec_polar : homQecPolar k = homQecQuadrant := by
  unfold homQecPolar
  rw [hom_qec_eff]
  ext t
  constructor
  · intro h
    exact ⟨by simpa [homQecPair] using h (1,0) ⟨zero_le_one,le_rfl⟩,
      by simpa [homQecPair] using h (0,1) ⟨le_rfl,zero_le_one⟩⟩
  · intro h x hx
    exact add_nonneg (mul_nonneg hx.1 h.1) (mul_nonneg hx.2 h.2)

def homQecAdj (r : ℝ) : ℝ × ℝ :=
  homQecReal k (homQecK k) + r • homQecReal k (homQecAnti k)

def homQecA : ℝ := sInf {r | homQecAdj k r ∈ homQecEff k}

/-- The face in §16 lies in the full dual cone. -/
def homQecFace : Set (ℝ × ℝ) :=
  {t ∈ homQecPolar k | homQecPair (homQecAdj k (homQecA k)) t = 0}

def homQecB : ℕ := Module.finrank ℝ (Submodule.span ℝ (homQecFace k))

theorem hom_qec_threshold (r : ℝ) : homQecAdj k r ∈ homQecEff k ↔ 1 ≤ r := by
  rw [homQecAdj, (hom_qec_classes k).2.1, (hom_qec_classes k).2.2,hom_qec_eff]
  change (0 ≤ -2 + r * 2 ∧ 0 ≤ -2 + r * 2) ↔ 1 ≤ r
  rw [and_self]
  constructor <;> intro h <;> linarith

theorem hom_qec_a : homQecA k = 1 := by
  apply IsLeast.csInf_eq
  exact ⟨(hom_qec_threshold k 1).mpr le_rfl,fun _ h => (hom_qec_threshold k _).mp h⟩

theorem hom_qec_adjoint : homQecAdj k (homQecA k) = 0 := by
  rw [hom_qec_a,homQecAdj,(hom_qec_classes k).2.1,(hom_qec_classes k).2.2,one_smul]
  ext <;> norm_num

theorem hom_qec_face : homQecFace k = homQecQuadrant := by
  simp [homQecFace, hom_qec_polar, hom_qec_adjoint, homQecPair]

theorem hom_qec_b : homQecB k = 2 := by
  have h : Submodule.span ℝ (homQecFace k) = ⊤ := by
    rw [hom_qec_face,eq_top_iff]
    rintro ⟨x,y⟩ _
    let S := Submodule.span ℝ homQecQuadrant
    have e : ((1,0) : ℝ × ℝ) ∈ S := Submodule.subset_span ⟨zero_le_one,le_rfl⟩
    have f : ((0,1) : ℝ × ℝ) ∈ S := Submodule.subset_span ⟨le_rfl,zero_le_one⟩
    simpa [Prod.smul_mk,Prod.mk_add_mk] using S.add_mem (S.smul_mem x e) (S.smul_mem y f)
  rw [homQecB,h,finrank_top,Module.finrank_prod,Module.finrank_self]

/-- The primal convention in §10. The origin is the smallest face containing
the adjoint class, and its linear span has codimension two. -/
theorem hom_qec_codimension :
    IsLeast {s : Set (ℝ × ℝ) | Convex ℝ s ∧ IsExtreme ℝ (homQecEff k) s ∧
      homQecAdj k (homQecA k) ∈ s} {0} ∧
    Module.finrank ℝ (ℝ × ℝ) - Module.finrank ℝ (Submodule.span ℝ ({0} : Set (ℝ × ℝ))) =
      homQecB k := by
  rw [hom_qec_adjoint,hom_qec_eff,hom_qec_b]
  refine ⟨⟨⟨convex_singleton _,⟨Set.singleton_subset_iff.mpr ⟨le_rfl,le_rfl⟩,?_⟩,
    Set.mem_singleton _⟩,fun _ h => Set.singleton_subset_iff.mpr h.2.2⟩,?_⟩
  · rintro x hx y hy z hz ⟨a,b,ha,hb,_,he⟩
    rw [Set.mem_singleton_iff] at hz
    have h := he.trans hz
    have zero (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hh : a*s + b*t = 0) :
        s = 0 ∧ t = 0 := by
      have hu := mul_nonneg ha.le hs
      have hv := mul_nonneg hb.le ht
      exact ⟨(mul_eq_zero.mp (by linarith : a*s = 0)).resolve_left ha.ne',
        (mul_eq_zero.mp (by linarith : b*t = 0)).resolve_left hb.ne'⟩
    obtain ⟨x₁,y₁⟩ := zero _ _ hx.1 hy.1 (congrArg Prod.fst h)
    obtain ⟨x₂,y₂⟩ := zero _ _ hx.2 hy.2 (congrArg Prod.snd h)
    exact ⟨Prod.ext x₁ x₂, Prod.ext y₁ y₂⟩
  · rw [Submodule.span_singleton_eq_bot.mpr rfl,finrank_bot,Module.finrank_prod,
      Module.finrank_self]

def homQecSlice : Set (ℝ × ℝ) :=
  {t ∈ homQecPolar k | homQecPair (homQecReal k (homQecAnti k)) t = 1}

theorem hom_qec_slice : homQecSlice k =
    {t : ℝ × ℝ | 0 ≤ t.1 ∧ 0 ≤ t.2 ∧ 2*t.1 + 2*t.2 = 1} := by
  ext t
  simp [homQecSlice,hom_qec_polar,homQecQuadrant,(hom_qec_classes k).2.2,homQecPair,and_assoc]

theorem hom_qec_compact : IsCompact (homQecSlice k) := by
  rw [hom_qec_slice]
  have e : {t : ℝ × ℝ | 0 ≤ t.1 ∧ 0 ≤ t.2 ∧ 2*t.1 + 2*t.2 = 1} =
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∩ {t : ℝ × ℝ | 2*t.1 + 2*t.2 = 1} := by
    ext t
    simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_prod,Set.mem_Icc]
    constructor
    · rintro ⟨a,b,c⟩
      exact ⟨⟨⟨a,by linarith⟩,⟨b,by linarith⟩⟩,c⟩
    · exact fun h => ⟨h.1.1.1,h.1.2.1,h.2⟩
  rw [e]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_eq (by fun_prop) continuous_const)

/-- The entire normalized segment maximizes the anticanonical functional. -/
theorem hom_qec_maximum :
    IsGreatest (homQecPair (homQecReal k (homQecAnti k)) '' homQecSlice k) (homQecA k) ∧
    {t ∈ homQecSlice k | homQecPair (homQecReal k (homQecAnti k)) t = homQecA k} =
      homQecSlice k := by
  rw [hom_qec_a]
  have he : ((1/2,0) : ℝ × ℝ) ∈ homQecSlice k := by rw [hom_qec_slice]; norm_num
  refine ⟨⟨⟨_,he,he.2⟩,?_⟩,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact ht.2.le
  · exact Set.Subset.antisymm (fun _ h => h.1) (fun _ h => ⟨h,h.2⟩)

end Invariants
end
end Manin
