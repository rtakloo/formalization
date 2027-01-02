import Manin.HomQuadricSchemeOrbit
import Manin.HomQuadricGlobalAction
import Manin.HomQuadricGaloisPicard
import Manin.HomQuadricOpenPicard

/-!
# The split stabilizer and its associated sheaves

We use the convention [(T(t)s,z)] = [(s,t^m z)] for the left torus action.
First normalize the first row of the four local sections of the orbit map.
Then the gluing coefficient and the right translation coefficient are both
obtained by evaluating a character on a first-row entry. The formulas also
extend to the compactification in the first ruling.
-/

namespace Manin
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Matrix
open scoped RightActions
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
local notation "I₄" => Fin 2 × Fin 2
local notation "SL" => SpecialLinearGroup (Fin 2)

section Character
variable {k : Type u} [Field k] {T : Scheme.{u}} {i j l : I₄}
  {V W : T.Opens} {x y z : T ⟶ homQpsX k} {g h : SL Γ(T,⊤)}

/-- Unit multiplying the first normalized row when translating between charts. -/
def homQsbUnit (e : homQgaAct x g = y) (a : V ≤ homQgaOpen x i)
    (b : V ≤ homQgaOpen y j) : Γ(T,V)ˣ :=
  (hom_qga_row (hom_qga_chart e a b).1).2.unit

theorem hom_qsb_val (e : homQgaAct x g = y) (a : V ≤ homQgaOpen x i)
    (b : V ≤ homQgaOpen y j) :
    (homQsbUnit e a b).val = (homQgaU x a ᵥ* (homQgaMatrix g V).1) j.1 := rfl

theorem hom_qsb_one (a : V ≤ homQgaOpen x i) (b : V ≤ homQgaOpen x j) :
    (homQsbUnit (hom_qga_act_one x) a b).val = homQgaU x a j.1 := by
  rw [hom_qsb_val, homQgaMatrix, map_one, SpecialLinearGroup.coe_one, vecMul_one]

theorem hom_qsb_res (e : homQgaAct x g = y) (a : V ≤ homQgaOpen x i)
    (b : V ≤ homQgaOpen y j) (r : W ≤ V) :
    Units.map (homQgcRes r).toMonoidHom (homQsbUnit e a b) =
      homQsbUnit e (r.trans a) (r.trans b) := by
  have hg : SpecialLinearGroup.map (homQgcRes r) (homQgaMatrix g V) = homQgaMatrix g W :=
    SpecialLinearGroup.ext _ _ fun c d => hom_qgc_comp r le_top (g.1 c d)
  apply Units.ext
  change homQgcRes r (homQsbUnit e a b).val = _
  rw [hom_qsb_val, hom_qsb_val, homQgaU, homQgaU, ← hom_qah_row_map, hg,
    ← hom_qga_map_row, hom_qga_value]

theorem hom_qsb_mul (e : homQgaAct x g = y) (f : homQgaAct y h = z)
    (a : V ≤ homQgaOpen x i) (b : V ≤ homQgaOpen y j) (c : V ≤ homQgaOpen z l) :
    homQsbUnit f b c * homQsbUnit e a b = homQsbUnit (hom_qga_product e f) a c := by
  obtain ⟨v,hv⟩ := (hom_qga_chart e a b).1
  apply Units.ext
  rw [Units.val_mul, hom_qsb_val, hom_qsb_val, hom_qsb_val,
    show homQgaMatrix (g*h) V = homQgaMatrix g V * homQgaMatrix h V from map_mul _ _ _,
    SpecialLinearGroup.coe_mul, ← vecMul_vecMul, hv, vecMul_smul, Pi.smul_apply,
    smul_eq_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
  simp [homQgaU, homQdiRow]

variable (m : ℤ)

def homQsbCoeff (e : homQgaAct x g = y) (a : V ≤ homQgaOpen x i)
    (b : V ≤ homQgaOpen y j) : Γ(T,V) := (homQsbUnit e a b ^ m).val

theorem hom_qsb_coeff_res (e : homQgaAct x g = y) (a : V ≤ homQgaOpen x i)
    (b : V ≤ homQgaOpen y j) (r : W ≤ V) :
    homQgcRes r (homQsbCoeff m e a b) = homQsbCoeff m e (r.trans a) (r.trans b) := by
  change (Units.map (homQgcRes r).toMonoidHom (homQsbUnit e a b ^ m)).val = _
  rw [map_zpow,hom_qsb_res]
  rfl

theorem hom_qsb_coeff_mul (e : homQgaAct x g = y) (f : homQgaAct y h = z)
    (d : homQgaAct x (g*h) = z)
    (a : V ≤ homQgaOpen x i) (b : V ≤ homQgaOpen y j) (c : V ≤ homQgaOpen z l) :
    homQsbCoeff m f b c * homQsbCoeff m e a b = homQsbCoeff m d a c := by
  rw [homQsbCoeff, homQsbCoeff, ← Units.val_mul, ← mul_zpow, hom_qsb_mul]
  rfl

theorem hom_qsb_combine (e : homQgaAct x g = y) (f : homQgaAct y h = z)
    {p : SL Γ(T,⊤)} (d : homQgaAct x p = z) (hp : g*h = p)
    (a : V ≤ homQgaOpen x i) (b : V ≤ homQgaOpen y j) (c : V ≤ homQgaOpen z l) :
    homQsbCoeff m f b c * homQsbCoeff m e a b = homQsbCoeff m d a c := by
  subst p
  exact hom_qsb_coeff_mul m e f d a b c

def homQsbLaw (x : T ⟶ homQpsX k) : HomQgcLaw (homQgaOpen x) where
  t _ _ _ a b := homQsbCoeff m (hom_qga_act_one x) a b
  res r _ _ a b := hom_qsb_coeff_res m _ a b r
  self _ _ a := by
    have hu : homQsbUnit (hom_qga_act_one x) a a = 1 :=
      Units.ext ((hom_qsb_one a a).trans (by simp [homQgaU, homQdiRow]))
    rw [homQsbCoeff, hu, one_zpow, Units.val_one]
  tri _ _ _ _ a b c := hom_qsb_combine m _ _ _ (one_mul _) a b c

def homQsbMix (e : homQgaAct x g = y) : HomQgaMix (homQsbLaw m x) (homQsbLaw m y) where
  d _ _ _ a b := homQsbCoeff m e a b
  res r _ _ a b := hom_qsb_coeff_res m e a b r
  mix _ _ _ _ _ a a' b b' :=
    (hom_qsb_combine m (hom_qga_act_one x) e e (one_mul _) a a' b').trans
      (hom_qsb_combine m e (hom_qga_act_one y) e (mul_one _) a b b').symm

/-- The descended module sheaf, evaluated on any test scheme. -/
abbrev homQsbLine (x : T ⟶ homQpsX k) := homQgcSheaf (homQsbLaw m x)

def homQsbMap (e : homQgaAct x g = y) : homQsbLine m x ⟶ homQsbLine m y :=
  homQgaMap (homQsbMix m e) (hom_qga_cover x)

theorem hom_qsb_map_one (x : T ⟶ homQpsX k) :
    homQsbMap m (hom_qga_act_one x) = 𝟙 (homQsbLine m x) :=
  hom_qga_map_id _ _ (HomQgcLaw.self (homQsbLaw m x))

theorem hom_qsb_map_mul (e : homQgaAct x g = y) (f : homQgaAct y h = z) :
    homQsbMap m e ≫ homQsbMap m f = homQsbMap m (hom_qga_product e f) :=
  hom_qga_map_comp _ _ _ _ _ (hom_qga_cover z)
    (fun _ _ _ _ a b c => hom_qsb_coeff_mul m e f _ a b c)

def homQsbIso (e : homQgaAct x g = y) : homQsbLine m x ≅ homQsbLine m y where
  hom := homQsbMap m e
  inv := homQsbMap m (hom_qga_inverse e)
  hom_inv_id := by
    rw [hom_qsb_map_mul]
    convert hom_qsb_map_one m x using 2
    exact mul_inv_cancel _
  inv_hom_id := by
    rw [hom_qsb_map_mul]
    convert hom_qsb_map_one m y using 2
    exact inv_mul_cancel _

theorem hom_qsb_map (e : homQgaAct x g = y) (a : V ≤ homQgaOpen x i)
    (b : V ≤ homQgaOpen y j) (s : HomQgcSec (homQsbLaw m x) V) :
    homQgcLocal (homQsbLaw m y) b ((homQsbMap m e).val.app (op V) s) =
      homQsbCoeff m e a b * homQgcLocal (homQsbLaw m x) a s :=
  hom_qga_map (homQsbMix m e) _ a b s

end Character

section Torsor
variable {k : Type u} [Field k] {T : Scheme.{u}} {i j : I₄} {V : T.Opens}
  {x y : T ⟶ homQpsX k} {g : SL Γ(T,⊤)}

theorem hom_qsb_open (k : Type u) [Field k] : homQopU k = homQsoU k := rfl

/-- On a test scheme the local determinant is invertible precisely where
needed for normalization. This implication uses only the open condition. -/
theorem hom_qsb_det (a : V ≤ homQgaOpen x i) (p : V ≤ x ⁻¹ᵁ homQopU k) :
    IsUnit (homQgaValue x a (homQscEq k i)) := by
  let U := (homQpsX k).basicOpen (homQdiF k i)
  have b : U ≤ homQgcOpen k i := (homQpsX k).basicOpen_le _
  have h : V ≤ x ⁻¹ᵁ U := by
    unfold U
    rw [← hom_qop_eq, ← hom_qop_basic]
    exact le_inf p a
  rw [← hom_qga_value_app h b a, ← hom_qgc_value_res le_rfl b]
  exact (x.appLE U V h).hom.isUnit_map
    ((homQpsX k).toRingedSpace.isUnit_res_basicOpen (homQdiF k i))

def homQsbDelta (a : V ≤ homQgaOpen x i) (p : V ≤ x ⁻¹ᵁ homQopU k) : Γ(T,V)ˣ :=
  (hom_qsb_det a p).unit

theorem hom_qsb_delta (a : V ≤ homQgaOpen x i) (p : V ≤ x ⁻¹ᵁ homQopU k) :
    (homQsbDelta a p).val = homQdiDet (homQgaU x a) (homQgaV x a) :=
  hom_qdi_det_eval _

/-- Normalize the first row, putting the reciprocal determinant in the second. -/
def homQsbLift (a : V ≤ homQgaOpen x i) (p : V ≤ x ⁻¹ᵁ homQopU k) : SL Γ(T,V) :=
  ⟨!![homQgaU x a 0, homQgaU x a 1;
      ((homQsbDelta a p)⁻¹).val * homQgaV x a 0, ((homQsbDelta a p)⁻¹).val * homQgaV x a 1], by
    rw [det_fin_two_of, mul_left_comm, mul_left_comm (homQgaU x a 1), ← mul_sub,
      ← homQdiDet, ← hom_qsb_delta a p, Units.inv_mul]⟩

theorem hom_qsb_rows (a : V ≤ homQgaOpen x i) (p : V ≤ x ⁻¹ᵁ homQopU k) :
    (homQsbLift a p).1 0 = homQgaU x a ∧
    (homQsbLift a p).1 1 = ((homQsbDelta a p)⁻¹).val • homQgaV x a := by
  constructor <;> funext c <;> fin_cases c <;> rfl

theorem hom_qsb_normal (a : V ≤ homQgaOpen x i) (p : V ≤ x ⁻¹ᵁ homQopU k) :
    (homQsbLift a p).1 0 i.1 = 1 ∧
    (homQsbLift a p).1 1 i.2 = ((homQsbDelta a p)⁻¹).val := by
  rw [(hom_qsb_rows a p).1, (hom_qsb_rows a p).2]
  simp [homQgaU, homQgaV, homQdiRow]

theorem hom_qsb_n (a : V ≤ homQgaOpen x i) (p : V ≤ x ⁻¹ᵁ homQopU k) :
    ((homQsbDelta a p)⁻¹).val = homQsoN (homQsoOrb (homQsbLift a p)) i.1 i.2 := by
  rw [hom_qso_n_orb, (hom_qsb_normal a p).1, (hom_qsb_normal a p).2, one_mul]

/-- The change of local section from the four sections used in #81. -/
theorem hom_qsb_lift (a : V ≤ homQgaOpen x i) (p : V ≤ x ⁻¹ᵁ homQopU k) :
    homQsoLift _ i _ (hom_qsb_n a p) =
      homQsoTorus _ (homQsbDelta a p)⁻¹ * homQsbLift a p := by
  let s := homQsoLift _ i _ (hom_qsb_n a p)
  obtain ⟨t,ht,-⟩ := (hom_qso_fiber s (homQsbLift a p)).mp (hom_qso_lift_orb _ _ _ _)
  have h : t = (homQsbDelta a p)⁻¹ := by
    apply Units.ext
    have he := (hom_qso_torus_mul t (homQsbLift a p) i.1).1
    rw [ht, (hom_qsb_normal a p).1, mul_one] at he
    rw [← he, hom_qsb_n a p]
    unfold s
    generalize i.1 = c
    fin_cases c <;> rfl
  exact ht.symm.trans (congrArg (fun u => homQsoTorus _ u * homQsbLift a p) h)

/-- The normalized lift projects by the actual scheme quotient to the chart
point having the given pair of coordinates. -/
theorem hom_qsb_proj (a : V ≤ homQgaOpen x i) (p : V ≤ x ⁻¹ᵁ homQopU k)
    (φ : k →+* Γ(T,V)) :
    homQsoSLPt φ (homQsbLift a p) ≫ homQsoProj k ≫ (homQsoU k).ι =
      homQsoXPt φ i (homQgaValue x a (homQscU k i)) (homQgaValue x a (homQscV k i)) := by
  obtain ⟨h₁,h₂⟩ := hom_qsb_normal a p
  rw [hom_qso_proj_point k φ _ i 1 _ h₁.symm h₂.symm, (hom_qsb_rows a p).1,
    (hom_qsb_rows a p).2, inv_one, Units.val_one, one_mul, inv_inv, Pi.smul_apply,
    smul_eq_mul, ← mul_assoc, Units.mul_inv, one_mul]
  have aux (c : Fin 2) (r : Γ(T,V)) : homQdiRow c r (1-c) = r := by
    fin_cases c <;> rfl
  rw [homQgaU, homQgaV, aux, aux]

theorem hom_qsb_second (e : homQgaAct x g = y) (a : V ≤ homQgaOpen x i)
    (b : V ≤ homQgaOpen y j) (p : V ≤ x ⁻¹ᵁ homQopU k) (q : V ≤ y ⁻¹ᵁ homQopU k) :
    ((homQsbDelta a p)⁻¹).val * (homQgaV x a ᵥ* (homQgaMatrix g V).1) j.2 =
      ((homQsbUnit e a b)⁻¹).val * ((homQsbDelta b q)⁻¹).val := by
  let v := (hom_qga_row (hom_qga_chart e a b).2).2.unit
  have h : homQsbDelta a p = homQsbUnit e a b * v * homQsbDelta b q := by
    apply Units.ext
    have he := hom_qga_equation (hom_qga_inverse e) b a
    rw [inv_inv] at he
    exact he
  change ((homQsbDelta a p)⁻¹).val * v.val = _
  rw [← Units.val_mul, ← Units.val_mul, h, _root_.mul_inv, _root_.mul_inv,
    mul_right_comm, inv_mul_cancel_right]

/-- A mixed chart formula for actual SL₂ matrices on any open of any
test scheme. Taking g = 1 gives the torsor descent cocycle. -/
theorem hom_qsb_translate (e : homQgaAct x g = y) (a : V ≤ homQgaOpen x i)
    (b : V ≤ homQgaOpen y j) (p : V ≤ x ⁻¹ᵁ homQopU k) (q : V ≤ y ⁻¹ᵁ homQopU k) :
    homQsbLift a p * homQgaMatrix g V = homQsoTorus _ (homQsbUnit e a b) * homQsbLift b q := by
  obtain ⟨r,s⟩ := hom_qga_chart e a b
  apply SpecialLinearGroup.ext
  intro c d
  fin_cases c
  · refine Eq.trans ?_ (hom_qso_torus_mul (homQsbUnit e a b) (homQsbLift b q) d).1.symm
    change ((homQsbLift a p).1 0 ᵥ* (homQgaMatrix g V).1) d = _
    rw [(hom_qsb_rows a p).1, (hom_qsb_rows b q).1]
    exact (hom_qga_row r).1 _
  · refine Eq.trans ?_ (hom_qso_torus_mul (homQsbUnit e a b) (homQsbLift b q) d).2.symm
    change ((homQsbLift a p).1 1 ᵥ* (homQgaMatrix g V).1) d = _
    rw [(hom_qsb_rows a p).2, (hom_qsb_rows b q).2, vecMul_smul,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, (hom_qga_row s).1,
      ← mul_assoc, hom_qsb_second e a b p q, mul_assoc]
    rfl

theorem hom_qsb_original (e : homQgaAct x g = y) (a : V ≤ homQgaOpen x i)
    (b : V ≤ homQgaOpen y j) (p : V ≤ x ⁻¹ᵁ homQopU k) (q : V ≤ y ⁻¹ᵁ homQopU k) :
    homQsoLift _ i _ (hom_qsb_n a p) * homQgaMatrix g V =
      homQsoTorus _ ((homQsbDelta a p)⁻¹ * homQsbUnit e a b * homQsbDelta b q) *
        homQsoLift _ j _ (hom_qsb_n b q) := by
  rw [hom_qsb_lift, hom_qsb_lift, mul_assoc, hom_qsb_translate e a b p q,
    ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul, mul_inv_cancel_right]

end Torsor

section Ruling
variable {k : Type u} [Field k] {i j : I₄}
  {A : (homQpsX k).Opens} {W : A.toScheme.Opens}

theorem hom_qsb_rank {T : Scheme.{u}} (m : ℤ) (x : T ⟶ homQpsX k) :
    HomQgpRankOne (homQsbLine m x) :=
  hom_qgp_rank (hom_qga_cover x)
    ⟨fun _ _ a => homQgcLocal _ a, fun _ _ _ a r s => (hom_qgc_local_res _ a r s).symm⟩

theorem hom_qsb_row (a : W ≤ homQgaOpen A.ι i) (r : Fin 2) :
    homQgpRes (hom_qor_le A a) (homQgpRow k i r) = homQgaU A.ι a r := by
  have h : homQgpRow k i r = homQgcValue (show homQgcOpen k i ≤ homQgcOpen k i from le_rfl)
      (if r = i.1 then 1 else homQscU k i) := by
    apply (homQdiChart k i).injective
    change homQpiCoord k i (homQgpA k i ((homQgpA k i).symm (homQpiRow k i r))) = _
    rw [RingEquiv.apply_symm_apply, hom_qdi_chart_value, homQpiRow, RingEquiv.apply_symm_apply]
  rw [h, homQgaU, homQdiRow, homQgaValue, Scheme.Opens.ι_appLE]
  split
  · rw [map_one, map_one]
  · rfl

abbrev homQsbFirst (k : Type u) [Field k] :=
  homQpiLine k (FractionRing (HomQpgLaurent k))

/-- Evaluate the actual compact Picard cocycle on a subopen of the overlap.
The order j,i sends coordinates in frame i to coordinates in frame j. -/
def homQsbEntry (a : W ≤ homQgaOpen A.ι i) (b : W ≤ homQgaOpen A.ι j) :
    homQpiGlue k →* Γ(A.toScheme,W)ˣ where
  toFun f := Units.map
    ((homQgpRes (le_inf (hom_qor_le A b) (hom_qor_le A a))).comp
      (homQgpE k j i).symm.toRingHom).toMonoidHom (f.val j i)
  map_one' := by simp
  map_mul' _ _ := by simp

theorem hom_qsb_entry (a : W ≤ homQgaOpen A.ι i) (b : W ≤ homQgaOpen A.ι j) :
    homQsbEntry a b (homQsbFirst k) = homQsbUnit (hom_qga_act_one A.ι) a b := by
  apply Units.ext
  rw [hom_qsb_one]
  have h := hom_qgp_row k (FractionRing (HomQpgLaurent k)) j i j.1 _
    (hom_qor_le A b) (hom_qor_le A a)
  erw [hom_qsb_row a j.1, hom_qsb_row b j.1,
    show homQgaU A.ι b j.1 = 1 from by simp [homQgaU,homQdiRow], mul_one] at h
  exact h.symm

variable (m : ℤ)

def homQsbFrame (A : (homQpsX k).Opens) :
    HomQidFrame (homQgaOpen A.ι) (homQorRestrict A (homQgpRealize k (homQsbFirst k ^ m))) :=
  let f := homQorFrame A (homQgpLocal (homQgpCycle k (homQsbFirst k ^ m)))
  ⟨f.coord, f.natural⟩

theorem hom_qsb_matches (A : (homQpsX k).Opens) :
    HomQidMatches (homQsbLaw m A.ι) (homQsbFrame m A) := by
  intro i j W a b s
  have h := hom_qor_matches A (hom_qgp_sheaf_matches (homQgpCycle k (homQsbFirst k ^ m)))
    j i W b a s
  have hc : (homQsbEntry a b (homQsbFirst k ^ m)).val = (homQsbLaw m A.ι).t W i j a b := by
    rw [map_zpow, hom_qsb_entry]
    rfl
  change _ = (homQsbEntry a b (homQsbFirst k ^ m)).val * _ at h
  rw [hc] at h
  exact h

/-- Actual sheaf comparison for every character on every open of X. -/
def homQsbCompare (A : (homQpsX k).Opens) :
    homQorRestrict A (homQgpRealize k (homQsbFirst k ^ m)) ≅ homQsbLine m A.ι :=
  homQidIso (homQsbFrame m A) (hom_qsb_matches m A) (hom_qga_cover _)

end Ruling

section Fiber
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

/-- The base point on the (0,1) chart over an arbitrary algebra. -/
def homQsbZero (k A : Type u) [Field k] [CommRing A] [Algebra k A] :
    homQpgChart k (0,1) →ₐ[k] A where
  toRingHom := homQsoChartRing (algebraMap k A) (0,1) 0 0
  commutes' r := RingHom.congr_fun (hom_qso_chart_ring (algebraMap k A) (0,1) 0 0).1 r

theorem hom_qsb_base (k A : Type u) [Field k] [CommRing A] [Algebra k A] :
    homQsoSLPt (algebraMap k A) 1 ≫ homQsoProj k ≫ (homQsoU k).ι =
      homQgaTest (homQsbZero k A) := by
  rw [hom_qso_proj_point k _ 1 (0,1) 1 1 (by simp) (by simp)]
  simp only [SpecialLinearGroup.coe_one, Fin.reduceSub, Matrix.one_apply, zero_ne_one,
    one_ne_zero, if_false, mul_zero]
  rfl

theorem hom_qsb_axis (k A : Type u) [Field k] [CommRing A] [Algebra k A] :
    ⊤ ≤ homQgaOpen (homQgaTest (homQsbZero k A)) (0,1) := by
  intro x _
  exact ⟨_,rfl⟩

theorem hom_qsb_fixed (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A]
    (t : Aˣ) :
    homQgaAct (homQgaTest (homQsbZero k A))
      (homQsoTorus _ (Units.map (Scheme.ΓSpecIso (.of A)).inv.hom.toMonoidHom t)) =
        homQgaTest (homQsbZero k A) := by
  rw [← hom_qso_torus_map]
  apply hom_qga_test
  · have hu : homQsbZero k A (homQscU k (0,1)) = 0 :=
      (hom_qso_chart_ring (algebraMap k A) (0,1) 0 0).2.1
    rw [hu]
    refine ⟨t,?_⟩
    funext c
    fin_cases c <;> simp [vecMul,dotProduct,Fin.sum_univ_two,homQdiRow,homQsoTorus]
  · have hv : homQsbZero k A (homQscV k (0,1)) = 0 :=
      (hom_qso_chart_ring (algebraMap k A) (0,1) 0 0).2.2
    rw [hv]
    refine ⟨t⁻¹,?_⟩
    funext c
    fin_cases c <;> simp [vecMul,dotProduct,Fin.sum_univ_two,homQdiRow,homQsoTorus]

theorem hom_qsb_axis_unit {T : Scheme.{u}} {x : T ⟶ homQpsX k} {t : Γ(T,⊤)ˣ}
    (e : homQgaAct x (homQsoTorus _ t) = x) (a : ⊤ ≤ homQgaOpen x (0,1)) :
    homQsbUnit e a a = t := by
  apply Units.ext
  rw [hom_qsb_val, homQgaMatrix, hom_qso_torus_map]
  simp [homQgaU, vecMul, dotProduct, Fin.sum_univ_two, homQdiRow, homQsoTorus,
    homQgcRes]

/-- On the actual section module over the base point the right stabilizer
acts by t^m, with the same formula over nonreduced algebras. -/
theorem hom_qsb_fiber (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A]
    (m : ℤ) (t : Aˣ) (s : HomQgcSec (homQsbLaw m (homQgaTest (homQsbZero k A))) ⊤) :
    homQgcLocal _ (hom_qsb_axis k A) ((homQsbMap m (hom_qsb_fixed k t)).val.app (op ⊤) s) =
      (Scheme.ΓSpecIso (.of A)).inv.hom (t ^ m).val *
        homQgcLocal (homQsbLaw m (homQgaTest (homQsbZero k A))) (hom_qsb_axis k A) s := by
  rw [hom_qsb_map m (hom_qsb_fixed k t) (hom_qsb_axis k A) (hom_qsb_axis k A),
    homQsbCoeff, hom_qsb_axis_unit, ← map_zpow]
  rfl

end Fiber

section Classes
open Multiplicative
attribute [local instance] homQatGroup homQopGroup homQgvActionU
variable (k : Type u) [Field k]

abbrev homQsbAssociated (m : ℤ) := homQsbLine m (homQopU k).ι

def homQsbClass (m : ℤ) : HomQorPic (homQopU k) :=
  homQoqClass k (hom_qsb_rank m (homQopU k).ι)

theorem hom_qsb_class (m : ℤ) :
    homQsbClass k m = homQopRestriction k (homQopRow k) ^ m := by
  have e : homQopRow k ^ m = homQatBundle k (homQsbFirst k ^ m) := by
    apply (homQatComparison k).injective
    apply (homQgpEquiv k).injective
    rw [map_zpow, map_zpow, homQopRow, hom_qat_bundle, hom_qat_bundle,
      hom_qgp_bundle, hom_qgp_bundle, map_zpow]
  rw [← map_zpow, e]
  exact Quotient.sound (show Nonempty (homQsbAssociated k m ≅
    homQorRestrict (homQopU k) (homQgpRealize k (homQsbFirst k ^ m))) from
      ⟨(homQsbCompare m _).symm⟩)

theorem hom_qsb_degree (m : ℤ) : homQopDegree k (homQsbClass k m) = ofAdd m := by
  rw [hom_qsb_class, map_zpow, (hom_qop_row k).2, ← ofAdd_zsmul, zsmul_eq_mul,
    Int.cast_id, mul_one]

theorem hom_qsb_character (m : ℤ) :
    (homQopDegree k).symm (ofAdd m) = homQsbClass k m :=
  (homQopDegree k).symm_apply_eq.mpr (hom_qsb_degree k m).symm

theorem hom_qsb_weight (x : HomQgpIntrinsic k) :
    homQopRestriction k x =
      homQsbClass k ((homQatDegree k x).toAdd.2 - (homQatDegree k x).toAdd.1) := by
  apply (homQopDegree k).injective
  rw [hom_qop_restrict, hom_qsb_degree]

theorem hom_qsb_twist (a b : ℤ) :
    homQopRestriction k (homQgvTwist k (a,b)) = homQsbClass k (b-a) := by
  rw [hom_qsb_weight, hom_qgv_degree_twist]
  rfl

theorem hom_qsb_rulings (m : ℤ) :
    homQopRestriction k (homQgvTwist k (-m,0)) = homQsbClass k m ∧
    homQopRestriction k (homQgvTwist k (0,m)) = homQsbClass k m := by
  simp only [hom_qsb_twist, zero_sub, neg_neg, sub_zero, and_self]

theorem hom_qsb_base_change {K : Type u} [Field K] (σ : k →+* K) (m : ℤ) :
    homQgvBaseU σ (homQsbClass k m) = homQsbClass K m := by
  apply (homQopDegree K).injective
  rw [hom_qgv_degree_u, hom_qsb_degree, hom_qsb_degree]

theorem hom_qsb_fixed_class {K : Type u} [Field K] [Algebra k K] (γ : K ≃ₐ[k] K) (m : ℤ) :
    γ • homQsbClass K m = homQsbClass K m :=
  (hom_qgv_fixed k K γ).2 _

/-- Turn the degree equality into an isomorphism for any chosen
representative of the compact line, including either ruling. -/
theorem hom_qsb_restrict {M : (homQpsX k).Modules} (h : HomQgpRankOne M) (a b : ℤ)
    (e : homQatDegree k (homQatClass k h) = ofAdd (a,b)) :
    Nonempty (homQorRestrict (homQopU k) M ≅ homQsbAssociated k (b-a)) := by
  have h' := hom_qsb_weight k (homQatClass k h)
  rw [e] at h'
  exact Quotient.exact h'

end Classes

section Reindex
variable {k : Type u} [Field k] {T S : Scheme.{u}} {i j : I₄}
  {V : T.Opens} {W : S.Opens} {x y : T ⟶ homQpsX k} {g : SL Γ(T,⊤)}

def homQsbSection (a : V ≤ homQgaOpen x i) (p : V ≤ x ⁻¹ᵁ homQopU k) :
    V.toScheme ⟶ homQsoSL k :=
  homQgaSpec V.topIso.inv.hom ≫
    homQsoSLPt ((homQgaValue x a).comp (algebraMap k _)) (homQsbLift a p)

/-- The lift has the correct image as an equality of scheme maps. -/
theorem hom_qsb_section (a : V ≤ homQgaOpen x i) (p : V ≤ x ⁻¹ᵁ homQopU k) :
    homQsbSection a p ≫ homQsoProj k ≫ (homQsoU k).ι = V.ι ≫ x := by
  rw [homQsbSection, Category.assoc, hom_qsb_proj, homQsoXPt, hom_qso_chart_eta,
    ← Category.assoc, hom_qga_post, hom_qga_factor a]

variable (ρ : S ⟶ T) (e : W ≤ ρ ⁻¹ᵁ V)

theorem hom_qsb_unit_base (d : homQgaAct x g = y) (a : V ≤ homQgaOpen x i)
    (b : V ≤ homQgaOpen y j) (a' : W ≤ homQgaOpen (ρ ≫ x) i) (b' : W ≤ homQgaOpen (ρ ≫ y) j) :
    Units.map (ρ.appLE V W e).hom.toMonoidHom (homQsbUnit d a b) =
      homQsbUnit (hom_qga_reindex ρ d) a' b' := by
  have ha (r : homQpgChart k i) :
      (ρ.appLE V W e).hom (homQgaValue x a r) = homQgaValue (ρ ≫ x) a' r :=
    CategoryTheory.congr_fun (Scheme.appLE_comp_appLE ρ x (homQgcOpen k i) V W a e)
      (homQgcValue le_rfl r)
  have hg : SpecialLinearGroup.map (ρ.appLE V W e).hom (homQgaMatrix g V) =
      homQgaMatrix (homQgaReindex ρ g) W := by
    have he : T.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op ≫ ρ.appLE V W e =
        ρ.appTop ≫ S.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op := by
      rw [ρ.map_appLE]
      rfl
    exact SpecialLinearGroup.ext _ _ fun c l => CategoryTheory.congr_fun he (g.1 c l)
  apply Units.ext
  change (ρ.appLE V W e).hom (homQsbUnit d a b).val = _
  rw [hom_qsb_val, hom_qsb_val, ← hom_qah_row_map, hg, homQgaU,
    ← hom_qga_map_row, ha]
  rfl

theorem hom_qsb_coeff_base (m : ℤ) (d : homQgaAct x g = y) (a : V ≤ homQgaOpen x i)
    (b : V ≤ homQgaOpen y j) (a' : W ≤ homQgaOpen (ρ ≫ x) i) (b' : W ≤ homQgaOpen (ρ ≫ y) j) :
    (ρ.appLE V W e).hom (homQsbCoeff m d a b) =
      homQsbCoeff m (hom_qga_reindex ρ d) a' b' := by
  change (Units.map (ρ.appLE V W e).hom.toMonoidHom (homQsbUnit d a b ^ m)).val = _
  rw [map_zpow, hom_qsb_unit_base ρ e d a b a' b']
  rfl

end Reindex

section Gauge
variable {k : Type u} [Field k] {T : Scheme.{u}} {i j : I₄} {V : T.Opens}
  {x y : T ⟶ homQpsX k} {g : SL Γ(T,⊤)}

theorem hom_qsb_mem (a : V ≤ homQgaOpen x i)
    (h : IsUnit (homQgaValue x a (homQscEq k i))) : V ≤ x ⁻¹ᵁ homQopU k := by
  have e := T.basicOpen_of_isUnit h
  change T.basicOpen (x.appLE _ _ a (homQdiF k i)) = V at e
  rw [Scheme.basicOpen_appLE, ← hom_qop_eq, ← hom_qop_basic] at e
  exact (inf_eq_left.mp e).trans (fun _ h => h.1)

theorem hom_qsb_stable (e : homQgaAct x g = y) (a : V ≤ homQgaOpen x i)
    (b : V ≤ homQgaOpen y j) (p : V ≤ x ⁻¹ᵁ homQopU k) :
    V ≤ y ⁻¹ᵁ homQopU k := by
  apply hom_qsb_mem b
  have h := hom_qsb_det a p
  rw [hom_qga_equation (hom_qga_inverse e) b a] at h
  exact isUnit_of_mul_isUnit_right h

theorem hom_qsb_stable_all (e : homQgaAct x g = y) (p : ⊤ ≤ x ⁻¹ᵁ homQopU k) :
    ⊤ ≤ y ⁻¹ᵁ homQopU k := by
  rw [← hom_qga_cover x]
  refine iSup_le fun i => ?_
  have h : homQgaOpen x i ≤ ⨆ j, homQgaOpen x i ⊓ homQgaOpen y j := by
    rw [← inf_iSup_eq,hom_qga_cover,inf_top_eq]
  exact h.trans (iSup_le fun _ => hom_qsb_stable e inf_le_left inf_le_right (le_top.trans p))

def homQsbSecond (e : homQgaAct x g = y) (a : V ≤ homQgaOpen x i)
    (b : V ≤ homQgaOpen y j) : Γ(T,V)ˣ :=
  (hom_qga_row (hom_qga_chart e a b).2).2.unit

theorem hom_qsb_det_change (e : homQgaAct x g = y) (a : V ≤ homQgaOpen x i)
    (b : V ≤ homQgaOpen y j) (p : V ≤ x ⁻¹ᵁ homQopU k) (q : V ≤ y ⁻¹ᵁ homQopU k) :
    homQsbDelta a p = homQsbUnit e a b * homQsbSecond e a b * homQsbDelta b q := by
  apply Units.ext
  have he := hom_qga_equation (hom_qga_inverse e) b a
  rw [inv_inv] at he
  exact he

theorem hom_qsb_gauge (A B : ℤ) (e : homQgaAct x g = y) (a : V ≤ homQgaOpen x i)
    (b : V ≤ homQgaOpen y j) (p : V ≤ x ⁻¹ᵁ homQopU k) (q : V ≤ y ⁻¹ᵁ homQopU k) :
    (homQsbDelta b q ^ B).val * homQsbCoeff (B-A) e a b =
      (homQsbUnit e a b ^ (-A) * homQsbSecond e a b ^ (-B)).val *
        (homQsbDelta a p ^ B).val := by
  rw [homQsbCoeff, ← Units.val_mul, ← Units.val_mul, hom_qsb_det_change e a b p q,
    mul_zpow, mul_zpow, zpow_sub, zpow_neg, zpow_neg]
  congr 1
  rw [← mul_assoc (_ * _) (_ * _) _,
    mul_mul_mul_comm _ ((homQsbSecond e a b ^ B)⁻¹), inv_mul_cancel, mul_one]
  rw [mul_comm (homQsbDelta b q ^ B), mul_comm (homQsbUnit e a b ^ B)]

theorem hom_qsb_delta_res (a : V ≤ homQgaOpen x i) (p : V ≤ x ⁻¹ᵁ homQopU k)
    {W : T.Opens} (r : W ≤ V) :
    Units.map (homQgcRes r).toMonoidHom (homQsbDelta a p) =
      homQsbDelta (r.trans a) (r.trans p) :=
  Units.ext (hom_qga_value a r (homQscEq k i))

variable (m B : ℤ) (p : ⊤ ≤ x ⁻¹ᵁ homQopU k)

/-- Reframe the character sheaf by powers of the invertible determinant. -/
def homQsbGaugeFrame : HomQidFrame (homQgaOpen x) (homQsbLine m x) where
  coord _ _ a := (homQgcLocal _ a).trans (homQpiMul (homQsbDelta a (le_top.trans p) ^ B))
  natural _ _ _ a r s := by
    change homQgcRes r ((homQsbDelta a _ ^ B).val * homQgcLocal _ a s) =
      (homQsbDelta _ _ ^ B).val * homQgcLocal _ _ (homQgcRestrict _ r s)
    rw [map_mul, hom_qgc_local_res]
    have h := (map_zpow (Units.map (homQgcRes r).toMonoidHom)
      (homQsbDelta a (le_top.trans p)) B)
    rw [hom_qsb_delta_res] at h
    exact congrArg (fun z => Units.val z * _) h

end Gauge

section Twists
variable {k : Type u} [Field k] {T : Scheme.{u}} {i j : I₄} {V : T.Opens}
  {x y : T ⟶ homQpsX k} {g : SL Γ(T,⊤)}

abbrev homQsbDiag (k : Type u) [Field k] :=
  homQpiDiagonal k (FractionRing (HomQpgLaurent k))

def homQsbTwist (k : Type u) [Field k] (A B : ℤ) : homQpiGlue k :=
  homQsbFirst k ^ (B-A) * homQsbDiag k ^ B

theorem hom_qsb_bidegree (k : Type u) [Field k] (A B : ℤ) :
    homQatDegree k (homQatBundle k (homQsbTwist k A B)) = Multiplicative.ofAdd (A,B) := by
  letI := homQatGroup k
  have e : homQatBundle k (homQsbTwist k A B) = homQopRow k ^ (B-A) * homQodDiagonal k ^ B := by
    apply (homQatComparison k).injective
    apply (homQgpEquiv k).injective
    rw [hom_qod_class k (FractionRing (HomQpgLaurent k)), homQopRow]
    simp only [homQsbTwist, homQsbFirst, homQsbDiag, map_mul, map_zpow, hom_qat_bundle,
      hom_qgp_bundle]
  rw [e, map_mul, map_zpow, map_zpow, (hom_qop_row k).1, hom_qod_degree,
    ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
  congr 1
  ext <;> simp

def homQsbCompact (f : homQpiGlue k) : HomQgcLaw (homQgcOpen k) where
  t V i j a b := (homQgpCycle k f).g j i V b a
  res r i j a b := (homQgpCycle k f).res j i _ _ b a r
  self V i a := (homQgpCycle k f).self i V a
  tri V i j l a b c := (homQgpCycle k f).mul l j i V c b a

def homQsbEval (a : V ≤ homQgaOpen x i) (b : V ≤ homQgaOpen x j) :
    homQpiGlue k →* Γ(T,V)ˣ where
  toFun f := Units.map (((x.appLE (homQgcOpen k i ⊓ homQgcOpen k j) V (le_inf a b)).hom.comp
      (homQgpRes (show homQgcOpen k i ⊓ homQgcOpen k j ≤ homQgpOpen k j ⊓ homQgpOpen k i
        from le_inf inf_le_right inf_le_left))).comp
      (homQgpE k j i).symm.toRingHom).toMonoidHom (f.val j i)
  map_one' := by simp
  map_mul' _ _ := by simp

theorem hom_qsb_eval (f : homQpiGlue k) (a : V ≤ homQgaOpen x i) (b : V ≤ homQgaOpen x j) :
    (homQgaPullLaw x (homQsbCompact f)).t V i j a b = (homQsbEval a b f).val := rfl

theorem hom_qsb_image {U : (homQpsX k).Opens} (a : V ≤ homQgaOpen x i)
    (p : V ≤ x ⁻¹ᵁ U) (t : U ≤ homQgpOpen k i) (s : HomQgpR (homQgpOpen k i)) :
    x.appLE _ _ p (homQgpRes t s) = x.appLE _ _ a s :=
  CategoryTheory.congr_fun (x.map_appLE p (homOfLE t).op) _

theorem hom_qsb_first_eval (a : V ≤ homQgaOpen x i) (b : V ≤ homQgaOpen x j) :
    homQsbEval a b (homQsbFirst k) = homQsbUnit (hom_qga_act_one x) a b := by
  let U := homQgcOpen k i ⊓ homQgcOpen k j
  have p : V ≤ x ⁻¹ᵁ U := le_inf a b
  have h := congrArg (x.appLE U V p).hom
    (hom_qgp_row k (FractionRing (HomQpgLaurent k)) j i j.1 U inf_le_right inf_le_left)
  have hr : homQgpRow k i j.1 = homQgcValue (show homQgcOpen k i ≤ homQgcOpen k i from le_rfl)
      (if j.1 = i.1 then 1 else homQscU k i) := by
    apply (homQdiChart k i).injective
    change homQpiCoord k i (homQgpA k i ((homQgpA k i).symm (homQpiRow k i j.1))) = _
    rw [RingEquiv.apply_symm_apply, hom_qdi_chart_value, homQpiRow, RingEquiv.apply_symm_apply]
  have hj : homQgpRow k j j.1 = 1 := by rw [homQgpRow, hom_qpi_row_one, map_one]
  rw [hj, map_one, mul_one] at h
  apply Units.ext
  rw [hom_qsb_one]
  refine h.symm.trans ?_
  erw [hom_qsb_image a p inf_le_left, hr]
  rw [homQgaU, homQdiRow]
  split
  · rw [map_one, map_one]
  · rfl

set_option maxHeartbeats 800000 in
theorem hom_qsb_diag_eval (a : V ≤ homQgaOpen x i) (b : V ≤ homQgaOpen x j)
    (p : V ≤ x ⁻¹ᵁ homQopU k) :
    homQsbEval a b (homQsbDiag k) * homQsbDelta a p = homQsbDelta b p := by
  let U := homQgcOpen k i ⊓ homQgcOpen k j
  have h : V ≤ x ⁻¹ᵁ U := le_inf a b
  have e := congrArg (x.appLE U V h).hom
    (hom_qgp_diag k (FractionRing (HomQpgLaurent k)) j i U inf_le_right inf_le_left)
  rw [map_mul] at e
  erw [hom_qsb_image a h inf_le_left, hom_qsb_image b h inf_le_right,
    hom_qop_eq, hom_qop_eq] at e
  exact Units.ext e.symm

variable (A B : ℤ)

abbrev homQsbLawAB (x : T ⟶ homQpsX k) :=
  homQgaPullLaw x (homQsbCompact (homQsbTwist k A B))

theorem hom_qsb_twist_change (a : V ≤ homQgaOpen x i) (b : V ≤ homQgaOpen x j)
    (p : V ≤ x ⁻¹ᵁ homQopU k) :
    (homQsbDelta b p ^ B).val * (homQsbLaw (B-A) x).t V i j a b =
      (homQsbLawAB A B x).t V i j a b * (homQsbDelta a p ^ B).val := by
  rw [homQsbLawAB, hom_qsb_eval, homQsbTwist, map_mul, map_zpow, map_zpow, hom_qsb_first_eval,
    ← Units.val_mul, mul_assoc, ← mul_zpow, hom_qsb_diag_eval a b p,
    Units.val_mul, mul_comm]
  rfl

end Twists

section Comparison
variable {k : Type u} [Field k] {T : Scheme.{u}} {i j : I₄} {V : T.Opens}
  {x y : T ⟶ homQpsX k} {g : SL Γ(T,⊤)}

/-- A framed presentation pulls back to an open immersion by the ordinary
restriction functor of the open Picard calculation. -/
def homQsbRestriction {M : (homQpsX k).Modules} {L : HomQgcLaw (homQgcOpen k)}
    (F : HomQidFrame (homQgcOpen k) M) (h : HomQidMatches L F) (U : (homQpsX k).Opens) :
    homQorRestrict U M ≅ homQgcSheaf (homQgaPullLaw U.ι L) := by
  let H := homQorFrame U (M := M) (U := homQgcOpen k) ⟨F.coord,F.natural⟩
  refine homQidIso ⟨H.coord,H.natural⟩ ?_ (hom_qga_cover U.ι)
  intro i j W a b s
  have p : W ≤ U.ι ⁻¹ᵁ (U.ι ''ᵁ W) := fun t ht => ⟨t,ht,rfl⟩
  have e := hom_qga_pull_law U.ι L p (hom_qor_le U a) (hom_qor_le U b) a b
  rw [Scheme.Opens.ι_appLE] at e
  have he : L.t _ i j (hom_qor_le U a) (hom_qor_le U b) = (homQgaPullLaw U.ι L).t W i j a b :=
    (hom_qgp_refl _).symm.trans e
  rw [← he]
  exact h i j _ _ _ s

variable (A B : ℤ) (p : ⊤ ≤ x ⁻¹ᵁ homQopU k) (q : ⊤ ≤ y ⁻¹ᵁ homQopU k)

theorem hom_qsb_bi_matches :
    HomQidMatches (homQsbLawAB A B x) (homQsbGaugeFrame (B-A) B p) := by
  intro i j W a b s
  change (homQsbDelta b _ ^ B).val * homQgcLocal _ b s =
    _ * ((homQsbDelta a _ ^ B).val * homQgcLocal _ a s)
  have h : homQgcLocal _ b s = (homQsbLaw (B-A) x).t W i j a b * homQgcLocal _ a s :=
    s.property W le_rfl i j a b
  rw [h, ← mul_assoc, hom_qsb_twist_change A B a b (le_top.trans p), mul_assoc]

abbrev homQsbBiLine (x : T ⟶ homQpsX k) := homQgcSheaf (homQsbLawAB A B x)

/-- The forward map multiplies coordinates by Δᵢ^B. -/
def homQsbBiIso : homQsbLine (B-A) x ≅ homQsbBiLine A B x :=
  homQidIso _ (hom_qsb_bi_matches A B p) (hom_qga_cover x)

theorem hom_qsb_bi (a : V ≤ homQgaOpen x i) (s : HomQgcSec (homQsbLaw (B-A) x) V) :
    homQgcLocal (homQsbLawAB A B x) a ((homQsbBiIso A B p).hom.val.app (op V) s) =
      (homQsbDelta a (le_top.trans p) ^ B).val * homQgcLocal (homQsbLaw (B-A) x) a s :=
  hom_qid_local _ (hom_qsb_bi_matches A B p) (hom_qga_cover x) i a s

/-- Recover the action in the ordinary two ruling frames, including mixed
charts. Thus the map from the character sheaf intertwines the two actions. -/
theorem hom_qsb_equivariant (e : homQgaAct x g = y) (a : V ≤ homQgaOpen x i)
    (b : V ≤ homQgaOpen y j) (s : HomQgcSec (homQsbLaw (B-A) x) V) :
    homQgcLocal (homQsbLawAB A B y) b
      ((homQsbBiIso A B q).hom.val.app (op V) ((homQsbMap (B-A) e).val.app (op V) s)) =
      (homQsbUnit e a b ^ (-A) * homQsbSecond e a b ^ (-B)).val *
        homQgcLocal (homQsbLawAB A B x) a ((homQsbBiIso A B p).hom.val.app (op V) s) := by
  rw [hom_qsb_bi, hom_qsb_bi, hom_qsb_map (B-A) e a b, ← mul_assoc,
    hom_qsb_gauge A B e a b (le_top.trans p) (le_top.trans q), mul_assoc]

def homQsbRulingIso (k : Type u) [Field k] :
    homQsbAssociated k (B-A) ≅
      homQorRestrict (homQopU k) (homQgpRealize k (homQsbTwist k A B)) := by
  let f := homQgpLocal (homQgpCycle k (homQsbTwist k A B))
  refine homQsbBiIso A B (homQopU k).ι_preimage_self.ge ≪≫
    (homQsbRestriction (M := homQgpRealize k (homQsbTwist k A B)) ⟨f.coord,f.natural⟩
      ?_ (homQopU k)).symm
  exact fun i j W a b => hom_qgp_sheaf_matches _ j i W b a

end Comparison

section Canonical
variable {k : Type u} [Field k] {T : Scheme.{u}} {i j : I₄} {V : T.Opens}
  {x y : T ⟶ homQpsX k} {g : SL Γ(T,⊤)}
  (n : ℕ) (p : ⊤ ≤ x ⁻¹ᵁ homQopU k) (q : ⊤ ≤ y ⁻¹ᵁ homQopU k)

theorem hom_qsb_zero (e : homQgaAct x g = y) (a : V ≤ homQgaOpen x i)
    (b : V ≤ homQgaOpen y j) : homQsbCoeff 0 e a b = 1 := by
  rw [homQsbCoeff, zpow_zero, Units.val_one]

theorem hom_qsb_dpow (a : V ≤ homQgaOpen x i) (r : V ≤ x ⁻¹ᵁ homQopU k) :
    (homQsbDelta a r ^ (n : ℤ)).val = homQgaValue x a (homQscEq k i) ^ n := by
  rw [zpow_natCast]
  rfl

theorem hom_qsb_div_matches :
    HomQidMatches (homQgaPullLaw x (homQgaPower k n false)) (homQsbGaugeFrame 0 n p) := by
  intro i j W a b s
  change (homQsbDelta b _ ^ (n : ℤ)).val * homQgcLocal _ b s =
    _ * ((homQsbDelta a _ ^ (n : ℤ)).val * homQgcLocal _ a s)
  have h : homQgcLocal (homQsbLaw 0 x) b s =
      homQsbCoeff 0 (hom_qga_act_one x) a b * homQgcLocal _ a s := s.property W le_rfl i j a b
  rw [h, hom_qsb_zero, one_mul, hom_qsb_dpow, hom_qsb_dpow, hom_qga_power,
    hom_qga_equation (hom_qga_act_one x) a b, mul_pow, mul_assoc]
  rfl

def homQsbDivIso : homQsbLine 0 x ≅ homQgaLine n false x :=
  homQidIso _ (hom_qsb_div_matches n p) (hom_qga_cover x)

theorem hom_qsb_div (a : V ≤ homQgaOpen x i) (s : HomQgcSec (homQsbLaw 0 x) V) :
    homQgcLocal (homQgaPullLaw x (homQgaPower k n false)) a
      ((homQsbDivIso n p).hom.val.app (op V) s) =
      homQgaValue x a (homQscEq k i) ^ n * homQgcLocal (homQsbLaw 0 x) a s := by
  rw [← hom_qsb_dpow n a (le_top.trans p)]
  exact hom_qid_local _ (hom_qsb_div_matches n p) (hom_qga_cover x) i a s

theorem hom_qsb_div_equivariant (e : homQgaAct x g = y) :
    homQsbMap 0 e ≫ (homQsbDivIso n q).hom =
      (homQsbDivIso n p).hom ≫ homQgaLinear n false e := by
  apply hom_qgp_unique (hom_qga_cover x)
  intro i U a
  apply hom_qga_local_eq (hom_qga_cover y)
  intro j W r b s
  apply (homQgcLocal (homQgaPullLaw y (homQgaPower k n false)) b).injective
  change homQgcLocal _ b ((homQsbDivIso n q).hom.val.app (op W)
    ((homQsbMap 0 e).val.app (op W) s)) =
      homQgcLocal _ b ((homQgaLinear n false e).val.app (op W)
        ((homQsbDivIso n p).hom.val.app (op W) s))
  rw [hom_qsb_div, hom_qsb_map 0 e (r.trans a) b, hom_qsb_zero, one_mul,
    hom_qga_linear n false e (r.trans a) b, hom_qsb_div,
    hom_qga_equation e (r.trans a) b, mul_pow, mul_assoc]
  rfl

def homQsbAntiIso : homQsbLine 0 x ≅ homQgaAnti x :=
  homQsbDivIso 2 p ≪≫ (homQgaSigned x).symm

theorem hom_qsb_anti_equivariant (e : homQgaAct x g = y) :
    homQsbMap 0 e ≫ (homQsbAntiIso q).hom =
      (homQsbAntiIso p).hom ≫ (homQgaAntiIso e).hom := by
  rw [← cancel_mono (homQgaSigned y).hom, Category.assoc, Category.assoc,
    hom_qga_equivariant, homQsbAntiIso, homQsbAntiIso]
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id,
    Iso.inv_hom_id_assoc,Category.comp_id]
  exact hom_qsb_div_equivariant 2 p q e

theorem hom_qsb_anti (a : V ≤ homQgaOpen x i) (s : HomQgcSec (homQsbLaw 0 x) V) :
    homQgcLocal (homQgaPullLaw x (homQgcJacob k)) a
      ((homQsbAntiIso p).hom.val.app (op V) s) =
      homQgcE V i * homQgaValue x a (homQscEq k i) ^ 2 * homQgcLocal (homQsbLaw 0 x) a s := by
  have h : (homQsbAntiIso p).hom ≫ (homQgaSigned x).hom = (homQsbDivIso 2 p).hom := by
    simp [homQsbAntiIso]
  have he := congrArg (fun f : homQsbLine 0 x ⟶ homQgaLine 2 false x =>
    f.val.app (op V) s) h
  have ha := hom_qga_compare x (homQgcDiv k 2) a ((homQsbAntiIso p).hom.val.app (op V) s)
  have hc := ha.symm.trans ((congrArg (homQgcLocal (homQgaPullLaw x (homQgcDiv k 2)) a)
    he).trans (hom_qsb_div 2 p a s))
  apply (homQcsEps Γ(T,V) i).isUnit.mul_right_inj.mp
  refine hc.trans ?_
  rw [← mul_assoc, ← mul_assoc, homQgcE, hom_qcs_eps, one_mul]

def homQsbDiagonal (k : Type u) [Field k] :
    homQsbAssociated k 0 ≅ homQorRestrict (homQopU k) (homQdiDual k n) :=
  homQsbDivIso n (homQopU k).ι_preimage_self.ge ≪≫
    (homQsbRestriction (homQdiFrame k n) (hom_qdi_matches k n) _).symm

def homQsbAnticanonical (k : Type u) [Field k] :
    homQsbAssociated k 0 ≅ homQorRestrict (homQopU k) (homQicAnti k) :=
  homQsbAntiIso (homQopU k).ι_preimage_self.ge ≪≫
    (homQsbRestriction (homQicAntiFrame k) (hom_qic_anti_matches k) _).symm

end Canonical

end
end Manin
