import Manin.LayerUTNIntegralLocal

/-! §5 for UTₙ over finite completions. Translation, exp and log in the
superdiagonal filtration preserve product measure by iterated shears.
Compute the formal determinants separately. With the §2 additive mass,
the sole Haar correction is a power of the inverse square root of the
local different norm. The factorial condition instead governs lattices. -/

/-! ### Finite triangular changes of variables -/

namespace Manin
noncomputable section
open MeasureTheory Matrix
section Triangular
variable {ι K : Type*} [AddCommGroup K] (h : ι → ℕ) (f : (ι → K) → ι → K)

/-- The correction at i only uses coordinates strictly below its height. -/
def LayerUcTri : Prop :=
  ∀ (i : ι) (x y : ι → K), (∀ j, h j < h i → x j = y j) →
    f x i - x i = f y i - y i

def layerUcStep (r : ℕ) (x : ι → K) (i : ι) : K :=
  if h i = r then f x i else x i

variable [Fintype ι] [MeasurableSpace K] [MeasurableAdd₂ K] (μ : Measure K)
    [SigmaFinite μ] [μ.IsAddLeftInvariant]

theorem layerUc_step (hf : LayerUcTri h f) (hm : Measurable f) (r : ℕ) :
    MeasurePreserving (layerUcStep h f r) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  let p (i : ι) := h i < r
  letI : DecidablePred p := fun i => Nat.decLt _ _
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => K) p
  let ν := Measure.pi fun _ : Subtype p => μ
  let ρ := Measure.pi fun _ : {i // ¬ p i} => μ
  have he : MeasurePreserving e (Measure.pi fun _ => μ) (ν.prod ρ) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ => μ) p
  let g := layerUcStep h f r
  have hg : Measurable g := by
    apply measurable_pi_lambda
    intro i
    by_cases hi : h i = r
    · simpa only [g,layerUcStep,if_pos hi] using (measurable_pi_apply i).comp hm
    · simpa only [g,layerUcStep,if_neg hi] using (measurable_pi_apply i (X := fun _ : ι => K))
  let t (a : Subtype p → K) := (e (g (e.symm (a,0)))).2
  have ht : Measurable t := measurable_snd.comp (e.measurable.comp (hg.comp
    (e.symm.measurable.comp (measurable_id.prodMk measurable_const))))
  have hs : MeasurePreserving (fun z => (z.1,t z.1 + z.2)) (ν.prod ρ) (ν.prod ρ) :=
    (MeasurePreserving.id ν).skew_product (g := fun a b => t a + b)
      ((ht.comp measurable_fst).add measurable_snd)
      (Filter.Eventually.of_forall fun a => (measurePreserving_add_left ρ (t a)).map_eq)
  have H : (e.symm ∘ (fun z => (z.1,t z.1 + z.2)) ∘ e) = g := by
    funext x
    apply e.injective
    rw [Function.comp_apply, e.apply_symm_apply, Function.comp_apply]
    apply Prod.ext
    · funext i
      change x i.val = layerUcStep h f r x i.val
      rw [layerUcStep,if_neg (Nat.ne_of_lt i.property)]
    · funext i
      let y := e.symm ((e x).1,0)
      have hy : e y = ((e x).1,0) := e.apply_symm_apply _
      have hz : y i.val = 0 := congrArg (fun z => z.2 i) hy
      have hx (j : ι) (hj : h j < r) : y j = x j :=
        congrArg (fun z => z.1 ⟨j,hj⟩) hy
      change layerUcStep h f r y i.val + x i.val = layerUcStep h f r x i.val
      unfold layerUcStep
      split
      · rename_i hr
        have ha := hf i.val y x (by rw [hr]; exact hx)
        rw [hz, sub_zero] at ha
        exact (eq_sub_iff_add_eq.mp ha)
      · rw [hz,zero_add]
  have hp := (he.symm e).comp (hs.comp he)
  rw [H] at hp
  exact hp

theorem layerUc_preserving (hf : LayerUcTri h f) (hm : Measurable f) :
    MeasurePreserving f (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  let F (r : ℕ) (x : ι → K) (i : ι) := if h i < r then f x i else x i
  have H (r : ℕ) : MeasurePreserving (F r) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
    induction r with
    | zero =>
      have he : F 0 = id := by funext x i; simp [F]
      rw [he]
      exact MeasurePreserving.id _
    | succ r ih =>
      have he : F (r+1) = F r ∘ layerUcStep h f r := by
        funext x i
        simp only [Function.comp_apply,F]
        by_cases hi : h i < r
        · rw [if_pos (by omega), if_pos hi]
          have ha := hf i x (layerUcStep h f r x)
            (fun j hj => (if_neg (show h j ≠ r by omega)).symm)
          rw [show layerUcStep h f r x i = x i from if_neg (by omega)] at ha
          exact sub_left_injective ha
        · rw [if_neg hi,layerUcStep]
          simp only [show h i < r+1 ↔ h i = r by omega]
      rw [he]
      exact ih.comp (layerUc_step h f μ hf hm r)
  have he : F (Finset.univ.sup h + 1) = f := by
    funext x i
    have hi : h i ≤ Finset.univ.sup h := Finset.le_sup (f := h) (Finset.mem_univ i)
    exact if_pos (Nat.lt_succ_of_le hi)
  exact he ▸ H _
end Triangular
end
end Manin

/-! ### Superdiagonal coordinates -/

namespace Manin
noncomputable section
open MeasureTheory Matrix IsNilpotent

section Roots
variable {n : ℕ} {K : Type*} [Field K]

def layerUcHeight (a : LayerUnRoots n 0) : ℕ := a.val.2.val - a.val.1.val

def layerUcLie (x : LayerUnRoots n 0 → K) : layerUTNLie n K :=
  ⟨layerUnFill x, layerUnFill_band x⟩

def layerUcRead (x : LayerMat n K) (a : LayerUnRoots n 0) := x a.val.1 a.val.2

theorem layerUc_fill (x : LayerUnRoots n 0 → K) :
    layerUcRead (layerUnFill x) = x := by
  funext a
  exact dif_pos a.property

theorem layerUc_fill_diff {x y : LayerUnRoots n 0 → K} (d : ℕ)
    (e : ∀ a, layerUcHeight a < d → x a = y a) :
    layerUnFill x - layerUnFill y ∈ layerBand n K d := by
  intro i j h
  simp only [Matrix.sub_apply, layerUnFill, Matrix.of_apply]
  split
  · rename_i hij
    rw [e ⟨(i,j),hij⟩ (by change j.val-i.val < d; omega),sub_self]
  · exact sub_self _

theorem layerUc_tri (F : LayerMat n K → LayerMat n K)
    (h : ∀ (a b : LayerMat n K) (d : ℕ), a ∈ layerBand n K 1 → b ∈ layerBand n K 1 →
      a-b ∈ layerBand n K d → F a - F b - (a-b) ∈ layerBand n K (d+1)) :
    LayerUcTri layerUcHeight (fun x => layerUcRead (F (layerUnFill x))) := by
  intro i x y e
  have hm := h (layerUnFill x) (layerUnFill y) (layerUcHeight i)
    (layerUnFill_band x) (layerUnFill_band y) (layerUc_fill_diff _ e) i.val.1 i.val.2
    (by unfold layerUcHeight; omega)
  simp only [Matrix.sub_apply] at hm
  rw [sub_eq_zero] at hm
  have hx : layerUnFill x i.val.1 i.val.2 = x i := congrFun (layerUc_fill x) i
  have hy : layerUnFill y i.val.1 i.val.2 = y i := congrFun (layerUc_fill y) i
  rw [hx,hy] at hm
  simp only [layerUcRead]
  have ht := sub_eq_iff_eq_add.mp hm
  rw [ht]
  abel

def layerUcLeft (g : LayerUTN n K) (x : LayerUnRoots n 0 → K) :=
  layerUcRead (layerUM g * (1 + layerUnFill x) - 1)

def layerUcRight (g : LayerUTN n K) (x : LayerUnRoots n 0 → K) :=
  layerUcRead ((1 + layerUnFill x) * layerUM g - 1)

theorem layerUc_left (g : LayerUTN n K) : LayerUcTri layerUcHeight (layerUcLeft g) := by
  apply layerUc_tri (fun x => layerUM g * (1+x) - 1)
  intro a b d _ _ hd
  rw [show layerUM g * (1+a) - 1 - (layerUM g * (1+b) - 1) - (a-b) =
    (layerUM g - 1) * (a-b) by noncomm_ring]
  exact layerBand_le (by omega) (layerBand_mul (layerUM_band g) hd)

theorem layerUc_right (g : LayerUTN n K) : LayerUcTri layerUcHeight (layerUcRight g) := by
  apply layerUc_tri (fun x => (1+x) * layerUM g - 1)
  intro a b d _ _ hd
  rw [show (1+a)*layerUM g - 1 - ((1+b)*layerUM g - 1) - (a-b) =
    (a-b) * (layerUM g - 1) by noncomm_ring]
  exact layerBand_mul hd (layerUM_band g)

variable [CharZero K]

def layerUcExp (x : LayerUnRoots n 0 → K) :=
  layerUcRead (exp (layerUnFill x) - 1)

theorem layerUc_exp :
    LayerUcTri layerUcHeight (layerUcExp (n := n) (K := K)) := by
  apply layerUc_tri (fun x => exp x - 1)
  intro a b d ha hb hd
  rw [sub_sub_sub_cancel_right]
  exact layerBand_exp_diff ha hb hd

theorem layerUc_exp_val (x : LayerUnRoots n 0 → K) :
    (layerUnCoords n 0 K).symm (layerUcExp x) = layerUTNExp (layerUcLie x) := by
  apply (layerUnCoords n 0 K).injective
  rw [Equiv.apply_symm_apply]
  change _ = layerUcRead (layerUM (layerUTNExp (layerUcLie x)) - 1)
  rw [layerUTN_exp_val]
  rfl
end Roots
end
end Manin

/-! ### Bi-invariance in the entry chart -/

namespace Manin
noncomputable section
open MeasureTheory Matrix IsNilpotent TopologicalSpace
open scoped ENNReal

section Coordinates
variable {n : ℕ} {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]

omit [IsTopologicalRing K] in
theorem layerUc_cont_fill : Continuous (layerUnFill (n := n) (p := 0) (K := K)) := by
  apply continuous_matrix
  intro i j
  simp only [layerUnFill, Matrix.of_apply]
  by_cases h : i.val + (0+1) ≤ j.val
  · simp only [dif_pos h]
    exact continuous_apply _
  · simp only [dif_neg h]
    exact continuous_const

omit [Field K] [IsTopologicalRing K] in
theorem layerUc_cont_read : Continuous (layerUcRead (n := n) (K := K)) :=
  continuous_pi fun _ => continuous_id.matrix_elem _ _

theorem layerUc_cont_exp [CharZero K] :
    Continuous (layerUcExp (n := n) (K := K)) := by
  have he : Continuous fun x : LayerUnRoots n 0 → K => exp (layerUnFill x) := by
    simp_rw [fun x : LayerUnRoots n 0 → K =>
      exp_eq_sum (layerBand_nil (x := layerUnFill x) (layerUnFill_band x))]
    simp_rw [← Rat.cast_smul_eq_qsmul K]
    exact continuous_finset_sum _ fun i _ => continuous_const.smul (layerUc_cont_fill.pow i)
  exact layerUc_cont_read.comp (he.sub continuous_const)

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    [MeasurableSpace (LayerUTN n K)] [BorelSpace (LayerUTN n K)]

/-- Root-coordinate homeomorphism of the actual field group, as a Borel equivalence. -/
def layerUcChart (n : ℕ) (K : Type*) [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    [MeasurableSpace (LayerUTN n K)] [BorelSpace (LayerUTN n K)] :
    LayerUTN n K ≃ᵐ (LayerUnRoots n 0 → K) :=
  (show LayerUTN n K ≃ₜ (LayerUnRoots n 0 → K) from layerUnHomeo n 0 K).toMeasurableEquiv

variable (μ : Measure K) [μ.IsAddHaarMeasure] [SigmaFinite μ]

def layerUcProduct (n : ℕ) (μ : Measure K) : Measure (LayerUnRoots n 0 → K) :=
  Measure.pi fun _ => μ

def layerUcEntry (n : ℕ) [MeasurableSpace (LayerUTN n K)] [BorelSpace (LayerUTN n K)]
    (μ : Measure K) : Measure (LayerUTN n K) :=
  (layerUcProduct n μ).map (layerUcChart n K).symm

omit [μ.IsAddHaarMeasure] in
theorem layerUc_sigma : SigmaFinite (layerUcEntry n μ) := by
  unfold layerUcEntry layerUcProduct
  exact (layerUcChart n K).symm.sigmaFinite_map

theorem layerUc_translate (f : LayerUTN n K → LayerUTN n K) (hf : Measurable f)
    (g : (LayerUnRoots n 0 → K) → LayerUnRoots n 0 → K) (hg : LayerUcTri layerUcHeight g)
    (h : ∀ x, layerUcChart n K (f ((layerUcChart n K).symm x)) = g x) :
    (layerUcEntry n μ).map f = layerUcEntry n μ := by
  let e := layerUcChart n K
  have hm : Measurable g := by
    rw [← funext h]
    exact e.measurable.comp (hf.comp e.symm.measurable)
  have he : f ∘ e.symm = e.symm ∘ g :=
    funext fun x => e.apply_eq_iff_eq_symm_apply.mp (h x)
  unfold layerUcEntry layerUcProduct
  rw [Measure.map_map hf e.symm.measurable, he, ← Measure.map_map e.symm.measurable hm,
    (layerUc_preserving _ _ μ hg hm).map_eq]

theorem layerUc_both :
    (layerUcEntry n μ).IsMulLeftInvariant ∧ (layerUcEntry n μ).IsMulRightInvariant := by
  constructor
  · refine ⟨fun g => layerUc_translate μ _ (continuous_const.mul continuous_id).measurable
      _ (layerUc_left g) ?_⟩
    intro x
    rfl
  · refine ⟨fun g => layerUc_translate μ _ (continuous_id.mul continuous_const).measurable
      _ (layerUc_right g) ?_⟩
    intro x
    rfl

omit [μ.IsAddHaarMeasure] in
theorem layerUc_box (O : Subring K) :
    layerUcEntry n μ (layerUTNO n O) = μ O ^ n.choose 2 := by
  have h : (layerUcChart n K).symm ⁻¹' (layerUTNO n O : Set _) = Set.univ.pi (fun _ => (O : Set K)) := by
    ext x
    constructor
    · intro hx i _
      change (layerUcChart n K).symm x ∈ layerUTNO n O at hx
      rw [← layerUn_range] at hx
      obtain ⟨g,hg⟩ := hx
      have e := congrArg (layerUcChart n K) hg
      rw [MeasurableEquiv.apply_symm_apply] at e
      rw [← e]
      change layerUnCoords n 0 K _ i ∈ O
      rw [layerUnBase_coords]
      exact Subtype.property _
    · intro hx
      change (layerUcChart n K).symm x ∈ layerUTNO n O
      rw [← layerUn_range]
      let y : LayerUnRoots n 0 → O := fun i => ⟨x i,hx i trivial⟩
      refine ⟨(layerUnCoords n 0 O).symm y, (layerUcChart n K).injective ?_⟩
      rw [MeasurableEquiv.apply_symm_apply]
      funext i
      change layerUnCoords n 0 K _ i = x i
      rw [layerUnBase_coords,Equiv.apply_symm_apply]
      rfl
  rw [layerUcEntry,MeasurableEquiv.map_apply,h,layerUcProduct,Measure.pi_pi,
    Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card,layerUn_root_card,Nat.sub_zero]

theorem layerUc_exp_transport [CharZero K] :
    (layerUcProduct n μ).map (fun x => layerUTNExp (layerUcLie x)) = layerUcEntry n μ := by
  have e : (fun x => layerUTNExp (layerUcLie x)) =
      (layerUcChart n K).symm ∘ layerUcExp := funext fun x => (layerUc_exp_val x).symm
  have hm : Measurable (layerUcExp (K := K) (n := n)) := layerUc_cont_exp.measurable
  rw [e, ← Measure.map_map (layerUcChart n K).symm.measurable hm, layerUcProduct,
    (layerUc_preserving _ _ μ layerUc_exp hm).map_eq]
  rfl
end Coordinates
end
end Manin

/-! ### Formal Jacobians in root coordinates -/

namespace Manin
noncomputable section
open Matrix Polynomial
section Jacobian
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Infinite K]

/-- Partial derivatives are linear coefficients on the lines x + T eⱼ. -/
def LayerUcJacobian (f : (ι → K) → ι → K) (x : ι → K) (J : Matrix ι ι K) : Prop :=
  ∀ i j, ∃ p : K[X], (∀ t : K, p.eval t = f (fun a => x a + if a = j then t else 0) i) ∧
    p.coeff 1 = J i j

theorem layerUc_det {h : ι → ℕ} {f : (ι → K) → ι → K} (hf : LayerUcTri h f)
    (x : ι → K) {J : Matrix ι ι K} (hJ : LayerUcJacobian f x J) :
    (∀ i j, h i ≤ h j → J i j = if i = j then 1 else 0) ∧ J.det = 1 := by
  have he (i j : ι) (hij : h i ≤ h j) : J i j = if i = j then 1 else 0 := by
    obtain ⟨p,hp,hd⟩ := hJ i j
    have ep : p = C (f x i) + (if i = j then X else 0) := by
      apply Polynomial.funext
      intro t
      rw [hp,eval_add,eval_C]
      let y (a : ι) := x a + if a = j then t else 0
      have e := hf i y x (fun a ha => by
        have hn : a ≠ j := fun eq => by subst a; omega
        simp only [y,if_neg hn,add_zero])
      rw [show f y i = _ from sub_eq_iff_eq_add.mp e]
      by_cases H : i = j <;> simp only [y, H, if_true, if_false, eval_X, eval_zero] <;> abel
    rw [← hd, ep]
    split <;> simp
  refine ⟨he,?_⟩
  have hb : J.BlockTriangular (fun i => OrderDual.toDual (h i)) := by
    intro i j hij
    change h i < h j at hij
    rw [he i j hij.le, if_neg (fun e => by subst i; omega)]
  rw [hb.det]
  apply Finset.prod_eq_one
  intro a _
  have H : J.toSquareBlock (fun i => OrderDual.toDual (h i)) a = 1 := by
    ext i j
    have e : h i.val = h j.val := i.property.trans j.property.symm
    change J i.val j.val = _
    simp only [he _ _ e.le, Matrix.one_apply,Subtype.val_inj]
  rw [H,det_one]
end Jacobian

section Lines
variable {n : ℕ} {K : Type*} [Field K]

def layerUcCurve (x : LayerUnRoots n 0 → K) (j a : LayerUnRoots n 0) : K[X] :=
  C (x a) + if a = j then X else 0

theorem layerUc_eval (x : LayerUnRoots n 0 → K) (j : LayerUnRoots n 0) (t : K) :
    (evalRingHom t).mapMatrix (layerUnFill (layerUcCurve x j)) =
      layerUnFill (fun a => x a + if a = j then t else 0) := by
  ext a b
  change eval t _ = _
  simp only [layerUnFill,Matrix.of_apply,layerUcCurve]
  split_ifs <;> simp

/-- A matrix polynomial expression over the root entries supplies the partials. -/
theorem layerUc_jac (x : LayerUnRoots n 0 → K) (f : (LayerUnRoots n 0 → K) → LayerMat n K)
    (P : LayerMat n K[X] → LayerMat n K[X])
    (hp : ∀ (t : K) (A : LayerMat n K[X]) (y : LayerUnRoots n 0 → K),
      (evalRingHom t).mapMatrix A = layerUnFill y → (evalRingHom t).mapMatrix (P A) = f y) :
    ∃ J, LayerUcJacobian (fun y => layerUcRead (f y)) x J := by
  let p (i j : LayerUnRoots n 0) := (P (layerUnFill (layerUcCurve x j))) i.val.1 i.val.2
  refine ⟨Matrix.of (fun i j => (p i j).coeff 1),fun i j => ⟨p i j,fun t => ?_,rfl⟩⟩
  exact congrArg (fun m => m i.val.1 i.val.2) (hp t _ _ (layerUc_eval x j t))

theorem layerUc_left_jac (g : LayerUTN n K) (x : LayerUnRoots n 0 → K) :
    ∃ J, LayerUcJacobian (layerUcLeft g) x J := by
  apply layerUc_jac x (fun y => layerUM g * (1 + layerUnFill y) - 1)
    (fun A => C.mapMatrix (layerUM g) * (1 + A) - 1)
  intro t A y h
  rw [map_sub,map_mul,map_add,map_one,h]
  have he : (evalRingHom t).mapMatrix (C.mapMatrix (layerUM g)) = layerUM g := by
    ext i j
    exact eval_C
  rw [he]

theorem layerUc_right_jac (g : LayerUTN n K) (x : LayerUnRoots n 0 → K) :
    ∃ J, LayerUcJacobian (layerUcRight g) x J := by
  apply layerUc_jac x (fun y => (1 + layerUnFill y) * layerUM g - 1)
    (fun A => (1 + A) * C.mapMatrix (layerUM g) - 1)
  intro t A y h
  rw [map_sub,map_mul,map_add,map_one,h]
  have he : (evalRingHom t).mapMatrix (C.mapMatrix (layerUM g)) = layerUM g := by
    ext i j
    exact eval_C
  rw [he]

variable [CharZero K]

theorem layerUc_eval_rat (t : K) (A : LayerMat n K[X]) (p : ℚ[X]) :
    (evalRingHom t).mapMatrix (aeval A p) = aeval ((evalRingHom t).mapMatrix A) p := by
  rw [map_aeval_eq_aeval_map (φ := RingHom.id ℚ) (Subsingleton.elim _ _), Polynomial.map_id]

theorem layerUc_exp_jac (x : LayerUnRoots n 0 → K) :
    ∃ J, LayerUcJacobian layerUcExp x J := by
  apply layerUc_jac x (fun y => IsNilpotent.exp (layerUnFill y) - 1)
    (fun A => aeval A (layerUTNExpPoly n) - 1)
  intro t A y h
  rw [map_sub,map_one,layerUc_eval_rat,h,layerUTN_poly_exp (layerUnFill_band y)]

end Lines
end
end Manin

/-! ### The inverse polynomial and its transport -/

namespace Manin
noncomputable section
open MeasureTheory Matrix Polynomial
section Log
variable {n : ℕ} {K : Type*} [Field K] [CharZero K]

def layerUcLog (y : LayerUnRoots n 0 → K) :=
  layerUcRead (aeval (layerUnFill y) (layerUTNLogPoly n))

theorem layerUc_log_val (y : LayerUnRoots n 0 → K) :
    layerUcLog y = layerUcRead (layerUTNLog ((layerUnCoords n 0 K).symm y)).val := by
  rw [← layerUTN_poly_log]
  change _ = layerUcRead (aeval (1 + layerUnFill y - 1) _)
  rw [add_sub_cancel_left]
  rfl

theorem layerUc_log_exp (x : LayerUnRoots n 0 → K) :
    layerUcLog (layerUcExp x) = x := by
  rw [layerUc_log_val, layerUc_exp_val, layerUTN_log_exp]
  exact layerUc_fill _

omit [CharZero K] in
theorem layerUc_lie_read (a : layerUTNLie n K) :
    layerUcLie (layerUcRead a.val) = a := by
  apply Subtype.ext
  ext i j
  change layerUnFill (layerUcRead a.val) i j = a.val i j
  by_cases h : i.val + 1 ≤ j.val
  · exact dif_pos h
  · exact (dif_neg h).trans (a.property i j (by omega)).symm

theorem layerUc_exp_log (x : LayerUnRoots n 0 → K) :
    layerUcExp (layerUcLog x) = x := by
  apply (layerUnCoords n 0 K).symm.injective
  rw [layerUc_exp_val,layerUc_log_val,layerUc_lie_read,layerUTN_exp_log]

theorem layerUc_log : LayerUcTri layerUcHeight (layerUcLog (n := n) (K := K)) := by
  intro i x y h
  have he : ∀ d : ℕ, ∀ j, layerUcHeight j < d → layerUcHeight j < layerUcHeight i →
      layerUcLog x j = layerUcLog y j := by
    intro d
    induction d with
    | zero => exact fun _ hj => False.elim (Nat.not_lt_zero _ hj)
    | succ d ih =>
      intro j hj hji
      have ha := layerUc_exp j (layerUcLog x) (layerUcLog y)
        (fun a ha => ih a (ha.trans_le (Nat.le_of_lt_succ hj)) (ha.trans hji))
      rw [layerUc_exp_log,layerUc_exp_log,h j hji] at ha
      exact sub_right_injective ha
  have ha := layerUc_exp i (layerUcLog x) (layerUcLog y)
    (fun j hj => he _ j hj hj)
  rw [layerUc_exp_log,layerUc_exp_log] at ha
  simpa only [neg_sub] using congrArg Neg.neg ha

theorem layerUc_log_jac (x : LayerUnRoots n 0 → K) :
    ∃ J, LayerUcJacobian layerUcLog x J := by
  apply layerUc_jac x (fun y => aeval (layerUnFill y) (layerUTNLogPoly n))
    (fun A => aeval A (layerUTNLogPoly n))
  intro t A y h
  rw [layerUc_eval_rat,h]

/-- Formal Jacobians of the two translations, exponential and logarithm. -/
theorem layerUc_jacobians (g : LayerUTN n K) (x : LayerUnRoots n 0 → K) :
    ∀ f ∈ [layerUcLeft g,layerUcRight g,layerUcExp,layerUcLog],
      ∃ J, LayerUcJacobian f x J ∧ J.det = 1 := by
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · obtain ⟨J,hJ⟩ := layerUc_left_jac g x
    exact ⟨J,hJ,(layerUc_det (layerUc_left g) x hJ).2⟩
  · obtain ⟨J,hJ⟩ := layerUc_right_jac g x
    exact ⟨J,hJ,(layerUc_det (layerUc_right g) x hJ).2⟩
  · obtain ⟨J,hJ⟩ := layerUc_exp_jac x
    exact ⟨J,hJ,(layerUc_det layerUc_exp x hJ).2⟩
  · obtain ⟨J,hJ⟩ := layerUc_log_jac x
    exact ⟨J,hJ,(layerUc_det layerUc_log x hJ).2⟩

variable [TopologicalSpace K] [IsTopologicalRing K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    [MeasurableSpace (LayerUTN n K)] [BorelSpace (LayerUTN n K)]

theorem layerUc_log_transport (μ : Measure K) [μ.IsAddHaarMeasure] [SigmaFinite μ] :
    (layerUcEntry n μ).map (fun g => layerUcRead (layerUTNLog g).val) = layerUcProduct n μ := by
  let e := layerUcChart n K
  have h : (fun g : LayerUTN n K => layerUcRead (layerUTNLog g).val) = layerUcLog ∘ e := by
    funext g
    rw [Function.comp_apply,layerUc_log_val]
    change _ = layerUcRead (layerUTNLog (e.symm (e g))).val
    rw [MeasurableEquiv.symm_apply_apply]
  have hc : Continuous (layerUcLog (n := n) (K := K)) :=
    layerUc_cont_read.comp ((layerUTNLogPoly n).continuous_aeval.comp layerUc_cont_fill)
  rw [h,layerUcEntry,Measure.map_map (hc.measurable.comp e.measurable) e.symm.measurable]
  have he : (layerUcLog ∘ e) ∘ e.symm = layerUcLog := by
    funext x
    simp
  rw [he]
  exact (layerUc_preserving _ _ μ layerUc_log hc.measurable).map_eq

end Log
end
end Manin

/-! ### Necessity of the factorial condition -/

namespace Manin
noncomputable section
open IsNilpotent
variable {n : ℕ} {K : Type*} [Field K]

/-- The elementary shift detects every coefficient in the truncated exponential. -/
def layerUcShift (n : ℕ) (K : Type*) [Field K] : layerUTNLie n K :=
  ⟨Matrix.of (fun i j => if j.val = i.val + 1 then 1 else 0), by
    intro i j hij
    exact if_neg hij.ne⟩

theorem layerUc_shift_pow (k : ℕ) (i j : Fin n) :
    ((layerUcShift n K).val ^ k) i j = if j.val = i.val + k then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero,Matrix.one_apply,Nat.add_zero]
    simp only [Fin.ext_iff,eq_comm]
  | succ k ih =>
    rw [_root_.pow_succ,Matrix.mul_apply]
    by_cases h : j.val = i.val + (k+1)
    · let t : Fin n := ⟨i.val + k,by omega⟩
      rw [if_pos h, Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
      · rw [ih,if_pos (show t.val = _ from rfl),one_mul]
        exact if_pos (by change j.val = i.val + k + 1; omega)
      · intro b _ hb
        rw [ih,if_neg (show b.val ≠ i.val + k from fun e => hb (Fin.ext e)),zero_mul]
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [ih]
      split
      · rw [one_mul]
        exact if_neg (by omega)
      · rw [zero_mul]

variable [CharZero K]

theorem layerUc_shift_exp (k : ℕ) (hk : k < n) :
    layerUM (layerUTNExp (layerUcShift n K)) ⟨0,by omega⟩ ⟨k,hk⟩ = (k.factorial : K)⁻¹ := by
  rw [layerUTN_exp_val,exp_eq_sum (layerBand_nil (x := (layerUcShift n K).val)
    (layerUcShift n K).property),Matrix.sum_apply,
    Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
  · rw [Matrix.smul_apply,layerUc_shift_pow,if_pos (show k = 0 + k from (zero_add k).symm),
      ← Rat.cast_smul_eq_qsmul K,smul_eq_mul,mul_one,Rat.cast_inv,Rat.cast_natCast]
  · intro b _ hb
    rw [Matrix.smul_apply,layerUc_shift_pow,if_neg (show k ≠ 0 + b by omega),smul_zero]

/-- This is a necessary and sufficient condition for the lattice equivalence,
even though there is no exceptional place for ambient measure transport. -/
theorem layerUc_lattice (O : Subring K) :
    (∀ g : LayerUTN n K, g ∈ layerUTNO n O ↔ ∀ i j, (layerUTNLog g).val i j ∈ O) ↔
      LayerUnDen n O := by
  refine ⟨fun h k hk => ?_,fun hd => layerUn_log_iff hd⟩
  have he : layerUTNExp (layerUcShift n K) ∈ layerUTNO n O := by
    apply (h _).mpr
    rw [layerUTN_log_exp]
    intro i j
    simp only [layerUcShift,Matrix.of_apply]
    split
    · exact O.one_mem
    · exact O.zero_mem
  rw [← layerUc_shift_exp k (Finset.mem_range.mp hk)]
  exact he _ _

end
end Manin

/-! §5. At each finite place, the positive trace character pairs the
integer ring with its codifferent. Their reciprocal masses fix the
additive Haar scale. Fourier inversion is checked on these two tests. -/

namespace Manin
noncomputable section
open NumberField IsDedekindDomain MeasureTheory TopologicalSpace
open scoped ENNReal
variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

open Multiplicative in
/-- The different has finite depth even at ramified places. -/
theorem layerUtTrace_different_pow :
    ∃ (π : v.adicCompletionIntegers K) (e : ℕ), π ≠ 0 ∧
      RingHom.ker (IsLocalRing.residue (v.adicCompletionIntegers K)) = Ideal.span {π} ∧
      layerDifferentIdeal v = Ideal.span {π ^ e} := by
  classical
  obtain ⟨π,hπ,hk,hval⟩ := place_uniformizer_valuation v
  have hdvd {a b : v.adicCompletionIntegers K}
      (h : Valued.v b.val ≤ Valued.v a.val) (ha : a ≠ 0) : a ∣ b := by
    have h0 : a.val ≠ 0 := fun hz => ha (Subtype.ext hz)
    have hi : b.val / a.val ∈ v.adicCompletionIntegers K := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, Valuation.map_div,
        div_le_one₀ (lt_of_le_of_ne (WithZero.zero_le _)
          ((Valuation.ne_zero_iff _).mpr h0).symm)]
      exact h
    exact ⟨⟨_,hi⟩, Subtype.ext (mul_div_cancel₀ _ h0).symm⟩
  have hpow (a : v.adicCompletionIntegers K) (ha : a ≠ 0) :
      ∃ n : ℕ, π ^ n ∣ a ∧ a ∣ π ^ n := by
    have ha0 : a.val ≠ 0 := fun hz => ha (Subtype.ext hz)
    have hv0 : Valued.v a.val ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
    obtain ⟨z,hz⟩ : ∃ z : ℤ, Valued.v a.val = ofAdd z :=
      Option.ne_none_iff_exists'.mp hv0
    have hz' : z ≤ 0 := by
      have h : Valued.v a.val ≤ 1 := a.property
      rwa [hz, WithZero.coe_le_one, ← ofAdd_zero, ofAdd_le] at h
    have heq : Valued.v ((π ^ (-z).toNat : v.adicCompletionIntegers K).val) =
        Valued.v a.val := by
      change Valued.v (π.val ^ (-z).toNat) = _
      rw [map_pow, hval, ← WithZero.coe_pow, ← ofAdd_nsmul, hz,
        nsmul_eq_mul, mul_neg_one, Int.toNat_of_nonneg (neg_nonneg.mpr hz'), neg_neg]
    exact ⟨_, hdvd heq.ge (pow_ne_zero _ hπ), hdvd heq.le ha⟩
  have hex : ∃ n : ℕ, π ^ n ∈ layerDifferentIdeal v := by
    obtain ⟨a,ha,ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (numberField_different_ne_bot K)
    let b := algebraMap (𝓞 K) (v.adicCompletionIntegers K) a
    have hb : b ≠ 0 := by
      have hn : (a : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha0
      have hn' : b.val ≠ 0 := (map_ne_zero (algebraMap K (v.adicCompletion K))).mpr hn
      exact fun h => hn' (congrArg Subtype.val h)
    obtain ⟨n,_,c,hc⟩ := hpow b hb
    exact ⟨n, hc.symm ▸ Ideal.mul_mem_right c _ (show b ∈ layerDifferentIdeal v from
      layer_hdiff v a ha)⟩
  refine ⟨π, Nat.find hex, hπ, hk, le_antisymm ?_
    ((Ideal.span_singleton_le_iff_mem _).mpr (Nat.find_spec hex))⟩
  intro a ha
  rw [Ideal.mem_span_singleton]
  by_cases hz : a = 0
  · exact hz ▸ dvd_zero _
  obtain ⟨n,hn,c,hc⟩ := hpow a hz
  have hmem : π ^ n ∈ layerDifferentIdeal v := by
    rw [hc]
    exact Ideal.mul_mem_right c _ ha
  exact (pow_dvd_pow π (Nat.find_min' hex hmem)).trans hn

/-- The cardinality of the completed different quotient. -/
def layerUtTraceNorm : ℕ := Nat.card (↥(v.adicCompletionIntegers K) ⧸ layerDifferentIdeal v)

theorem layerUtTraceNorm_pow :
    ∃ e : ℕ, layerDifferentIdeal v = IsLocalRing.maximalIdeal _ ^ e ∧
      layerUtTraceNorm v = Ideal.absNorm v.asIdeal ^ e := by
  obtain ⟨π,e,hπ,hk,he⟩ := layerUtTrace_different_pow v
  refine ⟨e, ?_, ?_⟩
  · rw [← IsLocalRing.ker_residue, hk, Ideal.span_singleton_pow, he]
  · rw [layerUtTraceNorm, he, layerUn_digit_card e hπ IsLocalRing.residue_surjective hk,
      place_residue_card]

theorem layerUtTraceNorm_ne_zero : layerUtTraceNorm v ≠ 0 := by
  obtain ⟨e,_,he⟩ := layerUtTraceNorm_pow v
  rw [he]
  exact pow_ne_zero _ (Ideal.absNorm_ne_zero_of_nonZeroDivisors
    ⟨_,mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)

theorem layerUtTraceNorm_good (hv : ¬ differentIdeal ℤ (𝓞 K) ≤ v.asIdeal) :
    layerUtTraceNorm v = 1 := by
  have h : (1 : v.adicCompletionIntegers K) ∈ layerDifferentIdeal v :=
    (layer_separation_iff_one v).mp ((layer_separation_iff v).mpr hv)
  rw [layerUtTraceNorm, (Ideal.eq_top_iff_one _).mpr h]
  exact Nat.card_unique

/-- The positive local Haar factor for the trace character. -/
def layerUtTraceScale : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (layerUtTraceNorm v))⁻¹

theorem layerUtTraceScale_ne_zero : layerUtTraceScale v ≠ 0 := by
  have h := Nat.pos_of_ne_zero (layerUtTraceNorm_ne_zero v)
  exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < (Real.sqrt (layerUtTraceNorm v))⁻¹)).ne'

theorem layerUtTraceScale_ne_top : layerUtTraceScale v ≠ ⊤ := ENNReal.ofReal_ne_top

theorem layerUtTraceScale_good (hv : ¬ differentIdeal ℤ (𝓞 K) ≤ v.asIdeal) :
    layerUtTraceScale v = 1 := by
  simp [layerUtTraceScale, layerUtTraceNorm_good v hv]

theorem layerUtTrace_open : IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
  Valued.valuationSubring_isOpen _

theorem layerUtTrace_compact : IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
  isCompact_iff_compactSpace.mpr (place_integer_compact v)

theorem layerUtTrace_locallyCompact : LocallyCompactSpace (v.adicCompletion K) :=
  (layerUtTrace_compact v).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((layerUtTrace_open v).mem_nhds (zero_mem _))

def layerUtTraceBox : PositiveCompacts (v.adicCompletion K) :=
  ⟨⟨v.adicCompletionIntegers K, layerUtTrace_compact v⟩, ⟨0, mem_interior_iff_mem_nhds.mpr
    ((layerUtTrace_open v).mem_nhds (zero_mem _))⟩⟩

/-- For a generator d of the different, the trace annihilator is d⁻¹ O. -/
theorem layerUtTrace_codifferent {d : v.adicCompletionIntegers K}
    (hd : layerDifferentIdeal v = Ideal.span {d}) (x : v.adicCompletion K) :
    x ∈ layerCodifferent v ↔ d.val * x ∈ v.adicCompletionIntegers K := by
  rw [← layer_codifferent_inverse]
  constructor
  · intro hx
    have h : d ∈ layerDifferentIdeal v := hd.symm ▸ Ideal.subset_span (Set.mem_singleton d)
    rw [mul_comm]
    exact hx d.val h
  · intro hx y hy
    obtain ⟨hy',h⟩ := (layer_different_set v _).mp hy
    rw [layer_different_completion, hd, Ideal.mem_span_singleton] at h
    obtain ⟨c,hc⟩ := h
    have he : y = d.val * c.val := congrArg Subtype.val hc
    rw [he, ← mul_assoc, mul_comm x]
    exact mul_mem hx c.property

theorem layerUtTrace_dual_open : IsOpen (layerCodifferent v) := by
  obtain ⟨π,e,_,_,he⟩ := layerUtTrace_different_pow v
  have h : layerCodifferent v = (fun x => (π ^ e).val * x) ⁻¹'
      (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    Set.ext (layerUtTrace_codifferent v he)
  rw [h]
  exact (layerUtTrace_open v).preimage (continuous_const.mul continuous_id)

theorem layerUtTrace_annihilator (x : v.adicCompletion K) :
    (∀ t ∈ v.adicCompletionIntegers K, layerTraceCharacter v (t * x) = 1) ↔
    x ∈ layerCodifferent v := by
  rw [layer_annihilator, layer_codifferent_inverse]

theorem layerUtTrace_annihilator_dual (x : v.adicCompletion K) :
    (∀ t ∈ layerCodifferent v, layerTraceCharacter v (t * x) = 1) ↔
    x ∈ v.adicCompletionIntegers K := by
  constructor
  · intro h
    obtain ⟨π,e,hπ,_,he⟩ := layerUtTrace_different_pow v
    let d := (π ^ e).val
    have hd : d ≠ 0 := fun h => pow_ne_zero e hπ (Subtype.ext h)
    have hx : x / d ∈ layerCodifferent v := by
      apply (layerUtTrace_annihilator v _).mp
      intro t ht
      rw [← mul_div_assoc, ← div_mul_eq_mul_div]
      apply h
      rw [layerUtTrace_codifferent v he, mul_div_cancel₀ _ hd]
      exact ht
    rw [layerUtTrace_codifferent v he, mul_div_cancel₀ _ hd] at hx
    exact hx
  · intro hx t ht
    rw [mul_comm]
    exact (layerUtTrace_annihilator v t).mpr ht x hx

theorem layerUtTraceScale_normalization :
    layerUtTraceScale v * ((layerUtTraceNorm v : ℝ≥0∞) * layerUtTraceScale v) = 1 := by
  have h : (0 : ℝ) < layerUtTraceNorm v := by
    exact_mod_cast Nat.pos_of_ne_zero (layerUtTraceNorm_ne_zero v)
  rw [layerUtTraceScale, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul h.le,
    ← ENNReal.ofReal_mul (by positivity), mul_left_comm, ← sq, inv_pow, Real.sq_sqrt h.le,
    mul_inv_cancel₀ h.ne', ENNReal.ofReal_one]

variable [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)]

def layerUtTraceHaar : Measure (v.adicCompletion K) :=
  layerUtTraceScale v • Measure.addHaarMeasure (layerUtTraceBox v)

theorem layerUtTraceHaar_isAddHaar : (layerUtTraceHaar v).IsAddHaarMeasure := by
  haveI := layerUtTrace_locallyCompact v
  exact Measure.IsAddHaarMeasure.smul (Measure.addHaarMeasure (layerUtTraceBox v))
    (layerUtTraceScale_ne_zero v) (layerUtTraceScale_ne_top v)

theorem layerUtTraceHaar_mass :
    layerUtTraceHaar v (v.adicCompletionIntegers K) = layerUtTraceScale v := by
  have h : Measure.addHaarMeasure (layerUtTraceBox v) (v.adicCompletionIntegers K) = 1 :=
    Measure.addHaarMeasure_self
  rw [layerUtTraceHaar, Measure.smul_apply, smul_eq_mul, h, mul_one]

/-- Representatives of O/dO give disjoint translates covering d⁻¹O. -/
theorem layerUtTrace_dual_mass (μ : Measure (v.adicCompletion K)) [μ.IsAddLeftInvariant] :
    μ (layerCodifferent v) = (layerUtTraceNorm v : ℝ≥0∞) * μ (v.adicCompletionIntegers K) := by
  obtain ⟨π,e,hπ,_,he⟩ := layerUtTrace_different_pow v
  let d := π ^ e
  have hd : d.val ≠ 0 := fun h => pow_ne_zero e hπ (Subtype.ext h)
  let Q := ↥(v.adicCompletionIntegers K) ⧸ layerDifferentIdeal v
  letI : Finite Q := Nat.finite_of_card_ne_zero (layerUtTraceNorm_ne_zero v)
  letI := Fintype.ofFinite Q
  let q := Ideal.Quotient.mk (layerDifferentIdeal v)
  let s := fun b : Q => {x : v.adicCompletion K | ∃ h : d.val * x ∈ v.adicCompletionIntegers K,
      q ⟨d.val * x,h⟩ = b}
  have hs (b : Q) : ∃ y : v.adicCompletion K,
      s b = (fun x => y + x) ⁻¹' (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨-(a.val / d.val),?_⟩
    ext x
    rw [Set.mem_preimage, neg_add_eq_sub]
    have hmul : d.val * (x - a.val / d.val) = d.val * x - a.val := by
      rw [mul_sub, mul_div_cancel₀ _ hd]
    constructor
    · rintro ⟨hx,hq⟩
      rw [show q = Ideal.Quotient.mk (layerDifferentIdeal v) from rfl, Ideal.Quotient.eq, he,
        Ideal.mem_span_singleton] at hq
      obtain ⟨c,hc⟩ := hq
      have hc' : d.val * x - a.val = d.val * c.val := congrArg Subtype.val hc
      rw [mul_left_cancel₀ hd (hmul.trans hc')]
      exact c.property
    · intro hx
      have h : d.val * x ∈ v.adicCompletionIntegers K := by
        have hm := mul_mem d.property hx
        rw [hmul] at hm
        simpa only [sub_add_cancel] using add_mem hm a.property
      refine ⟨h, Ideal.Quotient.eq.mpr ?_⟩
      rw [he, Ideal.mem_span_singleton]
      exact ⟨⟨_,hx⟩,Subtype.ext hmul.symm⟩
  have hdis : (↑(Finset.univ : Finset Q) : Set Q).PairwiseDisjoint s := by
    intro a _ b _ hab
    apply Set.disjoint_left.mpr
    rintro x ⟨_,ha⟩ ⟨_,hb⟩
    exact hab (ha.symm.trans hb)
  have hmeas (b : Q) (_ : b ∈ Finset.univ) : MeasurableSet (s b) := by
    obtain ⟨y,hy⟩ := hs b
    rw [hy]
    exact (layerUtTrace_open v).measurableSet.preimage (measurable_const_add y)
  have hu : (⋃ b ∈ Finset.univ, s b) = layerCodifferent v := by
    ext x
    rw [layerUtTrace_codifferent v he]
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, s, Set.mem_setOf_eq]
    exact ⟨fun ⟨_,h,_⟩ => h, fun h => ⟨_,h,rfl⟩⟩
  have hm (b : Q) : μ (s b) = μ (v.adicCompletionIntegers K) := by
    obtain ⟨y,hy⟩ := hs b
    rw [hy, measure_preimage_add]
  rw [← hu, measure_biUnion_finset hdis hmeas]
  simp only [hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, layerUtTraceNorm,
    Nat.card_eq_fintype_card]
  rfl

theorem layerUtTraceHaar_reciprocal :
    layerUtTraceHaar v (v.adicCompletionIntegers K) * layerUtTraceHaar v (layerCodifferent v) =
      1 := by
  haveI := layerUtTraceHaar_isAddHaar v
  rw [layerUtTrace_dual_mass v, layerUtTraceHaar_mass, layerUtTraceScale_normalization]

/-- Fourier transform with the positive trace character. -/
def layerUtTraceFourier (f : v.adicCompletion K → ℂ) (x : v.adicCompletion K) : ℂ :=
  ∫ t, f t * layerTraceCharacter v (t * x) ∂layerUtTraceHaar v

/-- Translation in a lattice kills each nontrivial character. -/
theorem layerUtTraceFourier_indicator (A B : Set (v.adicCompletion K)) (hm : MeasurableSet A)
    (ha : ∀ a ∈ A, ∀ y, a + y ∈ A ↔ y ∈ A)
    (hb : ∀ x, (∀ t ∈ A, layerTraceCharacter v (t * x) = 1) ↔ x ∈ B)
    (c : ℂ) (x : v.adicCompletion K) :
    layerUtTraceFourier v (A.indicator fun _ => c) x =
      B.indicator (fun _ => c * (layerUtTraceHaar v).real A) x := by
  let μ := layerUtTraceHaar v
  haveI : μ.IsAddHaarMeasure := layerUtTraceHaar_isAddHaar v
  let f := fun t => layerTraceCharacter v (t * x)
  have h : layerUtTraceFourier v (A.indicator fun _ => c) x = c * ∫ t in A, f t ∂μ := by
    rw [layerUtTraceFourier, ← integral_const_mul, ← integral_indicator hm]
    exact congrArg (fun g => ∫ t, g t ∂μ) (funext fun t =>
      (Set.indicator_mul_left A (fun _ => c) f).symm)
  rw [h]
  by_cases hx : x ∈ B
  · have he : Set.EqOn f (fun _ => 1) A := fun t ht => (hb x).mpr hx t ht
    rw [Set.indicator_of_mem hx, setIntegral_congr_fun hm he, setIntegral_const,
      Complex.real_smul, mul_one]
  · rw [Set.indicator_of_not_mem hx]
    have hn := mt (hb x).mp hx
    push_neg at hn
    obtain ⟨a,ha',hne⟩ := hn
    have hp := (measurePreserving_add_left μ a).restrict_preimage_emb
      (measurableEmbedding_addLeft a) A
    rw [show (fun y => a + y) ⁻¹' A = A from Set.ext (ha a ha')] at hp
    have ht := hp.integral_comp (measurableEmbedding_addLeft a) f
    have he : ∀ y, f (a + y) = f a * f y := by
      intro y
      simp only [f, add_mul, AddChar.map_add_eq_mul]
    simp_rw [he] at ht
    rw [integral_const_mul] at ht
    have hz := (mul_eq_zero.mp (show (f a - 1) * (∫ t in A, f t ∂μ) = 0 by
      rw [sub_mul, one_mul, ht, sub_self])).resolve_left (sub_ne_zero.mpr hne)
    rw [hz, mul_zero]

theorem layerUtTraceFourier_box (c : ℂ) :
    layerUtTraceFourier v ((v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator
      fun _ => c) = (layerCodifferent v).indicator
        (fun _ => c * (layerUtTraceHaar v).real (v.adicCompletionIntegers K)) := by
  funext x
  refine layerUtTraceFourier_indicator v _ _ (layerUtTrace_open v).measurableSet ?_
    (layerUtTrace_annihilator v) _ _
  intro a ha y
  refine ⟨fun h => ?_, add_mem ha⟩
  simpa only [neg_add_cancel_left] using add_mem (neg_mem ha) h

theorem layerUtTraceFourier_dual (c : ℂ) :
    layerUtTraceFourier v ((layerCodifferent v).indicator fun _ => c) =
      (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator
        (fun _ => c * (layerUtTraceHaar v).real (layerCodifferent v)) := by
  funext x
  refine layerUtTraceFourier_indicator v _ _ (layerUtTrace_dual_open v).measurableSet ?_
    (layerUtTrace_annihilator_dual v) _ _
  obtain ⟨π,e,_,_,he⟩ := layerUtTrace_different_pow v
  intro a ha y
  simp only [layerUtTrace_codifferent v he, mul_add] at ha ⊢
  refine ⟨fun h => ?_, add_mem ha⟩
  simpa only [neg_add_cancel_left] using add_mem (neg_mem ha) h

/-- Fourier inversion on the two lattice tests, with all constants evaluated. -/
theorem layerUtTraceFourier_inversion (c : ℂ) :
    let A := (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator fun _ => c
    let B := (layerCodifferent v).indicator fun _ => c
    layerUtTraceFourier v (layerUtTraceFourier v A) = A ∧
      layerUtTraceFourier v (layerUtTraceFourier v B) = B := by
  have h : (layerUtTraceHaar v).real (v.adicCompletionIntegers K) *
      (layerUtTraceHaar v).real (layerCodifferent v) = 1 := by
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_mul, layerUtTraceHaar_reciprocal,
      ENNReal.toReal_one]
  have h' := (mul_comm _ _).trans h
  dsimp only
  rw [layerUtTraceFourier_box, layerUtTraceFourier_dual, layerUtTraceFourier_dual,
    layerUtTraceFourier_box]
  simp only [mul_assoc, ← Complex.ofReal_mul, h, h', Complex.ofReal_one, mul_one, and_self]

end
end Manin

/-! ### Finite completions and the comparison with subgroup-normalized Haar -/

namespace Manin
noncomputable section
open NumberField IsDedekindDomain MeasureTheory TopologicalSpace
open scoped ENNReal Uniformity
attribute [local instance] layerUTNChar
variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- Countable dense subfield argument as in unitaryAdic_countable, in any universe. -/
local instance layerUc_countable (v : HeightOneSpectrum (𝓞 K)) :
    SecondCountableTopology (v.adicCompletion K) := by
  haveI : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  haveI : Countable (WithVal (v.valuation K)) := (WithVal.equiv _).injective.countable
  haveI : SeparableSpace (v.adicCompletion K) :=
    ⟨Set.range ((↑) : WithVal (v.valuation K) → v.adicCompletion K),
      Set.countable_range _, UniformSpace.Completion.denseRange_coe⟩
  haveI : Countable (WithZero (Multiplicative ℤ))ˣ :=
    by
      haveI : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
      exact WithZero.unitsWithZeroEquiv.injective.countable
  haveI : (𝓤 (v.adicCompletion K)).IsCountablyGenerated :=
    (Valued.hasBasis_uniformity (v.adicCompletion K) (WithZero (Multiplicative ℤ))).isCountablyGenerated
  exact UniformSpace.secondCountable_of_separable _

variable (n : ℕ)

def layerUcPrime : ℕ := ringChar (IsLocalRing.ResidueField (v.adicCompletionIntegers K))

theorem layerUc_coeff (i : ℕ) :
    ((i.factorial : v.adicCompletion K)⁻¹ ∈ v.adicCompletionIntegers K) ↔ i < layerUcPrime v := by
  let O := v.adicCompletionIntegers K
  letI := placeResidueFintype v
  have hp : Nat.Prime (layerUcPrime v) := CharP.prime_ringChar (IsLocalRing.ResidueField O)
  have h : ((i.factorial : v.adicCompletion K)⁻¹ ∈ O) ↔ IsUnit (i.factorial : O) := by
    rw [isUnit_iff_exists_inv]
    constructor
    · intro hi
      refine ⟨⟨_,hi⟩,Subtype.ext ?_⟩
      change ((i.factorial : O) : v.adicCompletion K) * (i.factorial : v.adicCompletion K)⁻¹ = 1
      rw [show ((i.factorial : O) : v.adicCompletion K) = (i.factorial : v.adicCompletion K)
        from map_natCast O.toSubring.subtype _,mul_inv_cancel₀ (by exact_mod_cast i.factorial_ne_zero)]
    · rintro ⟨b,hb⟩
      have he := congrArg O.toSubring.subtype hb
      rw [map_mul,map_natCast,map_one] at he
      rw [inv_eq_of_mul_eq_one_right he]
      exact b.property
  have hf : ∀ k, layerUcPrime v ∣ k.factorial ↔ layerUcPrime v ≤ k := by
    intro k
    induction k with
    | zero => simp [hp.not_dvd_one,hp.ne_zero]
    | succ k ih =>
      rw [Nat.factorial_succ,hp.dvd_mul,ih]
      exact ⟨fun ha => ha.elim (fun hd => Nat.le_of_dvd (Nat.succ_pos _) hd)
        (fun hl => hl.trans (Nat.le_succ _)),
        fun hl => (Nat.eq_or_lt_of_le hl).imp (fun hh => dvd_of_eq hh) Nat.le_of_lt_succ⟩
  rw [h,← IsLocalRing.residue_ne_zero_iff_isUnit,map_natCast,Ne,ringChar.spec]
  exact (not_congr (hf i)).trans not_le

theorem layerUc_factorial :
    LayerUnDen n (v.adicCompletionIntegers K).toSubring ↔ n ≤ layerUcPrime v := by
  constructor
  · intro h
    by_contra! hn
    exact (lt_irrefl _) ((layerUc_coeff v _).mp (h _ (Finset.mem_range.mpr hn)))
  · exact fun h i hi => (layerUc_coeff v i).mpr ((Finset.mem_range.mp hi).trans_le h)

theorem layerUc_exceptions :
    {w : HeightOneSpectrum (𝓞 K) | differentIdeal ℤ (𝓞 K) ≤ w.asIdeal ∨
      layerUcPrime w < n}.Finite := by
  simpa only [layerUnBad,layerUc_factorial,not_le] using (layerUn_bad_finite (K := K) n)

variable [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)]

theorem layerUc_unique (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure]
    (hm : μ (v.adicCompletionIntegers K) = layerUtTraceScale v) :
    μ = layerUtTraceHaar v := by
  haveI := layerUtTrace_locallyCompact v
  have h : μ (layerUtTraceBox v) = layerUtTraceScale v := hm
  rw [Measure.addHaarMeasure_unique μ (layerUtTraceBox v),h]
  rfl

variable [MeasurableSpace (LayerUTN n (v.adicCompletion K))]
    [BorelSpace (LayerUTN n (v.adicCompletion K))]

local instance layerUc_groupCountable :
    SecondCountableTopology (LayerUTN n (v.adicCompletion K)) :=
  (show LayerUTN n (v.adicCompletion K) ≃ₜ (LayerUnRoots n 0 → v.adicCompletion K)
    from layerUnHomeo n 0 _).secondCountableTopology

attribute [local instance] layerUtTrace_locallyCompact layerUtTraceHaar_isAddHaar
  layerUn_locallyCompact

theorem layerUc_mass :
    layerUcEntry n (layerUtTraceHaar v) (layerUTNSubgroup n v) =
      layerUtTraceScale v ^ n.choose 2 :=
  (layerUc_box (n := n) (layerUtTraceHaar v) (v.adicCompletionIntegers K).toSubring).trans
    (congrArg (· ^ n.choose 2) (layerUtTraceHaar_mass v))

theorem layerUc_comparison :
    layerUcEntry n (layerUtTraceHaar v) =
      layerUtTraceScale v ^ n.choose 2 • Measure.haarMeasure (layerUnBox v n) := by
  haveI := layerUc_sigma (n := n) (layerUtTraceHaar v)
  haveI := (layerUc_both (n := n) (layerUtTraceHaar v)).1
  have h : layerUcEntry n (layerUtTraceHaar v) (layerUnBox v n) =
      layerUtTraceScale v ^ n.choose 2 := layerUc_mass v n
  rw [Measure.haarMeasure_unique (layerUcEntry n (layerUtTraceHaar v)) (layerUnBox v n),h]

theorem layerUc_haar :
    (layerUcEntry n (layerUtTraceHaar v)).IsHaarMeasure ∧
      (layerUcEntry n (layerUtTraceHaar v)).IsMulRightInvariant := by
  refine ⟨?_,(layerUc_both (n := n) (layerUtTraceHaar v)).2⟩
  rw [layerUc_comparison]
  exact Measure.IsHaarMeasure.smul _ (pow_ne_zero _ (layerUtTraceScale_ne_zero v))
    (ENNReal.pow_ne_top (layerUtTraceScale_ne_top v))

theorem layerUc_normalized (ν : Measure (LayerUTN n (v.adicCompletion K))) [ν.IsHaarMeasure]
    (hν : ν (layerUTNSubgroup n v) = 1) :
    layerUcEntry n (layerUtTraceHaar v) = layerUtTraceScale v ^ n.choose 2 • ν := by
  have h : ν (layerUnBox v n) = 1 := hν
  rw [layerUc_comparison,Measure.haarMeasure_unique ν (layerUnBox v n),h,one_smul]

theorem layerUc_transport :
    (layerUcProduct n (layerUtTraceHaar v)).map (fun x => layerUTNExp (layerUcLie x)) =
        layerUtTraceScale v ^ n.choose 2 • Measure.haarMeasure (layerUnBox v n) ∧
    (layerUcEntry n (layerUtTraceHaar v)).map (fun g => layerUcRead (layerUTNLog g).val) =
      layerUcProduct n (layerUtTraceHaar v) :=
  ⟨(layerUc_exp_transport (n := n) (layerUtTraceHaar v)).trans (layerUc_comparison v n),
    layerUc_log_transport _⟩

theorem layerUc_good (hv : ¬ differentIdeal ℤ (𝓞 K) ≤ v.asIdeal) :
    layerUcEntry n (layerUtTraceHaar v) = Measure.haarMeasure (layerUnBox v n) := by
  rw [layerUc_comparison,layerUtTraceScale_good v hv,one_pow,one_smul]

end
end Manin

/-! ### Uniqueness from the lattice pair -/

namespace Manin
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open scoped ENNReal
variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)]

/-- Even the reciprocal-mass test on the two lattices determines the Haar measure. -/
theorem layerUc_reciprocal (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure] :
    μ (v.adicCompletionIntegers K) * μ (layerCodifferent v) = 1 ↔ μ = layerUtTraceHaar v := by
  constructor
  · intro hm
    apply layerUc_unique v
    rw [layerUtTrace_dual_mass v, mul_left_comm, ← sq] at hm
    have ha := layerUtTraceScale_normalization v
    rw [mul_left_comm, ← sq] at ha
    have h := (ENNReal.mul_right_inj
      (show (layerUtTraceNorm v : ℝ≥0∞) ≠ 0 by exact_mod_cast layerUtTraceNorm_ne_zero v)
      (ENNReal.natCast_ne_top _)).mp (hm.trans ha.symm)
    exact (show StrictMono (fun x : ℝ≥0∞ => x ^ 2) from
      fun _ _ hlt => ENNReal.pow_lt_pow_left hlt (by decide)).injective h
  · rintro rfl
    exact layerUtTraceHaar_reciprocal v

end
end Manin
