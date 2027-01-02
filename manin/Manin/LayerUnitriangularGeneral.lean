import Manin.LayerConductorApplication
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.NoncommRing

/-! §5. The superdiagonal filtration of unitriangular groups in arbitrary size.
The index of a matrix band is its minimal allowed column minus row. -/

namespace Manin
noncomputable section
open Matrix Filter IsDedekindDomain TensorProduct Polynomial
open scoped NumberField
variable {n p q : ℕ} {K F : Type*} [Field K] [Field F]

abbrev LayerMat (n : ℕ) (K : Type*) := Matrix (Fin n) (Fin n) K

def layerBand (n : ℕ) (K : Type*) [Field K] (p : ℕ) : Submodule K (LayerMat n K) where
  carrier := {x | ∀ i j, j.val < i.val + p → x i j = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro x y hx hy i j h
    rw [add_apply, hx i j h, hy i j h, add_zero]
  smul_mem' := by
    intro a x hx i j h
    rw [smul_apply, hx i j h, smul_zero]

variable {x y : LayerMat n K}

theorem layerBand_le (hp : p ≤ q) : layerBand n K q ≤ layerBand n K p :=
  fun _ hx i j h => hx i j (by omega)

theorem layerBand_mul (hx : x ∈ layerBand n K p) (hy : y ∈ layerBand n K q) :
    x * y ∈ layerBand n K (p+q) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k.val < i.val + p
  · rw [hx _ _ hk, zero_mul]
  · rw [hy k j (by omega), mul_zero]

theorem layerBand_one : (1 : LayerMat n K) ∈ layerBand n K 0 := by
  intro i j h
  exact Matrix.one_apply_ne (by intro e; subst j; omega)

theorem layerBand_pow (hx : x ∈ layerBand n K 1) (k : ℕ) :
    x ^ k ∈ layerBand n K k := by
  induction k with
  | zero => rw [pow_zero]; exact layerBand_one
  | succ k ih => rw [pow_succ]; exact layerBand_mul ih hx

theorem layerBand_zero (hx : x ∈ layerBand n K p) (hp : n ≤ p) : x = 0 := by
  ext i j
  exact hx i j (by omega)

theorem layerBand_nil (hx : x ∈ layerBand n K 1) : x ^ n = 0 :=
  layerBand_zero (layerBand_pow hx n) le_rfl

theorem layerBand_geom (g : (LayerMat n K)ˣ) (hg : (g.val - 1) ∈ layerBand n K 1) :
    (g⁻¹).val = ∑ i ∈ Finset.range (n+1), (1-g.val)^i := by
  have hx : 1-g.val ∈ layerBand n K 1 := by simpa using (layerBand n K 1).neg_mem hg
  have h := geom_sum_mul_neg (1-g.val) (n+1)
  rw [sub_sub_cancel, pow_succ, layerBand_nil hx, zero_mul, sub_zero] at h
  calc
    _ = (1 : LayerMat n K) * (g⁻¹).val := (one_mul _).symm
    _ = _ := by nth_rw 1 [← h]; rw [mul_assoc, show g.val * (g⁻¹).val = 1 from g.val_inv, mul_one]

theorem layerBand_inv (g : (LayerMat n K)ˣ) (hg : (g.val - 1) ∈ layerBand n K (p+1)) :
    (g⁻¹).val - 1 ∈ layerBand n K (p+1) := by
  have hx : 1-g.val ∈ layerBand n K (p+1) := by simpa using (layerBand n K _).neg_mem hg
  rw [layerBand_geom g (layerBand_le (by omega) hg), Finset.sum_range_succ', pow_zero,
    add_sub_cancel_right]
  apply Submodule.sum_mem
  intro i _
  rw [pow_succ]
  exact layerBand_le (by omega)
    (layerBand_mul (layerBand_pow (layerBand_le (by omega) hx) i) hx)

def layerUTBand (n : ℕ) (K : Type*) [Field K] (p : ℕ) : Subgroup (LayerMat n K)ˣ where
  carrier := {g | g.val - 1 ∈ layerBand n K (p+1)}
  one_mem' := by change (1 : LayerMat n K) - 1 ∈ layerBand n K (p+1); simp
  mul_mem' := by
    intro g h hg hh
    change g.val * h.val - 1 ∈ layerBand n K (p+1)
    rw [show g.val * h.val - 1 =
      (g.val-1)*(h.val-1) + (g.val-1) + (h.val-1) by noncomm_ring]
    exact Submodule.add_mem _ (Submodule.add_mem _ (layerBand_le (by omega)
      (layerBand_mul (p := p+1) (q := p+1) hg hh)) hg) hh
  inv_mem' := fun {g} hg => layerBand_inv g hg

abbrev LayerUTN (n : ℕ) (K : Type*) [Field K] := ↥(layerUTBand n K 0)

def layerUM (g : LayerUTN n K) : LayerMat n K := g.val.val

theorem layerUM_band (g : LayerUTN n K) : layerUM g - 1 ∈ layerBand n K 1 := g.property

theorem layerUM_zero (g : LayerUTN n K) : layerUM g ∈ layerBand n K 0 := by
  simpa using (layerBand n K 0).add_mem (layerBand_le (by decide : 0 ≤ 1)
    (layerUM_band g)) layerBand_one

theorem layerUM_inj : Function.Injective (layerUM (K := K) (n := n)) :=
  fun _ _ h => Subtype.ext (Units.ext h)

theorem layerUM_mul (g h : LayerUTN n K) : layerUM (g*h) = layerUM g * layerUM h := rfl

theorem layerUM_one : layerUM (1 : LayerUTN n K) = 1 := rfl

def layerUM_mk (x : LayerMat n K) (hx : x ∈ layerBand n K 1) : LayerUTN n K :=
  let h : IsUnit (1+x) := IsNilpotent.isUnit_one_add ⟨n,layerBand_nil hx⟩
  ⟨h.unit, by change (1+x)-1 ∈ layerBand n K 1; simpa using hx⟩

theorem layerUM_mk_eq (hx : x ∈ layerBand n K 1) : layerUM (layerUM_mk x hx) = 1+x := rfl

def layerUTNO (n : ℕ) (O : Subring K) : Subgroup (LayerUTN n K) where
  carrier := {g | ∀ i j, layerUM g i j ∈ O}
  one_mem' := by
    intro i j
    rw [layerUM_one, Matrix.one_apply]
    split
    · exact O.one_mem
    · exact O.zero_mem
  mul_mem' := by
    intro g h hg hh i j
    rw [layerUM_mul, Matrix.mul_apply]
    exact O.sum_mem fun k _ => O.mul_mem (hg _ _) (hh _ _)
  inv_mem' := by
    intro g hg i j
    have ho (a b : Fin n) : (1 : LayerMat n K) a b ∈ O := by
      rw [Matrix.one_apply]
      split
      · exact O.one_mem
      · exact O.zero_mem
    change (g.val⁻¹).val i j ∈ O
    rw [layerBand_geom g.val (layerUM_band g), Matrix.sum_apply]
    refine O.sum_mem fun k _ => ?_
    clear * - k hg ho
    induction k generalizing i j with
    | zero => rw [pow_zero]; exact ho i j
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact O.sum_mem fun a _ => O.mul_mem (ih i a) (O.sub_mem (ho a j) (hg a j))

/-! The Lie algebra and its exact lower central series. -/

def layerUTNLie (n : ℕ) (K : Type*) [Field K] : LieSubalgebra K (LayerMat n K) where
  toSubmodule := layerBand n K 1
  lie_mem' := by
    intro x y hx hy
    rw [LieRing.of_associative_ring_bracket]
    exact layerBand_le (show 1 ≤ 1+1 by decide) ((layerBand n K _).sub_mem
      (layerBand_mul hx hy) (layerBand_mul hy hx))

theorem layerUTN_bracket (a b : layerUTNLie n K) :
    (⁅a,b⁆ : layerUTNLie n K).val = a.val*b.val - b.val*a.val := rfl

def layerUTNLieBand (n : ℕ) (K : Type*) [Field K] (p : ℕ) : LieIdeal K (layerUTNLie n K) where
  carrier := {a | a.val ∈ layerBand n K (p+1)}
  zero_mem' := (layerBand n K _).zero_mem
  add_mem' := fun {x y} hx hy => (layerBand n K (p+1)).add_mem (x := x.val) (y := y.val) hx hy
  smul_mem' := fun r _ hx => (layerBand n K _).smul_mem r hx
  lie_mem := by
    intro a b hb
    change a.val*b.val - b.val*a.val ∈ layerBand n K (p+1)
    exact Submodule.sub_mem _ (layerBand_le (by omega)
      (layerBand_mul (p := 1) (q := p+1) a.property hb))
      (layerBand_le (by omega) (layerBand_mul (p := p+1) (q := 1) hb a.property))

theorem layerBand_std (i j : Fin n) (a : K) (h : i.val + p ≤ j.val) :
    stdBasisMatrix i j a ∈ layerBand n K p := by
  intro r s hrs
  apply Matrix.StdBasisMatrix.apply_of_ne
  rintro ⟨rfl,rfl⟩
  omega

theorem layerBand_induction (hx : x ∈ layerBand n K p) {P : LayerMat n K → Prop}
    (hz : P 0) (ha : ∀ a b, P a → P b → P (a+b))
    (hs : ∀ i j : Fin n, ∀ c : K, i.val+p ≤ j.val → P (stdBasisMatrix i j c)) : P x := by
  have hadd (f : Fin n → LayerMat n K) (h : ∀ i, P (f i)) : P (∑ i, f i) :=
    Finset.sum_induction f P (fun _ _ => ha _ _) hz (fun i _ => h i)
  rw [matrix_eq_sum_stdBasisMatrix x]
  apply hadd
  intro i
  apply hadd
  intro j
  by_cases h : j.val < i.val+p
  · rw [hx _ _ h, stdBasisMatrix_zero]
    exact hz
  exact hs i j _ (by omega)

theorem layerUTN_lie_series (p : ℕ) :
    LieModule.lowerCentralSeries K (layerUTNLie n K) (layerUTNLie n K) p =
      layerUTNLieBand n K p := by
  induction p with
  | zero =>
    rw [LieModule.lowerCentralSeries_zero]
    symm
    apply top_unique
    intro a _
    exact a.property
  | succ p ih =>
    rw [LieModule.lowerCentralSeries_succ, ih]
    refine le_antisymm ((LieSubmodule.lie_le_iff _ _ _).mpr ?_) ?_
    · intro a _ b hb
      change a.val*b.val - b.val*a.val ∈ layerBand n K (p+1+1)
      exact Submodule.sub_mem _ (layerBand_le (by omega)
        (layerBand_mul (p := 1) (q := p+1) a.property hb))
        (layerBand_mul (p := p+1) (q := 1) hb a.property)
    intro x hx
    let D : LieIdeal K (layerUTNLie n K) := ⁅(⊤ : LieIdeal K (layerUTNLie n K)),layerUTNLieBand n K p⁆
    suffices ∃ a : layerUTNLie n K, a ∈ D ∧ a.val = x.val by
      obtain ⟨a,ha,he⟩ := this
      exact (Subtype.ext he : a = x) ▸ ha
    apply layerBand_induction (P := fun X => ∃ a : layerUTNLie n K, a ∈ D ∧ a.val = X) (x := x.val) (p := p+1+1) hx
    · exact ⟨0,D.zero_mem,rfl⟩
    · rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
      exact ⟨a+b,D.add_mem ha hb,rfl⟩
    · intro i j c h
      let k : Fin n := ⟨i.val+1, by omega⟩
      let a : layerUTNLie n K := ⟨stdBasisMatrix i k 1,layerBand_std i k 1 le_rfl⟩
      let b : layerUTNLie n K :=
        ⟨stdBasisMatrix k j c,layerBand_std (p := 1) k j c (by dsimp [k]; omega)⟩
      have hb : b ∈ layerUTNLieBand n K p :=
        layerBand_std (p := p+1) k j c (by dsimp [k]; omega)
      refine ⟨⁅a,b⁆,LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hb,?_⟩
      change stdBasisMatrix i k 1 * stdBasisMatrix k j c -
        stdBasisMatrix k j c * stdBasisMatrix i k 1 = _
      rw [StdBasisMatrix.mul_same, StdBasisMatrix.mul_of_ne _ _ _ _ (by omega),
        sub_zero, one_mul]

theorem layerUTN_lie_depth (p : ℕ) :
    LieModule.lowerCentralSeries K (layerUTNLie n K) (layerUTNLie n K) p = ⊥ ↔ n ≤ p+1 := by
  rw [layerUTN_lie_series]
  constructor
  · intro he
    by_contra! h
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨p+1,h⟩
    let a : layerUTNLie n K :=
      ⟨stdBasisMatrix i j 1,layerBand_std (p := 1) i j 1 (by dsimp [i,j]; omega)⟩
    have ha : a ∈ layerUTNLieBand n K p :=
      layerBand_std (p := p+1) i j 1 (by dsimp [i,j]; omega)
    rw [he, LieSubmodule.mem_bot] at ha
    have h0 : stdBasisMatrix i j (1 : K) i j = 0 := congrArg (fun b => b.val i j) ha
    simp at h0
  · intro h
    apply bot_unique
    intro a ha
    exact (LieSubmodule.mem_bot a).mpr (Subtype.ext (layerBand_zero (x := a.val) ha h))

theorem layerUTN_lie_nilpotent :
    LieModule.IsNilpotent (layerUTNLie n K) (layerUTNLie n K) :=
  (LieModule.isNilpotent_iff K _ _).mpr ⟨n,(layerUTN_lie_depth n).mpr (Nat.le_succ _)⟩

/-! Filtration lifting of the inverse of the finite exponential. -/

open IsNilpotent
section
variable [CharZero K]

theorem layerBand_rat (hx : x ∈ layerBand n K p) (r : ℚ) :
    r • x ∈ layerBand n K p := by
  intro i j h
  rw [smul_apply, hx i j h, smul_zero]

omit [CharZero K] in
theorem layerBand_diff_pow (hx : x ∈ layerBand n K 1) (hy : y ∈ layerBand n K 1)
    (hd : x-y ∈ layerBand n K p) (k : ℕ) :
    x^(k+1) - y^(k+1) ∈ layerBand n K (p+k) := by
  induction k with
  | zero => simpa using hd
  | succ k ih =>
    rw [_root_.pow_succ _ (k+1), _root_.pow_succ _ (k+1),
      show x^(k+1)*x - y^(k+1)*y =
        (x^(k+1)-y^(k+1))*x + y^(k+1)*(x-y) by noncomm_ring]
    exact Submodule.add_mem _ (layerBand_mul (p := p+k) (q := 1) ih hx)
      (layerBand_le (by omega) (layerBand_mul (layerBand_pow hy _) hd))

theorem layerBand_exp_diff (hx : x ∈ layerBand n K 1) (hy : y ∈ layerBand n K 1)
    (hd : x-y ∈ layerBand n K p) :
    exp x - exp y - (x-y) ∈ layerBand n K (p+1) := by
  rw [exp_eq_sum (pow_eq_zero_of_le (show n ≤ n+2 by omega) (layerBand_nil hx)),
    exp_eq_sum (pow_eq_zero_of_le (show n ≤ n+2 by omega) (layerBand_nil hy)),
    ← Finset.sum_sub_distrib, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [zero_add, pow_zero, sub_self, add_zero, pow_one, Nat.factorial_one, Nat.cast_one, inv_one,
    one_smul, add_sub_cancel_right]
  apply Submodule.sum_mem
  intro i _
  rw [← smul_sub]
  exact layerBand_le (by omega) (layerBand_rat (layerBand_diff_pow hx hy hd (i+1)) _)

theorem layerBand_exp (hx : x ∈ layerBand n K 1) : exp x - 1 ∈ layerBand n K 1 := by
  have h := layerBand_exp_diff hx (layerBand n K 1).zero_mem (by simpa using hx : x-0 ∈ layerBand n K 1)
  rw [exp_zero, sub_zero] at h
  simpa using (layerBand n K 1).add_mem (layerBand_le (by decide : 1 ≤ 1+1) h) hx

theorem layerBand_exp_reflect (hx : x ∈ layerBand n K 1) (hy : y ∈ layerBand n K 1)
    (he : exp x - exp y ∈ layerBand n K (p+1)) : x-y ∈ layerBand n K (p+1) := by
  induction p with
  | zero => exact Submodule.sub_mem _ hx hy
  | succ p ih =>
    have h := layerBand_exp_diff hx hy (ih (layerBand_le (by omega) he))
    simpa using (layerBand n K _).sub_mem he h

def layerUTNExp (a : layerUTNLie n K) : LayerUTN n K :=
  layerUM_mk (exp a.val - 1) (layerBand_exp a.property)

theorem layerUTN_exp_val (a : layerUTNLie n K) : layerUM (layerUTNExp a) = exp a.val := by
  rw [layerUTNExp, layerUM_mk_eq, add_sub_cancel]

theorem layerUTN_exp_bijective : Function.Bijective (layerUTNExp (n := n) (K := K)) := by
  constructor
  · intro a b he
    have e : exp a.val - exp b.val ∈ layerBand n K (n+1) := by
      rw [← layerUTN_exp_val, ← layerUTN_exp_val, he, sub_self]
      exact Submodule.zero_mem _
    exact Subtype.ext (sub_eq_zero.mp (layerBand_zero
      (layerBand_exp_reflect a.property b.property e) (by omega)))
  intro g
  have lift (p : ℕ) : ∃ x ∈ layerBand n K 1, layerUM g - exp x ∈ layerBand n K (p+1) := by
    induction p with
    | zero => exact ⟨0,Submodule.zero_mem _,by rw [exp_zero]; exact layerUM_band g⟩
    | succ p ih =>
      obtain ⟨x,hx,he⟩ := ih
      let y := layerUM g - exp x + x
      have hy : y ∈ layerBand n K 1 := Submodule.add_mem _ (layerBand_le (by omega) he) hx
      have hd : y-x ∈ layerBand n K (p+1) := by simpa [y] using he
      refine ⟨y,hy,?_⟩
      convert (layerBand n K _).neg_mem (layerBand_exp_diff hy hx hd) using 1
      dsimp [y]
      abel
  obtain ⟨x,hx,h⟩ := lift n
  refine ⟨⟨x,hx⟩,layerUM_inj ?_⟩
  rw [layerUTN_exp_val]
  exact (sub_eq_zero.mp (layerBand_zero h (by omega))).symm

def layerUTNLog : LayerUTN n K → layerUTNLie n K :=
  (Equiv.ofBijective layerUTNExp layerUTN_exp_bijective).symm

theorem layerUTN_log_exp (a : layerUTNLie n K) : layerUTNLog (layerUTNExp a) = a :=
  (Equiv.ofBijective layerUTNExp layerUTN_exp_bijective).symm_apply_apply a

theorem layerUTN_exp_log (g : LayerUTN n K) : layerUTNExp (layerUTNLog g) = g :=
  (Equiv.ofBijective layerUTNExp layerUTN_exp_bijective).apply_symm_apply g

theorem layerUTN_log_inv (g : LayerUTN n K) : layerUTNLog g⁻¹ = -layerUTNLog g := by
  apply layerUTN_exp_bijective.1
  rw [layerUTN_exp_log]
  apply inv_eq_of_mul_eq_one_left
  apply layerUM_inj
  rw [layerUM_mul, layerUTN_exp_val, layerUM_one]
  conv_rhs => rw [← exp_neg_mul_exp_self (a := (layerUTNLog g).val)
    ⟨n,layerBand_nil (layerUTNLog g).property⟩]
  rw [← layerUTN_exp_val (layerUTNLog g), layerUTN_exp_log]
  rfl

/-! The commuting left and right multiplication operators give a finite BCH
calculation. At degree two the extra term is the commutator. At higher
degrees every error term has at least one further strictly upper factor. -/

def layerLR (x y : LayerMat n K) : Module.End K (LayerMat n K) :=
  LinearMap.mulLeft K x + LinearMap.mulRight K y

omit [CharZero K] in
theorem layerLR_apply (x y z : LayerMat n K) : layerLR x y z = x*z + z*y := rfl

theorem layerLR_product (hx : x ∈ layerBand n K 1) (hy : y ∈ layerBand n K 1) :
    exp x * exp y = ∑ k ∈ Finset.range (2*n+3),
      (k.factorial : ℚ)⁻¹ • ((layerLR x y ^ k) 1) := by
  let L : Module.End K (LayerMat n K) := LinearMap.mulLeft K x
  let R : Module.End K (LayerMat n K) := LinearMap.mulRight K y
  have c : Commute L R := by
    apply LinearMap.ext
    intro z
    exact (mul_assoc x z y).symm
  have lp (k : ℕ) (z : LayerMat n K) : (L^k) z = x^k*z := by
    induction k with
    | zero => rw [pow_zero, pow_zero, one_mul]; rfl
    | succ k ih =>
      rw [_root_.pow_succ', Module.End.mul_apply, ih, _root_.pow_succ', mul_assoc]
      rfl
  have rp (k : ℕ) (z : LayerMat n K) : (R^k) z = z*y^k := by
    induction k with
    | zero => rw [pow_zero, pow_zero, mul_one]; rfl
    | succ k ih =>
      rw [_root_.pow_succ', Module.End.mul_apply, ih, _root_.pow_succ y, ← mul_assoc]
      rfl
  have hl : L ^ n = 0 := LinearMap.ext fun z => by rw [lp,layerBand_nil hx,zero_mul]; rfl
  have hr : R ^ n = 0 := LinearMap.ext fun z => by rw [rp,layerBand_nil hy,mul_zero]; rfl
  have el (z : LayerMat n K) : exp L z = exp x * z := by
    rw [exp_eq_sum hl,exp_eq_sum (layerBand_nil hx),LinearMap.sum_apply,Finset.sum_mul]
    simp only [LinearMap.smul_apply, lp,smul_mul_assoc]
  have er : exp R 1 = exp y := by
    rw [exp_eq_sum hr,exp_eq_sum (layerBand_nil hy),LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, rp,one_mul]
  have hs : (L+R)^(2*n+3) = 0 :=
    c.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero hl hr (by omega)
  change exp x * exp y = ∑ k ∈ Finset.range (2*n+3),
    (k.factorial : ℚ)⁻¹ • (((L+R)^k) 1)
  rw [← el, ← er, ← Module.End.mul_apply, ← exp_add_of_commute c ⟨n,hl⟩ ⟨n,hr⟩,
    exp_eq_sum hs, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]

omit [CharZero K] in
theorem layerLR_tail (hx : x ∈ layerBand n K 1) (hy : y ∈ layerBand n K 1)
    (hc : x*y - y*x ∈ layerBand n K p) (k : ℕ) :
    (layerLR x y ^ (k+3)) 1 - (x+y)^(k+3) ∈ layerBand n K (p+1) := by
  let z := x+y
  have hz : z ∈ layerBand n K 1 := Submodule.add_mem _ hx hy
  have bc (m : ℕ) : z^(m+1)*y - y*z^(m+1) ∈ layerBand n K (p+m) := by
    have h : z*y - y*z ∈ layerBand n K p := by
      convert hc using 1
      dsimp [z]
      noncomm_ring
    induction m with
    | zero => simpa using h
    | succ m ih =>
      rw [_root_.pow_succ z (m+1),
        show z^(m+1)*z*y - y*(z^(m+1)*z) =
          z^(m+1)*(z*y-y*z)+(z^(m+1)*y-y*z^(m+1))*z by noncomm_ring]
      exact Submodule.add_mem _ (layerBand_le (by omega)
        (layerBand_mul (layerBand_pow hz _) h)) (layerBand_mul (p := p+m) (q := 1) ih hz)
  have err (m : ℕ) : (layerLR x y ^ (m+2)) 1 - z^(m+2) ∈ layerBand n K (p+m) := by
    induction m with
    | zero =>
      convert hc using 1
      simp only [zero_add, pow_two, Module.End.mul_apply, layerLR_apply, z]
      noncomm_ring
    | succ m ih =>
      let A := (layerLR x y ^ (m+2)) 1
      rw [_root_.pow_succ' (layerLR x y) (m+2), Module.End.mul_apply,
        layerLR_apply, _root_.pow_succ' z (m+2)]
      change x*A + A*y - z*z^(m+2) ∈ _
      rw [show x*A + A*y - z*z^(m+2) =
        x*(A-z^(m+2)) + (A-z^(m+2))*y + (z^(m+2)*y-y*z^(m+2)) by
          dsimp [z]; noncomm_ring]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (layerBand_le (by omega) (layerBand_mul hx ih)) (layerBand_mul (p := p+m) (q := 1) ih hy))
        (bc (m+1))
  exact layerBand_le (by omega) (err (k+1))

theorem layerLR_congr (hx : x ∈ layerBand n K 1) (hy : y ∈ layerBand n K 1)
    (hc : x*y-y*x ∈ layerBand n K p) :
    exp x * exp y - exp (x+y) - (2:K)⁻¹ • (x*y-y*x) ∈ layerBand n K (p+1) := by
  let t (k : ℕ) := (k.factorial : ℚ)⁻¹ • ((layerLR x y^k) 1) -
    (k.factorial : ℚ)⁻¹ • (x+y)^k
  have h0 : t 0 = 0 := by simp [t]
  have h1 : t 1 = 0 := by simp [t, layerLR_apply]
  have h2 : t 2 = (2:K)⁻¹ • (x*y-y*x) := by
    unfold t
    rw [← smul_sub, ← Rat.cast_smul_eq_qsmul K]
    congr 1
    · norm_num [Nat.factorial]
    · simp only [pow_two, Module.End.mul_apply, layerLR_apply]
      noncomm_ring
  have e := layerBand_nil ((layerBand n K 1).add_mem hx hy)
  rw [layerLR_product hx hy, exp_eq_sum (pow_eq_zero_of_le (show n ≤ 2*n+3 by omega) e),
    ← Finset.sum_sub_distrib]
  change (∑ i ∈ Finset.range (2*n+3), t i) - _ ∈ _
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ',
    h0, h1, h2, add_zero, add_zero, add_sub_cancel_right]
  apply Submodule.sum_mem
  intro i _
  unfold t
  rw [← smul_sub]
  exact layerBand_rat (layerLR_tail hx hy hc i) _

theorem layerUTN_bch (p : ℕ) :
    LayerBCH (layerUTNLog (K := K) (n := n)) ((2:K)⁻¹) p := by
  intro g h hc
  rw [layerUTN_lie_series] at hc ⊢
  let a := layerUTNLog g
  let b := layerUTNLog h
  let z := a+b+(2:K)⁻¹ • ⁅a,b⁆
  have he : z.val - (a.val+b.val) ∈ layerBand n K (p+1+1) := by
    change a.val + b.val + (2:K)⁻¹ • (a.val*b.val - b.val*a.val) - _ ∈ _
    rw [add_sub_cancel_left]
    exact Submodule.smul_mem _ _ hc
  have d := layerBand_exp_diff (x := z.val) z.property
    ((layerBand n K 1).add_mem a.property b.property) he
  have e := layerLR_congr (x := a.val) (y := b.val) (p := p+1+1) a.property b.property hc
  change (layerUTNLog (g*h)).val - z.val ∈ layerBand n K (p+2+1)
  apply layerBand_exp_reflect (layerUTNLog (g*h)).property z.property
  have hm : exp (layerUTNLog (g*h)).val = exp a.val * exp b.val := by
    simp only [a,b,← layerUTN_exp_val, layerUTN_exp_log, layerUM_mul]
  rw [hm]
  convert (layerBand n K _).sub_mem e d using 1
  change _ = _ - (_ - (a.val+b.val+(2:K)⁻¹ • (a.val*b.val-b.val*a.val) - (a.val+b.val)))
  abel

end

/-! Entrywise scalar extension. -/

variable [Algebra K F]

def layerUTNEntry (n : ℕ) (K : Type*) [Field K] (i j : Fin n) :
    layerUTNLie n K →ₗ[K] K where
  toFun x := x.val i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def layerUTNE (K : Type*) [Field K] (i j : Fin n) : layerUTNLie n K :=
  if h : i.val+1 ≤ j.val then ⟨stdBasisMatrix i j 1,layerBand_std i j 1 h⟩ else 0

theorem layerUTNE_val (i j : Fin n) :
    (layerUTNE K i j).val = if i.val+1 ≤ j.val then stdBasisMatrix i j 1 else 0 := by
  unfold layerUTNE
  split <;> rfl

theorem layerUTN_decomp (a : layerUTNLie n K) :
    a = ∑ i, ∑ j, a.val i j • layerUTNE K i j := by
  apply Subtype.ext
  let v : layerUTNLie n K →ₗ[K] LayerMat n K := (layerUTNLie n K).toSubmodule.subtype
  change a.val = v _
  conv_lhs => rw [matrix_eq_sum_stdBasisMatrix a.val]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change stdBasisMatrix i j _ = _ • (layerUTNE K i j).val
  rw [layerUTNE_val]
  split
  · rw [smul_stdBasisMatrix, smul_eq_mul, mul_one]
  · rw [a.property i j (by omega), stdBasisMatrix_zero, zero_smul]

def layerUTNTensor (K F : Type*) [Field K] [Field F] [Algebra K F] :
    layerUTNLie n F →ₗ[F] F ⊗[K] ↥(layerUTNLie n K) where
  toFun a := ∑ i, ∑ j, a.val i j ⊗ₜ[K] layerUTNE K i j
  map_add' a b := by
    change (∑ i, ∑ j, (a.val i j + b.val i j) ⊗ₜ[K] layerUTNE K i j) = _
    simp only [add_tmul, Finset.sum_add_distrib]
  map_smul' t a := by
    change (∑ i, ∑ j, (t * a.val i j) ⊗ₜ[K] layerUTNE K i j) = _
    simp only [RingHom.id_apply, Finset.smul_sum, smul_tmul',smul_eq_mul]

def layerUTNCoeff (K F : Type*) [Field K] [Field F] [Algebra K F] :
    F ⊗[K] ↥(layerUTNLie n K) →ₗ[F] LayerMat n F where
  toFun z := Matrix.of fun i j => layerBaseChange F (layerUTNEntry n K i j) z
  map_add' a b := by ext; simp
  map_smul' t a := by ext; simp

theorem layerUTN_coeff_tmul (t : F) (a : layerUTNLie n K) (i j : Fin n) :
    layerUTNCoeff K F (t ⊗ₜ[K] a) i j = t * algebraMap K F (a.val i j) :=
  layerBaseChange_tmul F (layerUTNEntry n K i j) t a

theorem layerUTN_coeff_band (z : F ⊗[K] ↥(layerUTNLie n K)) :
    layerUTNCoeff K F z ∈ layerBand n F 1 := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | tmul t a =>
    intro i j h
    rw [layerUTN_coeff_tmul,a.property i j h,map_zero,mul_zero]

def layerUTNLineVec (a : layerUTNLie n K) (t : F) : layerUTNLie n F :=
  ⟨layerUTNCoeff K F (t ⊗ₜ[K] a),layerUTN_coeff_band _⟩

theorem layerUTN_tensor_line (a : layerUTNLie n K) (t : F) :
    layerUTNTensor K F (layerUTNLineVec a t) = t ⊗ₜ[K] a := by
  conv_rhs => rw [layerUTN_decomp a]
  change (∑ i, ∑ j, layerUTNCoeff K F (t ⊗ₜ[K] a) i j ⊗ₜ[K] layerUTNE K i j) = _
  simp only [layerUTN_coeff_tmul,tmul_sum,tmul_smul,smul_tmul',Algebra.smul_def,mul_comm]

theorem layerUTN_coeff_tensor (a : layerUTNLie n F) :
    layerUTNCoeff K F (layerUTNTensor K F a) = a.val := by
  change layerUTNCoeff K F (∑ i, ∑ j, a.val i j ⊗ₜ[K] layerUTNE K i j) = _
  conv_rhs => rw [matrix_eq_sum_stdBasisMatrix a.val]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ext r s
  rw [layerUTN_coeff_tmul,layerUTNE_val]
  split
  · simp [stdBasisMatrix]
  · rw [a.property i j (by omega),zero_mul,stdBasisMatrix_zero]; rfl

theorem layerUTN_tensor_bijective : Function.Bijective (layerUTNTensor (n := n) K F) := by
  constructor
  · intro a b e
    apply Subtype.ext
    rw [← layerUTN_coeff_tensor (K := K) a, ← layerUTN_coeff_tensor (K := K) b,e]
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0,map_zero _⟩
  | tmul t a => exact ⟨_,layerUTN_tensor_line a t⟩
  | add _ _ ha hb =>
    obtain ⟨a,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := hb
    exact ⟨a+b,map_add _ _ _⟩

theorem layerUTN_coeff_lie (a b : F ⊗[K] ↥(layerUTNLie n K)) :
    layerUTNCoeff K F ⁅a,b⁆ = ⁅layerUTNCoeff K F a, layerUTNCoeff K F b⁆ := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add _ _ ha hb => rw [add_lie,map_add,ha,hb,map_add,add_lie]
  | tmul t x =>
    induction b using TensorProduct.induction_on with
    | zero => rw [← lie_skew, zero_lie, neg_zero, map_zero, lie_zero]
    | add _ _ ha hb => rw [LieRing.lie_add,map_add,ha,hb,map_add,LieRing.lie_add]
    | tmul s y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, LieRing.of_associative_ring_bracket]
      ext i j
      simp only [layerUTN_coeff_tmul, layerUTN_bracket, Matrix.sub_apply, Matrix.mul_apply,
        map_sub, map_sum, map_mul, mul_sub, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

def layerUTNTransfer (K F : Type*) [Field K] [Field F] [Algebra K F] :
    layerUTNLie n F →ₗ⁅F⁆ F ⊗[K] ↥(layerUTNLie n K) where
  __ := layerUTNTensor K F
  map_lie' := by
    intro a b
    have hin : Function.Injective (layerUTNCoeff (n := n) K F) := by
      intro x y h
      obtain ⟨a,rfl⟩ := layerUTN_tensor_bijective.2 x
      obtain ⟨b,rfl⟩ := layerUTN_tensor_bijective.2 y
      rw [layerUTN_coeff_tensor, layerUTN_coeff_tensor] at h
      rw [show a=b from Subtype.ext h]
    apply hin
    change layerUTNCoeff K F (layerUTNTensor K F ⁅a,b⁆) = layerUTNCoeff K F ⁅layerUTNTensor K F a,layerUTNTensor K F b⁆
    rw [layerUTN_coeff_tensor, layerUTN_coeff_lie, layerUTN_coeff_tensor, layerUTN_coeff_tensor]
    rfl

theorem layerUTN_transfer_series (a : layerUTNLie n F) (p : ℕ) :
    layerUTNTransfer K F a ∈ LieModule.lowerCentralSeries F
      (F ⊗[K] ↥(layerUTNLie n K)) (F ⊗[K] ↥(layerUTNLie n K)) p ↔
        a ∈ LieModule.lowerCentralSeries F (layerUTNLie n F) (layerUTNLie n F) p := by
  have hs : Function.Surjective (layerUTNTransfer (n := n) K F) := layerUTN_tensor_bijective.2
  have hi : Function.Injective (layerUTNTransfer (n := n) K F) := layerUTN_tensor_bijective.1
  rw [← LieIdeal.lowerCentralSeries_map_eq p hs]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := LieIdeal.mem_map_of_surjective hs h
    exact hi (show layerUTNTransfer K F x = layerUTNTransfer K F a from hx) ▸ x.property
  exact fun h => LieIdeal.mem_map (f := layerUTNTransfer K F) h

variable [CharZero F]

def layerUTNLocalLog (K : Type*) [Field K] [Algebra K F] (g : LayerUTN n F) :
    F ⊗[K] ↥(layerUTNLie n K) := layerUTNTransfer K F (layerUTNLog g)

theorem layerUTN_local_bch (p : ℕ) :
    LayerBCH (layerUTNLocalLog (n := n) (F := F) K) ((2:F)⁻¹) p := by
  intro g h hc
  unfold layerUTNLocalLog at *
  rw [← LieHom.map_lie, layerUTN_transfer_series] at hc
  rw [← LieHom.map_lie]
  have htrans := (layerUTN_transfer_series (K := K) _ _).mpr (layerUTN_bch p g h hc)
  change layerUTNTensor K F _ ∈ _ at htrans
  rw [map_sub, map_add, map_add, map_smul] at htrans
  exact htrans

def layerUTNLine (a : layerUTNLie n K) (t : F) : LayerUTN n F :=
  layerUTNExp (layerUTNLineVec a t)

theorem layerUTN_local_line (a : layerUTNLie n K) (t : F) :
    layerUTNLocalLog K (layerUTNLine a t) = t • ((1 : F) ⊗ₜ[K] a) := by
  rw [layerUTNLocalLog,layerUTNLine,layerUTN_log_exp,smul_tmul',smul_eq_mul,mul_one]
  exact layerUTN_tensor_line a t

def layerUTNCoord (g : LayerUTN n F) (i : Fin n × Fin n) := layerUM g i.1 i.2

def layerUTNPoly (a : layerUTNLie n K) (i : Fin n × Fin n) : Polynomial K :=
  ∑ k ∈ Finset.range n, C ((k.factorial:K)⁻¹ * (a.val^k) i.1 i.2) * X^k

omit [CharZero F] in
theorem layerUTN_line_pow (a : layerUTNLie n K) (t : F) (k : ℕ) (i j : Fin n) :
    ((layerUTNLineVec a t).val ^ k) i j = t^k * algebraMap K F ((a.val^k) i j) := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero,Matrix.one_apply,one_mul]
    split <;> simp
  | succ k ih =>
    rw [_root_.pow_succ, _root_.pow_succ, _root_.pow_succ, Matrix.mul_apply,
      Matrix.mul_apply,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [ih, map_mul]
    change _ * layerUTNCoeff K F (t ⊗ₜ[K] a) r j = _
    rw [layerUTN_coeff_tmul]
    ring

theorem layerUTN_aeval (a : layerUTNLie n K) (t : F) (i : Fin n × Fin n) :
    layerUTNCoord (layerUTNLine a t) i = aeval t (layerUTNPoly a i) := by
  rw [layerUTNCoord,layerUTNLine,layerUTN_exp_val,exp_eq_sum (layerBand_nil
    (x := (layerUTNLineVec a t).val) (layerUTNLineVec a t).property),
    Matrix.sum_apply,layerUTNPoly,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.smul_apply, ← Rat.cast_smul_eq_qsmul F, smul_eq_mul,
    layerUTN_line_pow, map_mul, aeval_C, map_mul, map_inv₀, map_natCast,
    map_pow, aeval_X, Rat.cast_inv, Rat.cast_natCast]
  ring

section Group

omit [CharZero F] [Algebra K F]

def layerUTNGBand (n : ℕ) (K : Type*) [Field K] (p : ℕ) : Subgroup (LayerUTN n K) :=
  (layerUTBand n K p).comap (layerUTBand n K 0).subtype

theorem layerUM_ratio (g h : LayerUTN n K) :
    layerUM (g*h⁻¹) - 1 = (layerUM g - layerUM h) * layerUM h⁻¹ := by
  rw [layerUM_mul, sub_mul, ← layerUM_mul h, mul_inv_cancel,layerUM_one]

theorem layerUM_comm (g h : LayerUTN n K) :
    layerUM ⁅g,h⁆ - 1 =
      ((layerUM g-1)*(layerUM h-1)-(layerUM h-1)*(layerUM g-1)) * layerUM (h*g)⁻¹ := by
  rw [show ⁅g,h⁆ = g*h*(h*g)⁻¹ by rw [_root_.mul_inv_rev,←mul_assoc]; rfl,
    layerUM_ratio,layerUM_mul,layerUM_mul]
  congr 1
  noncomm_ring

theorem layerUTN_gle (p : ℕ) :
    _root_.lowerCentralSeries (LayerUTN n K) p ≤ layerUTNGBand n K p := by
  induction p with
  | zero => intro g _; exact layerUM_band g
  | succ p ih =>
    change ⁅_root_.lowerCentralSeries (LayerUTN n K) p, (⊤ : Subgroup _)⁆ ≤ _
    refine Subgroup.commutator_le.mpr ?_
    intro g hg h _
    have gx : layerUM g - 1 ∈ layerBand n K (p+1) := ih hg
    change layerUM ⁅g,h⁆ - 1 ∈ layerBand n K (p+1+1)
    rw [layerUM_comm]
    exact layerBand_mul (p := p+1+1) (q := 0) ((layerBand n K _).sub_mem
      (layerBand_mul gx (layerUM_band h))
      (layerBand_le (by omega) (layerBand_mul (layerUM_band h) gx))) (layerUM_zero _)

theorem layerUTN_transvection (p : ℕ) (i j : Fin n) (c : K) (h : i.val+(p+1) ≤ j.val) :
    ∃ g ∈ _root_.lowerCentralSeries (LayerUTN n K) p,
      layerUM g - 1 = stdBasisMatrix i j c := by
  induction p generalizing j with
  | zero =>
    refine ⟨layerUM_mk _ (layerBand_std i j c h), Subgroup.mem_top _,?_⟩
    rw [layerUM_mk_eq,add_sub_cancel_left]
  | succ p ih =>
    let k : Fin n := ⟨j.val-1,by omega⟩
    have hi : i.val+(p+1) ≤ k.val := by dsimp [k]; omega
    have hj : k.val+1 ≤ j.val := by dsimp [k]; omega
    obtain ⟨g,hg,he⟩ := ih k hi
    let f := layerUM_mk _ (layerBand_std k j (1:K) hj)
    have fe : layerUM f - 1 = stdBasisMatrix k j 1 := add_sub_cancel_left _ _
    refine ⟨⁅g,f⁆,Subgroup.commutator_mem_commutator hg (Subgroup.mem_top f),?_⟩
    rw [layerUM_comm,he,fe,StdBasisMatrix.mul_same,mul_one,
      StdBasisMatrix.mul_of_ne _ _ _ _ (by omega),sub_zero]
    have ef : stdBasisMatrix i j c * layerUM (f*g) = stdBasisMatrix i j c := by
      rw [layerUM_mul, ←mul_assoc, sub_eq_iff_eq_add.mp fe, sub_eq_iff_eq_add.mp he,
        mul_add (stdBasisMatrix i j c), StdBasisMatrix.mul_of_ne _ _ _ _ (by omega),zero_add,mul_one,
        mul_add, StdBasisMatrix.mul_of_ne _ _ _ _ (by omega),zero_add,mul_one]
    calc
      _ = stdBasisMatrix i j c * layerUM (f*g) * layerUM (f*g)⁻¹ := by rw [ef]
      _ = _ := by rw [mul_assoc, ← layerUM_mul,mul_inv_cancel,layerUM_one,mul_one]

theorem layerUTN_group_series (p : ℕ) :
    _root_.lowerCentralSeries (LayerUTN n K) p = layerUTNGBand n K p := by
  let D := _root_.lowerCentralSeries (LayerUTN n K) p
  suffices hd : ∀ k : ℕ, ∀ q : ℕ, p+1 ≤ q → n ≤ q+k →
      ∀ x ∈ layerBand n K q, ∃ g ∈ D, layerUM g - 1 = x by
    refine le_antisymm (layerUTN_gle _) ?_
    intro g hg
    obtain ⟨f,hf,he⟩ := hd n (p+1) le_rfl (by omega) (layerUM g-1) hg
    exact layerUM_inj (sub_left_inj.mp he) ▸ hf
  intro k
  induction k with
  | zero =>
    intro q _ h x hx
    refine ⟨1,D.one_mem,?_⟩
    rw [layerUM_one,sub_self,layerBand_zero hx (by omega)]
  | succ k ih =>
    intro q hp hn x hx
    suffices x ∈ layerBand n K q ∧ ∃ g ∈ D, layerUM g - 1 = x from this.2
    apply layerBand_induction (P := fun a => a ∈ layerBand n K q ∧
      ∃ g ∈ D, layerUM g - 1 = a) hx
    · exact ⟨Submodule.zero_mem _,1,D.one_mem,sub_self 1⟩
    · rintro a b ⟨ha,g,hg,he⟩ ⟨hb,f,hf,ef⟩
      have hab := (layerBand n K q).add_mem ha hb
      let u := layerUM_mk _ (layerBand_le (show 1 ≤ q by omega) hab)
      have hu : layerUM u = 1+(a+b) := rfl
      have hr : layerUM (u*(g*f)⁻¹)-1 ∈ layerBand n K (q+1) := by
        rw [layerUM_ratio,hu,layerUM_mul,sub_eq_iff_eq_add.mp he,sub_eq_iff_eq_add.mp ef,
          show 1+(a+b)-(a+1)*(b+1) = -(a*b) by noncomm_ring]
        exact layerBand_le (by omega) (layerBand_mul
          ((layerBand n K _).neg_mem (layerBand_mul ha hb)) (layerUM_zero _))
      obtain ⟨v,hv,e⟩ := ih (q+1) (by omega) (by omega) _ hr
      have heq : v = u*(g*f)⁻¹ := layerUM_inj (sub_left_inj.mp e)
      rw [heq] at hv
      have hum := D.mul_mem hv (D.mul_mem hg hf)
      rw [inv_mul_cancel_right] at hum
      exact ⟨hab,u,hum,add_sub_cancel_left 1 _⟩
    · intro i j c h
      exact ⟨layerBand_std i j c h,layerUTN_transvection p i j c (by omega)⟩

end Group

theorem layerUTN_log_series (g : LayerUTN n F) (p : ℕ) :
    layerUTNLog g ∈ LieModule.lowerCentralSeries F (layerUTNLie n F) (layerUTNLie n F) p ↔
      g ∈ _root_.lowerCentralSeries (LayerUTN n F) p := by
  rw [layerUTN_group_series,layerUTN_lie_series]
  change (layerUTNLog g).val ∈ layerBand n F (p+1) ↔ layerUM g - 1 ∈ layerBand n F (p+1)
  rw [show layerUM g = exp (layerUTNLog g).val from
    (congrArg layerUM (layerUTN_exp_log g)).symm.trans (layerUTN_exp_val _)]
  constructor
  · intro h
    have hd := layerBand_exp_diff (x := (layerUTNLog g).val) (layerUTNLog g).property
      (layerBand n F 1).zero_mem (by rwa [sub_zero] : (layerUTNLog g).val-0 ∈ layerBand n F (p+1))
    rw [exp_zero, sub_zero] at hd
    simpa using (layerBand n F _).add_mem (layerBand_le (by omega) hd) h
  intro h
  rw [← exp_zero] at h
  simpa using layerBand_exp_reflect (x := (layerUTNLog g).val)
    (layerUTNLog g).property (layerBand n F 1).zero_mem h

theorem layerUTN_group_depth (p : ℕ) :
    _root_.lowerCentralSeries (LayerUTN n F) p = ⊥ ↔ n ≤ p+1 := by
  have h0 : layerUTNLog (1 : LayerUTN n F) = 0 := by
    have h : layerUTNExp (0 : layerUTNLie n F) = 1 := by
      apply layerUM_inj
      rw [layerUTN_exp_val,layerUM_one]
      exact exp_zero
    rw [← h,layerUTN_log_exp]
  rw [← layerUTN_lie_depth (K := F)]
  constructor
  · intro he
    apply bot_unique
    intro a ha
    rw [← layerUTN_log_exp a,layerUTN_log_series,he,Subgroup.mem_bot] at ha
    rw [LieSubmodule.mem_bot,← layerUTN_log_exp a, ha,h0]
  intro he
  apply bot_unique
  intro g hg
  rw [← layerUTN_log_series,he,LieSubmodule.mem_bot] at hg
  rw [Subgroup.mem_bot,← layerUTN_exp_log g,hg, ← h0,layerUTN_exp_log]

theorem layerUTN_line_add (a : layerUTNLie n K) (s t : F) :
    layerUTNLine a (s+t) = layerUTNLine a s * layerUTNLine a t := by
  apply layerUM_inj
  unfold layerUTNLine
  rw [layerUM_mul,layerUTN_exp_val,layerUTN_exp_val,layerUTN_exp_val]
  have e (u : F) : (layerUTNLineVec a u).val = u • (layerUTNLineVec a (1:F)).val := by
    ext i j
    unfold layerUTNLineVec
    simp only [Matrix.smul_apply,layerUTN_coeff_tmul,one_mul,smul_eq_mul]
  have hc : Commute (layerUTNLineVec a s).val (layerUTNLineVec a t).val := by
    rw [e s,e t]
    show _ * _ = _ * _
    rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_comm]
  rw [← exp_add_of_commute hc ⟨n,layerBand_nil (layerUTNLineVec a s).property⟩
    ⟨n,layerBand_nil (layerUTNLineVec a t).property⟩, e (s+t),e s,e t,add_smul]

omit [CharZero F] [Algebra K F] in
theorem layerUTN_shallow {a : layerUTNLie n K} (ha : a ≠ 0) :
    ∃ i j : Fin n, i.val < j.val ∧ a.val i j ≠ 0 ∧ a.val ∈ layerBand n K (j.val-i.val) := by
  classical
  have h : ∃ d : ℕ, ∃ i j : Fin n, a.val i j ≠ 0 ∧ j.val-i.val = d := by
    by_contra! hn
    apply ha
    apply Subtype.ext
    ext i j
    by_contra he
    exact hn _ i j he rfl
  obtain ⟨i,j,hij,he⟩ := Nat.find_spec h
  have hh (r s : Fin n) (hr : a.val r s ≠ 0) : r.val < s.val := by
    by_contra h'
    exact hr (a.property r s (by omega))
  refine ⟨i,j,hh _ _ hij,hij,?_⟩
  intro r s hrs
  by_contra hn
  have := Nat.find_min' h (m := s.val-r.val) ⟨r,s,hn,rfl⟩
  have := hh r s hn
  omega

theorem layerUTN_leading (a : layerUTNLie n K) (t : F) (i j : Fin n)
    (hij : i.val < j.val) (h : a.val ∈ layerBand n K (j.val-i.val)) :
    layerUM (layerUTNLine a t) i j = t * algebraMap K F (a.val i j) := by
  let x := (layerUTNLineVec a t).val
  have hx : x ∈ layerBand n F (j.val-i.val) := by
    intro r s hrs
    change layerUTNCoeff K F (t ⊗ₜ[K] a) r s = 0
    rw [layerUTN_coeff_tmul,h _ _ hrs,map_zero,mul_zero]
  have hd := layerBand_exp_diff (x := x) (layerUTNLineVec a t).property
    (layerBand n F 1).zero_mem (by rwa [sub_zero] : x-0 ∈ layerBand n F (j.val-i.val))
  rw [exp_zero,sub_zero] at hd
  have he := hd i j (by omega)
  rw [Matrix.sub_apply,Matrix.sub_apply,Matrix.one_apply_ne (by omega),sub_zero,
    sub_eq_zero] at he
  rw [layerUTNLine,layerUTN_exp_val,he]
  exact layerUTN_coeff_tmul t a i j

theorem layerUTN_nilpotent : Group.IsNilpotent (LayerUTN n F) :=
  nilpotent_iff_lowerCentralSeries.mpr ⟨n,(layerUTN_group_depth n).mpr (Nat.le_succ n)⟩

/-! Finite completions, using the arithmetic specialization of #74. -/

variable [NumberField K]

section
attribute [-instance] NumberField.instNormedFieldValuedAdicCompletion

local instance layerUTNChar (v : HeightOneSpectrum (𝓞 K)) : CharZero (v.adicCompletion K) :=
  charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective

def layerUTNSubgroup (n : ℕ) (v : HeightOneSpectrum (𝓞 K)) :
    Subgroup (LayerUTN n (v.adicCompletion K)) :=
  layerUTNO n (v.adicCompletionIntegers K).toSubring

def layerUTNAt (n : ℕ) (v : HeightOneSpectrum (𝓞 K)) :
    LayerUTN n (v.adicCompletion K) → v.adicCompletion K ⊗[K] ↥(layerUTNLie n K) :=
  layerUTNLocalLog K

theorem layerUTN_hb (n p : ℕ) (v : HeightOneSpectrum (𝓞 K)) :
    ∃ a : v.adicCompletion K, a+a = 1 ∧ LayerBCH (layerUTNAt n v) a p :=
  ⟨2⁻¹,by norm_num,layerUTN_local_bch p⟩

theorem layerUTN_hi (v : HeightOneSpectrum (𝓞 K)) (g : LayerUTN n (v.adicCompletion K)) :
    layerUTNAt n v g⁻¹ = -layerUTNAt n v g := by
  unfold layerUTNAt layerUTNLocalLog
  rw [layerUTN_log_inv, LieHom.map_neg]

theorem layerUTN_hh (a : layerUTNLie n K) (v : HeightOneSpectrum (𝓞 K)) (t : v.adicCompletion K) :
    layerUTNAt n v (layerUTNLine a t) = t • ((1 : v.adicCompletion K) ⊗ₜ[K] a) :=
  layerUTN_local_line a t

theorem layerUTN_hpoly (a : layerUTNLie n K) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ (t : v.adicCompletion K) i,
      layerUTNCoord (layerUTNLine a t) i = aeval t (layerUTNPoly a i) :=
  Eventually.of_forall fun _ t i => layerUTN_aeval a t i

theorem layerUTN_hU (n : ℕ) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ g : LayerUTN n (v.adicCompletion K),
      (∀ i, layerUTNCoord g i ∈ v.adicCompletionIntegers K) → g ∈ layerUTNSubgroup n v :=
  Eventually.of_forall fun _ _ h i j => h (i,j)

theorem layerUTN_integral_line (a : layerUTNLie n K) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ t ∈ v.adicCompletionIntegers K,
      layerUTNLine a t ∈ layerUTNSubgroup n v :=
  cofinite_exp_line_mem (layerUTNPoly a) (fun _ => layerUTNCoord)
    (fun _ => layerUTNLine a) (fun v => (layerUTNSubgroup n v : Set _))
    (layerUTN_hpoly a) (layerUTN_hU (K := K) n)

theorem layerUTN_integral_iff {a : layerUTNLie n K} (ha : a ≠ 0) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ t : v.adicCompletion K,
      layerUTNLine a t ∈ layerUTNSubgroup n v ↔ t ∈ v.adicCompletionIntegers K := by
  obtain ⟨i,j,hij,hne,h⟩ := layerUTN_shallow ha
  filter_upwards [layerUTN_integral_line a,cofinite_coefficient_integral (a.val i j)⁻¹]
    with v hv hi t
  refine ⟨fun ht => ?_,hv t⟩
  have hx : layerUM (layerUTNLine a t) i j ∈ v.adicCompletionIntegers K := ht i j
  rw [layerUTN_leading a t i j hij h] at hx
  have he := mul_mem hx hi
  rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, mul_one] at he
  exact he

set_option maxHeartbeats 600000 in
theorem layerUTN_standard {a : layerUTNLie n K}
    (ha : a ∈ LieModule.lowerCentralSeries K (layerUTNLie n K) (layerUTNLie n K) p) :
    ∀ᶠ v in cofinite, LocalLayer (K := K) (L := ↥(layerUTNLie n K))
      (N := fun v => LayerUTN n (v.adicCompletion K)) (fun v => layerTraceCharacter v)
      p (layerUTNAt n) (fun w => (w.adicCompletionIntegers K).toSubring.toAddSubgroup)
      (fun w => (layerUTNSubgroup n w : Set _))
      (fun w => (_root_.lowerCentralSeries (LayerUTN n (w.adicCompletion K)) (p+1) : Set _)) a v := by
  have e : (fun w : HeightOneSpectrum (𝓞 K) =>
      (_root_.lowerCentralSeries (LayerUTN n (w.adicCompletion K)) (p+1) : Set _)) =
      (fun w => {z | layerUTNAt n w z ∈ LieModule.lowerCentralSeries (w.adicCompletion K)
        (w.adicCompletion K ⊗[K] ↥(layerUTNLie n K))
        (w.adicCompletion K ⊗[K] ↥(layerUTNLie n K)) (p+1)}) := by
    funext w
    ext g
    exact ((layerUTN_transfer_series (K := K) (layerUTNLog g) (p+1)).trans
      (layerUTN_log_series g (p+1))).symm
  rw [e]
  exact layer_trace_localLayer (K := K) (L := ↥(layerUTNLie n K)) (ι := Fin n × Fin n)
    (N := fun v => LayerUTN n (v.adicCompletion K)) (lv := layerUTNAt n)
    (U := fun w => (layerUTNSubgroup n w : Set _)) ha
    (layerUTN_hb (K := K) n p) (layerUTN_hi (K := K))
    (fun _ => layerUTNLine a) (layerUTN_hh a) (layerUTNPoly a)
    (fun _ => layerUTNCoord) (layerUTN_hpoly a) (layerUTN_hU (K := K) n)

end
end
noncomputable section
open IsNilpotent Polynomial

/-! An explicit rational polynomial for logarithm, independent of the field.
Starting at zero, correct the exponential discrepancy one band at a time.
Reduction modulo X^n bounds the degree before evaluating at g - 1. -/

section Polynomials
variable {n : ℕ} {K : Type*} [Field K] [CharZero K]

def layerUTNExpPoly (n : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range n, C (i.factorial : ℚ)⁻¹ * X^i

def layerUTNApprox (n : ℕ) : ℕ → Polynomial ℚ
  | 0 => 0
  | k+1 => X + 1 - (layerUTNExpPoly n).comp (layerUTNApprox n k) + layerUTNApprox n k

def layerUTNLogPoly (n : ℕ) : Polynomial ℚ := layerUTNApprox n n %ₘ X ^ n

theorem layerUTN_log_degree (h : 0 < n) : (layerUTNLogPoly n).natDegree < n := by
  have hne : (X : Polynomial ℚ) ^ n ≠ 1 := by
    intro e
    have := congrArg natDegree e
    rw [natDegree_X_pow, natDegree_one] at this
    exact h.ne' this
  simpa only [natDegree_X_pow] using natDegree_modByMonic_lt (layerUTNApprox n n)
    (monic_X_pow n) hne

theorem layerUTN_poly_exp {x : LayerMat n K} (hx : x ∈ layerBand n K 1) :
    aeval x (layerUTNExpPoly n) = exp x := by
  rw [exp_eq_sum (layerBand_nil hx), layerUTNExpPoly, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]

theorem layerUTN_approx (g : LayerUTN n K) (k : ℕ) :
    (layerUTNLog g).val - aeval (layerUM g - 1) (layerUTNApprox n k) ∈
      layerBand n K (k+1) := by
  induction k with
  | zero => rw [layerUTNApprox, map_zero, sub_zero]; exact (layerUTNLog g).property
  | succ k ih =>
    let y := aeval (layerUM g - 1) (layerUTNApprox n k)
    have hx : (layerUTNLog g).val ∈ layerBand n K 1 := (layerUTNLog g).property
    have hy : y ∈ layerBand n K 1 := by
      have h := (layerBand n K 1).sub_mem hx (layerBand_le (by omega : 1 ≤ k+1) ih)
      simpa only [sub_sub_cancel] using h
    have he : exp (layerUTNLog g).val = layerUM g := by
      rw [← layerUTN_exp_val, layerUTN_exp_log]
    have h := (layerBand n K _).neg_mem (layerBand_exp_diff hx hy ih)
    rw [he] at h
    rw [layerUTNApprox, map_add, map_sub, map_add, aeval_X, map_one, sub_add_cancel,
      aeval_comp, layerUTN_poly_exp hy]
    change (layerUTNLog g).val - (layerUM g - exp y + y) ∈ _
    convert h using 1
    abel

theorem layerUTN_poly_log (g : LayerUTN n K) :
    aeval (layerUM g - 1) (layerUTNLogPoly n) = (layerUTNLog g).val := by
  have h : aeval (layerUM g - 1) ((X : Polynomial ℚ)^n) = 0 := by
    rw [map_pow, aeval_X, layerBand_nil (layerUM_band g)]
  rw [layerUTNLogPoly, aeval_modByMonic_eq_self_of_root (monic_X_pow _) h]
  exact (sub_eq_zero.mp (layerBand_zero (layerUTN_approx g n) (by omega))).symm

/-- Full finite matrix expression for BCH. The filtered bracket congruence
needed for LocalLayer is established separately by layerUTN_bch. -/
theorem layerUTN_finite_bch (a b : layerUTNLie n K) :
    (layerUTNLog (layerUTNExp a * layerUTNExp b)).val =
      aeval (aeval a.val (layerUTNExpPoly n) * aeval b.val (layerUTNExpPoly n) - 1)
        (layerUTNLogPoly n) := by
  rw [← layerUTN_poly_log, layerUM_mul, layerUTN_exp_val, layerUTN_exp_val,
    layerUTN_poly_exp (x := a.val) a.property, layerUTN_poly_exp (x := b.val) b.property]

end Polynomials

end
end Manin
