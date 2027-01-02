import Manin.LayerUTNContraction
import Manin.PlaceHaar
import Mathlib.Topology.Instances.Matrix

/-! §5. Integral matrix model, congruences and local normalization for UT in all sizes.
The commutative-ring versions of the band arguments in LayerUnitriangularGeneral
apply simultaneously to integers, completions and their nonreduced quotients. -/

namespace Manin
noncomputable section
open Matrix Filter IsDedekindDomain TensorProduct Polynomial MeasureTheory TopologicalSpace
open scoped NumberField
section RingModel
variable {n p q : ℕ} {K : Type*} [CommRing K]

def layerUnBand (n : ℕ) (K : Type*) [CommRing K] (p : ℕ) : Submodule K (LayerMat n K) where
  carrier := {x | ∀ i j, j.val < i.val + p → x i j = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro x y hx hy i j h
    rw [add_apply, hx i j h, hy i j h, add_zero]
  smul_mem' := by
    intro a x hx i j h
    rw [smul_apply, hx i j h, smul_zero]

variable {x y : LayerMat n K}

theorem layerUnBand_le (hp : p ≤ q) : layerUnBand n K q ≤ layerUnBand n K p :=
  fun _ hx i j h => hx i j (by omega)

theorem layerUnBand_mul (hx : x ∈ layerUnBand n K p) (hy : y ∈ layerUnBand n K q) :
    x * y ∈ layerUnBand n K (p+q) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k.val < i.val + p
  · rw [hx _ _ hk, zero_mul]
  · rw [hy k j (by omega), mul_zero]

theorem layerUnBand_one : (1 : LayerMat n K) ∈ layerUnBand n K 0 := by
  intro i j h
  exact Matrix.one_apply_ne (by intro e; subst j; omega)

theorem layerUnBand_pow (hx : x ∈ layerUnBand n K 1) (k : ℕ) :
    x ^ k ∈ layerUnBand n K k := by
  induction k with
  | zero => rw [pow_zero]; exact layerUnBand_one
  | succ k ih => rw [pow_succ]; exact layerUnBand_mul ih hx

theorem layerUnBand_zero (hx : x ∈ layerUnBand n K p) (hp : n ≤ p) : x = 0 := by
  ext i j
  exact hx i j (by omega)

theorem layerUnBand_nil (hx : x ∈ layerUnBand n K 1) : x ^ n = 0 :=
  layerUnBand_zero (layerUnBand_pow hx n) le_rfl

theorem layerUnBand_geom (g : (LayerMat n K)ˣ) (hg : (g.val - 1) ∈ layerUnBand n K 1) :
    (g⁻¹).val = ∑ i ∈ Finset.range (n+1), (1-g.val)^i := by
  have hx : 1-g.val ∈ layerUnBand n K 1 := by simpa using (layerUnBand n K 1).neg_mem hg
  have h := geom_sum_mul_neg (1-g.val) (n+1)
  rw [sub_sub_cancel, pow_succ, layerUnBand_nil hx, zero_mul, sub_zero] at h
  calc
    _ = (1 : LayerMat n K) * (g⁻¹).val := (one_mul _).symm
    _ = _ := by nth_rw 1 [← h]; rw [mul_assoc, show g.val * (g⁻¹).val = 1 from g.val_inv, mul_one]

theorem layerUnBand_inv (g : (LayerMat n K)ˣ) (hg : (g.val - 1) ∈ layerUnBand n K (p+1)) :
    (g⁻¹).val - 1 ∈ layerUnBand n K (p+1) := by
  have hx : 1-g.val ∈ layerUnBand n K (p+1) := by simpa using (layerUnBand n K _).neg_mem hg
  rw [layerUnBand_geom g (layerUnBand_le (by omega) hg), Finset.sum_range_succ', pow_zero,
    add_sub_cancel_right]
  apply Submodule.sum_mem
  intro i _
  rw [pow_succ]
  exact layerUnBand_le (by omega)
    (layerUnBand_mul (layerUnBand_pow (layerUnBand_le (by omega) hx) i) hx)

def layerUnGroup (n : ℕ) (K : Type*) [CommRing K] (p : ℕ) : Subgroup (LayerMat n K)ˣ where
  carrier := {g | g.val - 1 ∈ layerUnBand n K (p+1)}
  one_mem' := by change (1 : LayerMat n K) - 1 ∈ layerUnBand n K (p+1); simp
  mul_mem' := by
    intro g h hg hh
    change g.val * h.val - 1 ∈ layerUnBand n K (p+1)
    rw [show g.val * h.val - 1 =
      (g.val-1)*(h.val-1) + (g.val-1) + (h.val-1) by noncomm_ring]
    exact Submodule.add_mem _ (Submodule.add_mem _ (layerUnBand_le (by omega)
      (layerUnBand_mul (p := p+1) (q := p+1) hg hh)) hg) hh
  inv_mem' := fun {g} hg => layerUnBand_inv g hg

abbrev LayerUn (n : ℕ) (K : Type*) [CommRing K] := ↥(layerUnGroup n K 0)

def layerUnMat (g : LayerUn n K) : LayerMat n K := g.val.val

theorem layerUnMat_band (g : LayerUn n K) : layerUnMat g - 1 ∈ layerUnBand n K 1 := g.property

theorem layerUnMat_zero (g : LayerUn n K) : layerUnMat g ∈ layerUnBand n K 0 := by
  simpa using (layerUnBand n K 0).add_mem (layerUnBand_le (by decide : 0 ≤ 1)
    (layerUnMat_band g)) layerUnBand_one

theorem layerUnMat_inj : Function.Injective (layerUnMat (K := K) (n := n)) :=
  fun _ _ h => Subtype.ext (Units.ext h)

theorem layerUnMat_mul (g h : LayerUn n K) : layerUnMat (g*h) = layerUnMat g * layerUnMat h := rfl

theorem layerUnMat_one : layerUnMat (1 : LayerUn n K) = 1 := rfl

def layerUnMat_mk (x : LayerMat n K) (hx : x ∈ layerUnBand n K 1) : LayerUn n K :=
  let h : IsUnit (1+x) := IsNilpotent.isUnit_one_add ⟨n,layerUnBand_nil hx⟩
  ⟨h.unit, by change (1+x)-1 ∈ layerUnBand n K 1; simpa using hx⟩

theorem layerUnMat_mk_eq (hx : x ∈ layerUnBand n K 1) : layerUnMat (layerUnMat_mk x hx) = 1+x := rfl

theorem layerUnBand_std (i j : Fin n) (a : K) (h : i.val + p ≤ j.val) :
    stdBasisMatrix i j a ∈ layerUnBand n K p := by
  intro r s hrs
  apply Matrix.StdBasisMatrix.apply_of_ne
  rintro ⟨rfl,rfl⟩
  omega

theorem layerUnBand_induction (hx : x ∈ layerUnBand n K p) {P : LayerMat n K → Prop}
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

def layerUnGBand (n : ℕ) (K : Type*) [CommRing K] (p : ℕ) : Subgroup (LayerUn n K) :=
  (layerUnGroup n K p).comap (layerUnGroup n K 0).subtype

theorem layerUnMat_ratio (g h : LayerUn n K) :
    layerUnMat (g*h⁻¹) - 1 = (layerUnMat g - layerUnMat h) * layerUnMat h⁻¹ := by
  rw [layerUnMat_mul, sub_mul, ← layerUnMat_mul h, mul_inv_cancel,layerUnMat_one]

theorem layerUnMat_comm (g h : LayerUn n K) :
    layerUnMat ⁅g,h⁆ - 1 =
      ((layerUnMat g-1)*(layerUnMat h-1)-(layerUnMat h-1)*(layerUnMat g-1)) * layerUnMat (h*g)⁻¹ := by
  rw [show ⁅g,h⁆ = g*h*(h*g)⁻¹ by rw [_root_.mul_inv_rev,←mul_assoc]; rfl,
    layerUnMat_ratio,layerUnMat_mul,layerUnMat_mul]
  congr 1
  noncomm_ring

theorem layerUn_gle (p : ℕ) :
    _root_.lowerCentralSeries (LayerUn n K) p ≤ layerUnGBand n K p := by
  induction p with
  | zero => intro g _; exact layerUnMat_band g
  | succ p ih =>
    change ⁅_root_.lowerCentralSeries (LayerUn n K) p, (⊤ : Subgroup _)⁆ ≤ _
    refine Subgroup.commutator_le.mpr ?_
    intro g hg h _
    have gx : layerUnMat g - 1 ∈ layerUnBand n K (p+1) := ih hg
    change layerUnMat ⁅g,h⁆ - 1 ∈ layerUnBand n K (p+1+1)
    rw [layerUnMat_comm]
    exact layerUnBand_mul (p := p+1+1) (q := 0) ((layerUnBand n K _).sub_mem
      (layerUnBand_mul gx (layerUnMat_band h))
      (layerUnBand_le (by omega) (layerUnBand_mul (layerUnMat_band h) gx))) (layerUnMat_zero _)

theorem layerUn_transvection (p : ℕ) (i j : Fin n) (c : K) (h : i.val+(p+1) ≤ j.val) :
    ∃ g ∈ _root_.lowerCentralSeries (LayerUn n K) p,
      layerUnMat g - 1 = stdBasisMatrix i j c := by
  induction p generalizing j with
  | zero =>
    refine ⟨layerUnMat_mk _ (layerUnBand_std i j c h), Subgroup.mem_top _,?_⟩
    rw [layerUnMat_mk_eq,add_sub_cancel_left]
  | succ p ih =>
    let k : Fin n := ⟨j.val-1,by omega⟩
    have hi : i.val+(p+1) ≤ k.val := by dsimp [k]; omega
    have hj : k.val+1 ≤ j.val := by dsimp [k]; omega
    obtain ⟨g,hg,he⟩ := ih k hi
    let f := layerUnMat_mk _ (layerUnBand_std k j (1:K) hj)
    have fe : layerUnMat f - 1 = stdBasisMatrix k j 1 := add_sub_cancel_left _ _
    refine ⟨⁅g,f⁆,Subgroup.commutator_mem_commutator hg (Subgroup.mem_top f),?_⟩
    rw [layerUnMat_comm,he,fe,StdBasisMatrix.mul_same,mul_one,
      StdBasisMatrix.mul_of_ne _ _ _ _ (by omega),sub_zero]
    have ef : stdBasisMatrix i j c * layerUnMat (f*g) = stdBasisMatrix i j c := by
      rw [layerUnMat_mul, ←mul_assoc, sub_eq_iff_eq_add.mp fe, sub_eq_iff_eq_add.mp he,
        mul_add (stdBasisMatrix i j c), StdBasisMatrix.mul_of_ne _ _ _ _ (by omega),zero_add,mul_one,
        mul_add, StdBasisMatrix.mul_of_ne _ _ _ _ (by omega),zero_add,mul_one]
    calc
      _ = stdBasisMatrix i j c * layerUnMat (f*g) * layerUnMat (f*g)⁻¹ := by rw [ef]
      _ = _ := by rw [mul_assoc, ← layerUnMat_mul,mul_inv_cancel,layerUnMat_one,mul_one]

theorem layerUn_group_series (p : ℕ) :
    _root_.lowerCentralSeries (LayerUn n K) p = layerUnGBand n K p := by
  let D := _root_.lowerCentralSeries (LayerUn n K) p
  suffices hd : ∀ k : ℕ, ∀ q : ℕ, p+1 ≤ q → n ≤ q+k →
      ∀ x ∈ layerUnBand n K q, ∃ g ∈ D, layerUnMat g - 1 = x by
    refine le_antisymm (layerUn_gle _) ?_
    intro g hg
    obtain ⟨f,hf,he⟩ := hd n (p+1) le_rfl (by omega) (layerUnMat g-1) hg
    exact layerUnMat_inj (sub_left_inj.mp he) ▸ hf
  intro k
  induction k with
  | zero =>
    intro q _ h x hx
    refine ⟨1,D.one_mem,?_⟩
    rw [layerUnMat_one,sub_self,layerUnBand_zero hx (by omega)]
  | succ k ih =>
    intro q hp hn x hx
    suffices x ∈ layerUnBand n K q ∧ ∃ g ∈ D, layerUnMat g - 1 = x from this.2
    apply layerUnBand_induction (P := fun a => a ∈ layerUnBand n K q ∧
      ∃ g ∈ D, layerUnMat g - 1 = a) hx
    · exact ⟨Submodule.zero_mem _,1,D.one_mem,sub_self 1⟩
    · rintro a b ⟨ha,g,hg,he⟩ ⟨hb,f,hf,ef⟩
      have hab := (layerUnBand n K q).add_mem ha hb
      let u := layerUnMat_mk _ (layerUnBand_le (show 1 ≤ q by omega) hab)
      have hu : layerUnMat u = 1+(a+b) := rfl
      have hr : layerUnMat (u*(g*f)⁻¹)-1 ∈ layerUnBand n K (q+1) := by
        rw [layerUnMat_ratio,hu,layerUnMat_mul,sub_eq_iff_eq_add.mp he,sub_eq_iff_eq_add.mp ef,
          show 1+(a+b)-(a+1)*(b+1) = -(a*b) by noncomm_ring]
        exact layerUnBand_le (by omega) (layerUnBand_mul
          ((layerUnBand n K _).neg_mem (layerUnBand_mul ha hb)) (layerUnMat_zero _))
      obtain ⟨v,hv,e⟩ := ih (q+1) (by omega) (by omega) _ hr
      have heq : v = u*(g*f)⁻¹ := layerUnMat_inj (sub_left_inj.mp e)
      rw [heq] at hv
      have hum := D.mul_mem hv (D.mul_mem hg hf)
      rw [inv_mul_cancel_right] at hum
      exact ⟨hab,u,hum,add_sub_cancel_left 1 _⟩
    · intro i j c h
      exact ⟨layerUnBand_std i j c h,layerUn_transvection p i j c (by omega)⟩

end RingModel

section Coordinates
variable {n p q : ℕ} {K R : Type*} [CommRing K] [CommRing R]

/-- Roots of height at least `p+1`. -/
abbrev LayerUnRoots (n p : ℕ) := {ij : Fin n × Fin n // ij.1.val+(p+1) ≤ ij.2.val}

def layerUnFill (x : LayerUnRoots n p → K) : LayerMat n K :=
  Matrix.of fun i j => if h : i.val+(p+1) ≤ j.val then x ⟨(i,j),h⟩ else 0

theorem layerUnFill_band (x : LayerUnRoots n p → K) :
    layerUnFill x ∈ layerUnBand n K (p+1) := by
  intro i j h
  exact dif_neg (not_le.mpr h)

def layerUnLift (x : LayerUnRoots n p → K) : layerUnGroup n K p :=
  ⟨(layerUnMat_mk _ (layerUnBand_le (by omega : 1 ≤ p+1) (layerUnFill_band x))).val,
    by change 1+layerUnFill x - 1 ∈ layerUnBand n K (p+1)
       rw [add_sub_cancel_left]; exact layerUnFill_band x⟩

/-- Root coordinates are entries above the band boundary. -/
def layerUnCoords (n p : ℕ) (K : Type*) [CommRing K] :
    layerUnGroup n K p ≃ (LayerUnRoots n p → K) where
  toFun g ij := (g.val.val - 1) ij.val.1 ij.val.2
  invFun := layerUnLift
  left_inv g := by
    apply Subtype.ext
    apply Units.ext
    change 1 + layerUnFill (n := n) (p := p)
      (fun ij => (g.val.val - 1) ij.val.1 ij.val.2) = g.val.val
    rw [add_comm, ← eq_sub_iff_add_eq]
    ext i j
    simp only [layerUnFill, of_apply]
    split
    · rfl
    · exact (g.property i j (by omega)).symm
  right_inv x := by
    funext ij
    change (1+layerUnFill x - 1) ij.val.1 ij.val.2 = x ij
    rw [add_sub_cancel_left]
    exact dif_pos ij.property

def layerUnBase (n p : ℕ) (f : K →+* R) :
    layerUnGroup n K p →* layerUnGroup n R p :=
  ((Units.map f.mapMatrix.toMonoidHom).comp (layerUnGroup n K p).subtype).codRestrict
    (layerUnGroup n R p) (by
      intro g
      change f.mapMatrix g.val.val - 1 ∈ layerUnBand n R (p+1)
      rw [← map_one (f.mapMatrix (m := Fin n)), ← map_sub]
      intro i j h
      change f ((g.val.val - 1) i j) = 0
      rw [g.property i j h, map_zero])

theorem layerUnBase_coords (f : K →+* R) (g : layerUnGroup n K p) (ij : LayerUnRoots n p) :
    layerUnCoords n p R (layerUnBase n p f g) ij = f (layerUnCoords n p K g ij) := by
  change (f.mapMatrix g.val.val - 1) ij.val.1 ij.val.2 = _
  rw [← map_one (f.mapMatrix (m := Fin n)), ← map_sub]
  rfl

theorem layerUnBase_injective {f : K →+* R} (hf : Function.Injective f) :
    Function.Injective (layerUnBase n p f) := by
  intro g h e
  apply (layerUnCoords n p K).injective
  funext ij
  apply hf
  rw [← layerUnBase_coords, ← layerUnBase_coords, e]

theorem layerUnBase_surjective {f : K →+* R} (hf : Function.Surjective f) :
    Function.Surjective (layerUnBase n p f) := by
  intro g
  choose x hx using fun ij => hf (layerUnCoords n p R g ij)
  refine ⟨(layerUnCoords n p K).symm x, (layerUnCoords n p R).injective ?_⟩
  funext ij
  rw [layerUnBase_coords, Equiv.apply_symm_apply, hx]

def layerUnCong (n p : ℕ) (I : Ideal K) : Subgroup (layerUnGroup n K p) :=
  (layerUnBase n p (Ideal.Quotient.mk I)).ker

theorem layerUnCong_mem (I : Ideal K) (g : layerUnGroup n K p) :
    g ∈ layerUnCong n p I ↔ ∀ i j, (g.val.val - 1) i j ∈ I := by
  change layerUnBase n p (Ideal.Quotient.mk I) g = 1 ↔ _
  have equiv : layerUnBase n p (Ideal.Quotient.mk I) g = 1 ↔
      (Ideal.Quotient.mk I).mapMatrix (g.val.val - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]
    exact ⟨fun h => congrArg (fun u : layerUnGroup n (K ⧸ I) p => u.val.val) h,
      fun h => Subtype.ext (Units.ext h)⟩
  rw [equiv, ← Matrix.ext_iff]
  exact forall_congr' fun i => forall_congr' fun j => Ideal.Quotient.eq_zero_iff_mem

theorem layerUnCong_index (I : Ideal K) :
    (layerUnCong n p I).index = Nat.card (K ⧸ I) ^ Nat.card (LayerUnRoots n p) := by
  change Nat.card (↥(layerUnGroup n K p) ⧸ (layerUnBase n p (Ideal.Quotient.mk I)).ker) = _
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _
      (layerUnBase_surjective (n := n) (p := p) (f := Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective)).toEquiv,
    Nat.card_congr (layerUnCoords n p (K ⧸ I)), Nat.card_fun]

def layerUnRootPairs (n p : ℕ) : LayerUnRoots n p ≃ (Σ j : Fin (n-p), Fin j.val) where
  toFun x := ⟨⟨x.val.2.val-p, by have := x.property; omega⟩,
    ⟨x.val.1.val, by have := x.property; simp; omega⟩⟩
  invFun x := ⟨(⟨x.2.val, by omega⟩, ⟨x.1.val+p, by omega⟩), by simp; omega⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Fin.ext
      exact Nat.sub_add_cancel (by have := x.property; omega)
  right_inv x := by
    rcases x with ⟨⟨j,hj⟩,⟨i,hi⟩⟩
    dsimp
    simp
    exact (Fin.heq_ext_iff (by simp)).mpr rfl

theorem layerUn_root_card (n p : ℕ) :
    Nat.card (LayerUnRoots n p) = (n-p).choose 2 := by
  rw [Nat.card_congr (layerUnRootPairs n p), Nat.card_eq_fintype_card,
    Fintype.card_sigma, Nat.choose_two_right, ← Finset.sum_range_id, ← Fin.sum_univ_eq_sum_range]
  simp

end Coordinates

section Digits
variable {O k : Type*} [CommRing O] [IsDomain O] [CommRing k] {π : O} {e : O →+* k}

/-- Split off one residue digit at arbitrary depth, generalizing LocalSquare. -/
theorem layerUn_digit (r : ℕ) (hπ : π ≠ 0) (hk : RingHom.ker e = Ideal.span {π})
    (s : k → O) (hs : ∀ a, e (s a) = a)
    (u : O ⧸ Ideal.span {π ^ r} → O)
    (hu : ∀ a, Ideal.Quotient.mk (Ideal.span {π ^ r}) (u a) = a) :
    Function.Bijective (fun a : k × (O ⧸ Ideal.span {π ^ r}) =>
      Ideal.Quotient.mk (Ideal.span {π ^ (r+1)}) (s a.1 + π * u a.2)) := by
  have h0 : e π = 0 := by rw [← RingHom.mem_ker, hk, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    change Ideal.Quotient.mk _ (s a + π * u b) = Ideal.Quotient.mk _ (s c + π * u d) at h
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, pow_succ'] at h
    obtain ⟨t,ht⟩ := h
    have hac : a = c := by
      simpa only [map_sub, map_add, map_mul, hs, h0, zero_mul, add_zero, sub_eq_zero]
        using congrArg e ht
    subst c
    rw [add_sub_add_left_eq_sub, ← mul_sub, mul_assoc] at ht
    have hbd : b = d := by
      rw [← hu b, ← hu d, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨t,mul_left_cancel₀ hπ ht⟩
    exact Prod.ext rfl hbd
  · intro q
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective q
    have hd : π ∣ x - s (e x) := by
      rw [← Ideal.mem_span_singleton, ← hk, RingHom.mem_ker, map_sub, hs, sub_self]
    obtain ⟨y,hy⟩ := hd
    let b := Ideal.Quotient.mk (Ideal.span {π ^ r}) y
    have hz : π ^ r ∣ y - u b := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, hu]
    obtain ⟨z,hz⟩ := hz
    refine ⟨(e x,b), ?_⟩
    symm
    change Ideal.Quotient.mk _ x = Ideal.Quotient.mk _ (s (e x) + π * u b)
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨z, by rw [sub_add_eq_sub_sub, hy, ← mul_sub, hz, ← mul_assoc, pow_succ']⟩

theorem layerUn_digit_card (r : ℕ) (hπ : π ≠ 0) (he : Function.Surjective e)
    (hk : RingHom.ker e = Ideal.span {π}) :
    Nat.card (O ⧸ Ideal.span {π ^ r}) = Nat.card k ^ r := by
  induction r with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.span_singleton_one]
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  | succ r ih =>
    have hu : Function.Surjective (Ideal.Quotient.mk (Ideal.span {π ^ r})) :=
      Ideal.Quotient.mk_surjective
    let a := Equiv.ofBijective _ (layerUn_digit r hπ hk _ (Function.rightInverse_surjInv he)
      _ (Function.rightInverse_surjInv hu))
    rw [← Nat.card_congr a, Nat.card_prod, ih, pow_succ']
end Digits

section Topology
variable {n p : ℕ} {A : Type*} [CommRing A] [TopologicalSpace A]

theorem layerUn_continuous :
    Continuous fun g : layerUnGroup n A p => g.val.val :=
  Units.continuous_val.comp continuous_subtype_val

/-- Subspace topology of the matrix units (with inverse), product topology on roots. -/
def layerUnHomeo (n p : ℕ) (A : Type*) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    layerUnGroup n A p ≃ₜ (LayerUnRoots n p → A) where
  toEquiv := layerUnCoords n p A
  continuous_toFun := continuous_pi fun ij =>
    (layerUn_continuous.sub continuous_const).matrix_elem ij.val.1 ij.val.2
  continuous_invFun := by
    have hc : Continuous (fun x : LayerUnRoots n p → A => (layerUnLift x).val.val) := by
      change Continuous (fun x : LayerUnRoots n p → A => 1 + layerUnFill x)
      apply continuous_const.add
      apply continuous_matrix
      intro i j
      simp only [layerUnFill, Matrix.of_apply]
      by_cases h : i.val + (p+1) ≤ j.val
      · simp only [dif_pos h]
        exact continuous_apply _
      · simp only [dif_neg h]
        exact continuous_const
    apply Continuous.subtype_mk
    refine Units.continuous_iff.mpr ⟨hc, ?_⟩
    change Continuous (fun x : LayerUnRoots n p → A => ((layerUnLift x).val⁻¹).val)
    simp_rw [fun x => layerUnBand_geom (layerUnLift (p := p) (n := n) (K := A) x).val
      (layerUnBand_le (by omega : 1 ≤ p+1) (layerUnLift x).property)]
    exact continuous_finset_sum _ (fun i _ => (continuous_const.sub hc).pow i)

end Topology
section Field
variable {n p : ℕ} {K : Type*} [Field K]

/-- The ring model recovers exactly the entry subgroup in the field model. -/
theorem layerUn_range (O : Subring K) :
    (layerUnBase n 0 O.subtype).range = layerUTNO n O := by
  ext g
  constructor
  · rintro ⟨u,rfl⟩ i j
    exact (u.val.val i j).property
  · intro hg
    let x : LayerUnRoots n 0 → O := fun ij =>
      ⟨layerUnCoords n 0 K g ij, O.sub_mem (hg ij.val.1 ij.val.2)
        (show (1 : LayerMat n K) ij.val.1 ij.val.2 ∈ O from
          (layerUTNO n O).one_mem ij.val.1 ij.val.2)⟩
    refine ⟨(layerUnCoords n 0 O).symm x, (layerUnCoords n 0 K).injective ?_⟩
    funext ij
    rw [layerUnBase_coords, Equiv.apply_symm_apply]
    rfl

def layerUnSubEquiv (n : ℕ) (O : Subring K) : LayerUn n O ≃* layerUTNO n O :=
  MulEquiv.ofBijective ((layerUnBase n 0 O.subtype).codRestrict (layerUTNO n O)
    (fun g => (layerUn_range O).le ⟨g,rfl⟩)) (by
      constructor
      · exact fun _ _ h => layerUnBase_injective O.subtype_injective (congrArg Subtype.val h)
      · intro g
        obtain ⟨x,hx⟩ := (layerUn_range O).ge g.property
        exact ⟨x,Subtype.ext hx⟩)

theorem layerUnSub_series (O : Subring K) (g : layerUTNO n O) :
    g ∈ _root_.lowerCentralSeries (layerUTNO n O) p ↔
      layerUM g.val - 1 ∈ layerBand n K (p+1) := by
  constructor
  · intro h
    exact layerUTN_gle p (lowerCentralSeries_map_subtype_le (layerUTNO n O) p ⟨g,h,rfl⟩)
  · intro h
    obtain ⟨u,rfl⟩ := (layerUnSubEquiv n O).surjective g
    apply _root_.lowerCentralSeries.map (layerUnSubEquiv n O).toMonoidHom p
    refine ⟨u, ?_, rfl⟩
    rw [layerUn_group_series]
    change O.subtype.mapMatrix u.val.val - 1 ∈ layerBand n K (p+1) at h
    rw [← map_one (O.subtype.mapMatrix (m := Fin n)), ← map_sub] at h
    intro i j hij
    exact Subtype.ext (h i j hij)
end Field

section Place
variable {n p : ℕ} {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- On the integral band of height ≥ p+1, impose depth r on every allowed root. -/
theorem layerUn_place_index (n p r : ℕ) :
    (layerUnCong n p (IsLocalRing.maximalIdeal ↥(v.adicCompletionIntegers K) ^ r)).index =
      (Ideal.absNorm v.asIdeal ^ r) ^ Nat.card (LayerUnRoots n p) := by
  obtain ⟨π,hπ,hk⟩ := place_uniformizer v
  rw [layerUnCong_index, ← IsLocalRing.ker_residue, hk, Ideal.span_singleton_pow,
    layerUn_digit_card r hπ IsLocalRing.residue_surjective hk, place_residue_card]

theorem layerUn_open (n : ℕ) : IsOpen (layerUTNSubgroup n v : Set (LayerUTN n (v.adicCompletion K))) := by
  have ho : IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    Valued.valuationSubring_isOpen _
  change IsOpen {g : LayerUTN n (v.adicCompletion K) |
    ∀ i j, layerUM g i j ∈ v.adicCompletionIntegers K}
  simp only [Set.setOf_forall]
  exact isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite fun j =>
    ho.preimage (layerUn_continuous.matrix_elem i j))

theorem layerUn_compact_model (n p : ℕ) :
    CompactSpace (layerUnGroup n (v.adicCompletionIntegers K) p) := by
  haveI := place_integer_compact v
  exact (layerUnHomeo n p (v.adicCompletionIntegers K)).symm.compactSpace

def layerUnPlaceHomeo (n : ℕ) : layerUTNSubgroup n v ≃ₜ
    (LayerUnRoots n 0 → v.adicCompletionIntegers K) := by
  haveI := layerUn_compact_model v n 0
  let e := (layerUnSubEquiv n (v.adicCompletionIntegers K).toSubring).toEquiv
  have hc : Continuous e := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    refine Units.continuous_iff.mpr ⟨continuous_matrix ?_, continuous_matrix ?_⟩
    · intro i j
      exact continuous_subtype_val.comp (layerUn_continuous.matrix_elem i j)
    · intro i j
      exact continuous_subtype_val.comp ((layerUn_continuous.comp continuous_inv).matrix_elem i j)
  exact (Continuous.homeoOfEquivCompactToT2 hc).symm.trans
    (layerUnHomeo n 0 (v.adicCompletionIntegers K))

theorem layerUn_compact (n : ℕ) : IsCompact (layerUTNSubgroup n v : Set (LayerUTN n (v.adicCompletion K))) := by
  haveI := place_integer_compact v
  exact isCompact_iff_compactSpace.mpr (layerUnPlaceHomeo v n).symm.compactSpace

theorem layerUn_locallyCompact (n : ℕ) :
    LocallyCompactSpace (LayerUTN n (v.adicCompletion K)) :=
  (layerUn_compact v n).locallyCompactSpace_of_mem_nhds_of_group
    ((layerUn_open v n).mem_nhds (layerUTNSubgroup n v).one_mem)

def layerUnBox (n : ℕ) : PositiveCompacts (LayerUTN n (v.adicCompletion K)) :=
  ⟨⟨layerUTNSubgroup n v, layerUn_compact v n⟩,
    ⟨1, mem_interior_iff_mem_nhds.mpr
      ((layerUn_open v n).mem_nhds (layerUTNSubgroup n v).one_mem)⟩⟩

variable [MeasurableSpace (LayerUTN n (v.adicCompletion K))]
    [BorelSpace (LayerUTN n (v.adicCompletion K))]

theorem layerUn_haar :
    ∃ μ : Measure (LayerUTN n (v.adicCompletion K)), μ.IsHaarMeasure ∧
      μ (layerUTNSubgroup n v) = 1 ∧ IsProbabilityMeasure (μ.restrict (layerUTNSubgroup n v)) := by
  haveI := layerUn_locallyCompact v n
  let μ := Measure.haarMeasure (layerUnBox v n)
  have hm : μ (layerUTNSubgroup n v) = 1 := Measure.haarMeasure_self
  exact ⟨μ, by unfold μ; infer_instance, hm, ⟨by rw [Measure.restrict_apply_univ, hm]⟩⟩

end Place

section PlaceMaps
variable {n : ℕ} {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- The two maps from global integral matrices to the completed field agree. -/
theorem layerUn_global (g : LayerUn n (𝓞 K)) :
    layerUnBase n 0 (v.adicCompletionIntegers K).toSubring.subtype
      (layerUnBase n 0 (algebraMap (𝓞 K) (v.adicCompletionIntegers K)) g) =
    layerUnBase n 0 (algebraMap K (v.adicCompletion K))
      (layerUnBase n 0 (algebraMap (𝓞 K) K) g) := by
  apply layerUnMat_inj
  ext i j
  rfl

theorem layerUnPlaceHomeo_apply (g : layerUTNSubgroup n v) (ij : LayerUnRoots n 0) :
    (layerUnPlaceHomeo v n g ij : v.adicCompletion K) = layerUM g.val ij.val.1 ij.val.2 := by
  let O := (v.adicCompletionIntegers K).toSubring
  obtain ⟨u,rfl⟩ := (layerUnSubEquiv n O).surjective g
  change O.subtype (layerUnCoords n 0 O ((layerUnSubEquiv n O).symm (layerUnSubEquiv n O u)) ij)
    = layerUnMat (layerUnBase n 0 O.subtype u) ij.val.1 ij.val.2
  rw [MulEquiv.symm_apply_apply, ← layerUnBase_coords]
  change (layerUnMat (layerUnBase n 0 O.subtype u) - 1) ij.val.1 ij.val.2 = _
  rw [Matrix.sub_apply, Matrix.one_apply_ne (by have := ij.property; omega),sub_zero]

theorem layerUn_coset_open (i j : Fin n) (u : v.adicCompletion K) :
    IsOpen {g : LayerUTN n (v.adicCompletion K) |
      layerUM g i j - u ∈ v.adicCompletionIntegers K} := by
  have ho : IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    Valued.valuationSubring_isOpen _
  exact ho.preimage ((layerUn_continuous.matrix_elem i j).sub continuous_const)

end PlaceMaps

section Mass
open scoped ENNReal
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]

/-- Equal masses of left cosets in a finite measurable partition. -/
theorem layerUn_index_mass (μ : Measure G) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (H : Subgroup G) (hf : H.index ≠ 0) (hm : MeasurableSet (H : Set G)) :
    (H.index : ℝ≥0∞) * μ H = 1 := by
  letI : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero hf
  letI := Fintype.ofFinite (G ⧸ H)
  let s := fun a : G ⧸ H => {g : G | (g : G ⧸ H) = a}
  have he (a : G ⧸ H) : ∃ g : G, s a = (fun x => g * x) ⁻¹' H := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective a
    refine ⟨g⁻¹,?_⟩
    ext x
    exact eq_comm.trans QuotientGroup.eq
  have hd : (↑(Finset.univ : Finset (G ⧸ H)) : Set (G ⧸ H)).PairwiseDisjoint s := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr fun _ hx hy => hab (Eq.trans (Eq.symm hx) hy)
  have hm' (a : G ⧸ H) (_ : a ∈ Finset.univ) : MeasurableSet (s a) := by
    obtain ⟨g,hg⟩ := he a
    rw [hg]
    exact hm.preimage (measurable_const_mul g)
  have hu : (⋃ a ∈ Finset.univ, s a) = Set.univ := by
    ext x
    simp [s]
  have hs (a : G ⧸ H) : μ (s a) = μ H := by
    obtain ⟨g,hg⟩ := he a
    rw [hg,measure_preimage_mul]
  have h := measure_biUnion_finset (μ := μ) hd hm'
  rw [hu,measure_univ] at h
  simpa only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Subgroup.index,
    Nat.card_eq_fintype_card] using h.symm
end Mass

section PlaceMass
open scoped ENNReal
variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem layerUn_place_mass (n p : ℕ)
    [MeasurableSpace (layerUnGroup n (v.adicCompletionIntegers K) p)]
    [BorelSpace (layerUnGroup n (v.adicCompletionIntegers K) p)] :
    ∃ μ : Measure (layerUnGroup n (v.adicCompletionIntegers K) p),
      μ.IsHaarMeasure ∧ IsProbabilityMeasure μ ∧ ∀ r : ℕ,
      (((Ideal.absNorm v.asIdeal ^ r) ^ (n-p).choose 2 : ℕ) : ℝ≥0∞) *
        μ (layerUnCong n p (IsLocalRing.maximalIdeal ↥(v.adicCompletionIntegers K) ^ r)) = 1 := by
  haveI := layerUn_compact_model v n p
  haveI := place_integer_compact v
  let μ := Measure.haarMeasure (⊤ : PositiveCompacts (layerUnGroup n (v.adicCompletionIntegers K) p))
  haveI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  refine ⟨μ, by unfold μ; infer_instance, inferInstance, fun r => ?_⟩
  rw [← layerUn_root_card, ← layerUn_place_index v n p r]
  apply layerUn_index_mass
  · rw [layerUn_place_index]
    exact pow_ne_zero _ (pow_ne_zero _
      (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨_,mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩))
  · obtain ⟨π,_,hk⟩ := place_uniformizer v
    rw [← IsLocalRing.ker_residue, hk, Ideal.span_singleton_pow]
    let I : Ideal ↥(v.adicCompletionIntegers K) := Ideal.span {π ^ r}
    have hc : IsClosed (I : Set ↥(v.adicCompletionIntegers K)) := by
      have he : (I : Set ↥(v.adicCompletionIntegers K)) = Set.range (fun x => π ^ r * x) := by
        ext x
        exact Ideal.mem_span_singleton.trans (exists_congr fun _ => eq_comm)
      rw [he]
      exact (isCompact_range (continuous_const.mul continuous_id)).isClosed
    change MeasurableSet {g | g ∈ layerUnCong n p I}
    simp only [layerUnCong_mem, Set.setOf_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      (hc.preimage ((layerUn_continuous.sub continuous_const).matrix_elem i j)).measurableSet
end PlaceMass

section Exp
open IsNilpotent
variable {n : ℕ} {K F : Type*} [Field K] [CharZero K] [Field F] [CharZero F] [Algebra K F]

/-- Only the coefficients appearing in the truncated series are required. -/
def LayerUnDen (n : ℕ) (O : Subring K) : Prop :=
  ∀ i ∈ Finset.range n, (i.factorial : K)⁻¹ ∈ O

theorem layerUn_exp_mem {O : Subring K} (hd : LayerUnDen n O)
    (a : layerUTNLie n K) (ha : ∀ i j, a.val i j ∈ O) :
    layerUTNExp a ∈ layerUTNO n O := by
  intro i j
  rw [layerUTN_exp_val,exp_eq_sum (layerBand_nil (x := a.val) a.property),Matrix.sum_apply]
  refine O.sum_mem fun k hk => ?_
  rw [Matrix.smul_apply, ← Rat.cast_smul_eq_qsmul K, smul_eq_mul, Rat.cast_inv, Rat.cast_natCast]
  apply O.mul_mem (hd k hk)
  clear hk
  induction k generalizing i j with
  | zero => rw [pow_zero]; exact (layerUTNO n O).one_mem i j
  | succ k ih =>
    rw [_root_.pow_succ, Matrix.mul_apply]
    exact O.sum_mem fun t _ => O.mul_mem (ih i t) (ha t j)

/-- Use the integral induction defining the inverse polynomial in #79. -/
theorem layerUn_log_iff {O : Subring K} (hd : LayerUnDen n O) (g : LayerUTN n K) :
    g ∈ layerUTNO n O ↔ ∀ i j, (layerUTNLog g).val i j ∈ O := by
  constructor
  · intro hg
    have h := sub_eq_zero.mp (layerBand_zero (layerUTN_approx g n) (by omega))
    rw [h]
    suffices ∀ k : ℕ, ∀ i j, aeval (layerUM g - 1) (layerUTNApprox n k) i j ∈ O from this n
    intro k
    induction k with
    | zero => intro i j; rw [layerUTNApprox, map_zero]; exact O.zero_mem
    | succ k ih =>
      let y := aeval (layerUM g - 1) (layerUTNApprox n k)
      have hy : y ∈ layerBand n K 1 := by
        have h₀ : (layerUTNLog g).val ∈ layerBand n K 1 := (layerUTNLog g).property
        have h₁ := (layerBand n K 1).sub_mem h₀
          (layerBand_le (by omega : 1 ≤ k+1) (layerUTN_approx g k))
        simpa only [sub_sub_cancel] using h₁
      have hm := layerUn_exp_mem hd ⟨y,hy⟩ ih
      intro i j
      rw [layerUTNApprox, map_add, map_sub, map_add, aeval_X, map_one, sub_add_cancel,
        aeval_comp, layerUTN_poly_exp hy, Matrix.add_apply, Matrix.sub_apply]
      have he : layerUM (layerUTNExp ⟨y,hy⟩) = exp y := layerUTN_exp_val _
      rw [← he]
      exact O.add_mem (O.sub_mem (hg i j) (hm i j)) (ih i j)
  · intro hg
    simpa only [layerUTN_exp_log] using layerUn_exp_mem hd (layerUTNLog g) hg

theorem layerUn_exp_base (a : layerUTNLie n K) :
    layerUnBase n 0 (algebraMap K F) (layerUTNExp a) = layerUTNLine a (1 : F) := by
  apply layerUM_inj
  ext i j
  change algebraMap K F (layerUM (layerUTNExp a) i j) = layerUTNCoord (layerUTNLine a (1:F)) (i,j)
  rw [layerUTN_exp_val, exp_eq_sum (layerBand_nil (x := a.val) a.property), Matrix.sum_apply,
    map_sum, layerUTN_aeval, layerUTNPoly, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.smul_apply, ← Rat.cast_smul_eq_qsmul K, smul_eq_mul, Rat.cast_inv, Rat.cast_natCast,
    map_mul, map_mul, aeval_C, map_pow, aeval_X, one_pow, mul_one, map_mul]

theorem layerUn_log_base (g : LayerUTN n K) :
    layerUTNLocalLog K (layerUnBase n 0 (algebraMap K F) g) = (1 : F) ⊗ₜ[K] layerUTNLog g := by
  have h := layerUn_exp_base (F := F) (layerUTNLog g)
  rw [layerUTN_exp_log] at h
  rw [h, layerUTN_local_line, one_smul]

end Exp

section Application
attribute [-instance] NumberField.instNormedFieldValuedAdicCompletion
attribute [local instance] layerUTNChar
variable {n p : ℕ} {i j l : Fin n} {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))

/-- A uniform exceptional set for the log lattice and the trace conductor. -/
def layerUnBad (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    Set (HeightOneSpectrum (𝓞 K)) :=
  {w | differentIdeal ℤ (𝓞 K) ≤ w.asIdeal ∨
    ¬ LayerUnDen n (w.adicCompletionIntegers K).toSubring}

theorem layerUn_bad_finite (n : ℕ) : (layerUnBad K n).Finite := by
  have h : ∀ᶠ w : HeightOneSpectrum (𝓞 K) in cofinite,
      LayerUnDen n (w.adicCompletionIntegers K).toSubring := by
    apply (eventually_all_finset (Finset.range n)).mpr
    intro i _
    filter_upwards [cofinite_coefficient_integral (i.factorial : K)⁻¹] with w hw
    rw [map_inv₀, map_natCast] at hw
    exact hw
  exact layer_different_exceptional_finite.union (eventually_cofinite.mp h)

theorem layerUn_completed_log (hv : v ∉ layerUnBad K n) (g : LayerUTN n (v.adicCompletion K)) :
    g ∈ layerUTNSubgroup n v ↔ ∀ i j,
      layerBaseChange (v.adicCompletion K) (layerUTNEntry n K i j) (layerUTNAt n v g) ∈
        v.adicCompletionIntegers K := by
  have hd : LayerUnDen n (v.adicCompletionIntegers K).toSubring :=
    Classical.byContradiction fun h => hv (Or.inr h)
  simp_rw [layerUTNAt, layerUTN_local_entry]
  exact layerUn_log_iff hd g

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- For an arbitrary averaging law, test invariance on the common ring model.
The estimate itself needs only conductor separation, even at small primes. -/
theorem layerUn_apply (hv : ¬ differentIdeal ℤ (𝓞 K) ≤ v.asIdeal)
    (hij : i.val+1 = j.val) (hjl : j.val+(p+1) = l.val)
    [MeasurableSpace (LayerUTN n (v.adicCompletion K))]
    (R : LayerUTN n (v.adicCompletion K) →* (E ≃ₗᵢ[ℂ] E)) (Φ : E)
    (hfix : ∀ u : LayerUn n (v.adicCompletionIntegers K),
      R (layerUnBase n 0 (v.adicCompletionIntegers K).toSubring.subtype u) Φ = Φ)
    (hphase : ∀ z : LayerUTN n (v.adicCompletion K), layerUM z - 1 ∈
      layerBand n (v.adicCompletion K) (p+2) →
      R z Φ = layerTraceCharacter v (layerUM z i l) • Φ)
    (μ : Measure (LayerUTN n (v.adicCompletion K))) [IsProbabilityMeasure μ]
    (hi : Integrable (fun g => R g Φ) μ) :
    ‖∫ g, R g Φ ∂μ‖ ^ 2 ≤ ‖Φ‖ ^ 2 *
      (⨆ u, μ.real {g | layerUM g i j - u ∈ v.adicCompletionIntegers K}) := by
  refine layerUTN_entry_contraction v hv hij hjl R Φ ?_ ?_ μ hi
  · intro g hg
    obtain ⟨u,rfl⟩ := (layerUn_range (n := n) (v.adicCompletionIntegers K).toSubring).ge hg
    exact hfix u
  · intro z hz
    exact hphase z (layerUTN_gle (p+1) hz)
end Application

end
end Manin
