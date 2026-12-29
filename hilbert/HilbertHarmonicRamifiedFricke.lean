import HilbertHarmonicRamifiedCharacter

/-! §22, lines 5100–5107. Fricke on the ramified Gauss translate of
an Iwahori-fixed vector, also at two. Matrix actions are extended
by zero on singular matrices. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Matrix Finset
open scoped Classical
set_option maxHeartbeats 1300000

variable {D : ℤ} {p : ℕ} [Fact p.Prime]
local notation "q" => rationalModulus D p
local notation "R" => ZMod q
local notation "r" => rationalReduction D p

theorem harmonic_reduction_dvd (x : ℤ_[p]) (hx : r x = 0) : (q : ℤ_[p]) ∣ x := by
  unfold rationalReduction at hx
  rw [RingHom.comp_apply] at hx
  have h : PadicInt.toZModPow (rationalExponent D p) x = 0 := by
    have aux {m n : ℕ} (e : m = n) (y : ZMod n)
        (hy : ZMod.castHom e.dvd (ZMod m) y = 0) : y = 0 := by
      subst m
      simpa using hy
    exact aux (rational_modulus_pow D p) _ hx
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h
  rwa [rational_modulus_pow,Nat.cast_pow]

def harmonicLift (D : ℤ) (p : ℕ) [Fact p.Prime] (u : (ZMod (rationalModulus D p))ˣ) :
    ℤ_[p] := (rational_reduction_units D u).choose.val

theorem harmonic_reduce_lift (u : Rˣ) : r (harmonicLift D p u) = u.val :=
  (rational_reduction_units D u).choose_spec

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Matrix (Fin 2) (Fin 2) ℚ_[p] →* Module.End ℂ V) (z : V)
    (hD : rationalFundamental D) (hp : p ∈ D.natAbs.primeFactors)
local notation "χ" => Classical.choose (rational_restriction_primitive hD hp)
local notation "η" => harmonicPadicChar hD hp
local notation "L" => harmonicLift D p

def harmonicShear (D : ℤ) (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    Matrix (Fin 2) (Fin 2) ℚ_[p] :=
  !![1,(x:ℚ_[p]) / (rationalModulus D p:ℚ_[p]);0,1]

local notation "N" => harmonicShear D p
variable [NeZero (rationalModulus D p)]

def harmonicGaussVector (ρ : Matrix (Fin 2) (Fin 2) ℚ_[p] →* Module.End ℂ V) (z : V)
    (hD : rationalFundamental D) (hp : p ∈ D.natAbs.primeFactors) : V :=
  ∑ u : Rˣ, (rational_restriction_primitive hD hp).choose u.val • ρ (N (L u)) z

theorem harmonic_gauss_vector_ne (ℓ : V →ₗ[ℂ] ℂ)
    (hℓ : ∀ x : ℤ_[p], ℓ (ρ (N x) z) = ZMod.stdAddChar (r x)) :
    harmonicGaussVector ρ z hD hp ≠ 0 := by
  have e : ℓ (harmonicGaussVector ρ z hD hp) = gaussSum χ ZMod.stdAddChar := by
    unfold harmonicGaussVector gaussSum
    simp only [map_sum,map_smul,hℓ,harmonic_reduce_lift,smul_eq_mul]
    refine Fintype.sum_of_injective Units.val (fun _ _ h => Units.ext h) _ _ ?_ (fun _ => rfl)
    intro i hi
    rw [MulChar.map_nonunit _ (show ¬ IsUnit i from hi),zero_mul]
  intro hz
  rw [hz,map_zero] at e
  have hx := rational_gauss_square χ ZMod.stdAddChar
    (rational_restriction_primitive hD hp).choose_spec.1
    (rational_restriction_primitive hD hp).choose_spec.2.1
    (by apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero
        intro x hx
        exact ZMod.injective_stdAddChar (by simpa using hx))
  rw [← e] at hx
  exact mul_ne_zero ((isUnit_one.neg.map χ).ne_zero) (Nat.cast_ne_zero.mpr (NeZero.ne q))
    (by simpa using hx.symm)

def harmonicIwahoriFixed (ρ : Matrix (Fin 2) (Fin 2) ℚ_[p] →* Module.End ℂ V) (z : V) : Prop :=
  ∀ a b c d : ℤ_[p], IsUnit (a*d-b*c) → (p:ℤ_[p]) ∣ c →
    ρ !![(a:ℚ_[p]),(b:ℚ_[p]);(c:ℚ_[p]),(d:ℚ_[p])] z = z

variable (hf : harmonicIwahoriFixed (p:=p) ρ z)
    (hs : ∀ (t : ℚ_[p]), t ≠ 0 → ∀ g : Matrix (Fin 2) (Fin 2) ℚ_[p], ρ (t • g) = ρ g)
local notation "W" => (!![(0:ℚ_[p]),1;-((q:ℚ_[p])^2),0] : Matrix (Fin 2) (Fin 2) ℚ_[p])

theorem harmonic_modulus_dvd (D : ℤ) (p : ℕ) [Fact p.Prime] :
    (p:ℤ_[p]) ∣ (rationalModulus D p:ℤ_[p]) := by
  rw [rational_modulus_pow,Nat.cast_pow]
  exact dvd_pow_self _ (by unfold rationalExponent; split_ifs <;> decide)

include hf hs in
theorem harmonic_fricke_shear (u v : ℤ_[p]) (h : r (1+u*v) = 0) :
    ρ W (ρ (N u) z) = ρ (N v) z := by
  have hn : (q:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  obtain ⟨k,hk⟩ := harmonic_reduction_dvd _ h
  have hk' : 1+(u:ℚ_[p])*v = (q:ℚ_[p])*k := by simpa only [PadicInt.coe_one,PadicInt.coe_add,PadicInt.coe_mul,PadicInt.coe_natCast] using congrArg (fun x : ℤ_[p] => (x:ℚ_[p])) hk
  have hfix := hf v k (-(q:ℤ_[p])) (-u) (by
    convert (isUnit_one : IsUnit (1:ℤ_[p])) using 1
    rw [← sub_eq_zero]
    linear_combination -hk) (dvd_neg.mpr (harmonic_modulus_dvd D p))
  let A : Matrix (Fin 2) (Fin 2) ℚ_[p] := !![(v:ℚ_[p]),(k:ℚ_[p]);((-(q:ℤ_[p])):ℚ_[p]),((-u):ℚ_[p])]
  have he : W * N u = (q:ℚ_[p]) • (N v * A) := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [A,harmonicShear,Matrix.mul_apply,Fin.sum_univ_two] <;>
      (try field_simp) <;> first | ring1 | linear_combination hk'
  rw [← Module.End.mul_apply,← map_mul,he,hs _ hn,map_mul,Module.End.mul_apply]
  exact congrArg (ρ (N v)) hfix

include hf hs in
theorem harmonic_fricke_gauss :
    η (W).det • ρ W (harmonicGaussVector ρ z hD hp) =
       η (-1:ℚ_[p]) • harmonicGaussVector ρ z hD hp := by
  have hw : (W).det = (q:ℚ_[p])^2 := by simp [Matrix.det_fin_two]
  have eh := harmonic_padic_reduction hD hp (-1:ℤ_[p])
  rw [if_pos isUnit_one.neg,PadicInt.coe_neg,PadicInt.coe_one,map_neg r,map_one r] at eh
  rw [hw,map_pow,harmonic_padic_sq hD hp _ (Nat.cast_ne_zero.mpr (NeZero.ne q)),one_smul]
  unfold harmonicGaussVector
  rw [map_sum,Finset.smul_sum]
  let e : Rˣ ≃ Rˣ := (Equiv.inv Rˣ).trans (Equiv.neg Rˣ)
  refine Fintype.sum_equiv e _ _ fun u => ?_
  have hu : r (1+L u * L (e u)) = 0 := by
    rw [map_add,map_mul,map_one,harmonic_reduce_lift,harmonic_reduce_lift]
    change 1 + u.val * (-u⁻¹).val = 0
    simp
  have hc : η (-1:ℚ_[p]) * χ (e u).val = χ u.val := by
    rw [eh,← map_mul]
    change χ ((-1:R) * (-u⁻¹).val) = _
    simp only [Units.val_neg,neg_mul_neg,one_mul]
    rw [show χ (u⁻¹).val = (χ u.val)⁻¹ from inv_eq_of_mul_eq_one_right (by rw [← map_mul,Units.mul_inv,map_one]) |>.symm,← MulChar.inv_apply_eq_inv', (rational_restriction_primitive hD hp).choose_spec.2.1.inv]
  rw [map_smul,harmonic_fricke_shear ρ z hf hs _ _ hu,smul_smul,hc]

def harmonicDeep (D : ℤ) {p : ℕ} [Fact p.Prime] (a b c d : ℤ_[p]) :
    Matrix (Fin 2) (Fin 2) ℚ_[p] :=
  !![(a:ℚ_[p]),(b:ℚ_[p]);(rationalModulus D p:ℚ_[p])^2 * (c:ℚ_[p]),(d:ℚ_[p])]

include hf in
theorem harmonic_deep_shear (a b c d u v : ℤ_[p]) (hd : IsUnit (a*d-b*((q:ℤ_[p])^2*c)))
    (h : r (a*u-d*v) = 0) :
    ρ (harmonicDeep D a b c d) (ρ (N u) z) = ρ (N v) z := by
  have hn : (q:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  obtain ⟨k,hk⟩ := harmonic_reduction_dvd _ h
  have hk' : (a:ℚ_[p])*u-(d:ℚ_[p])*v = (q:ℚ_[p])*k := by
    simpa only [PadicInt.coe_sub,PadicInt.coe_mul,PadicInt.coe_natCast] using
      congrArg (fun x : ℤ_[p] => (x:ℚ_[p])) hk
  let A := a-q*c*v
  let B := b+k-c*v*u
  let C := (q:ℤ_[p])^2*c
  let E := d+q*c*u
  have he : A*E-B*C = a*d-b*((q:ℤ_[p])^2*c) := by
    unfold A B C E
    linear_combination ((q:ℤ_[p])*c)*hk
  have hfix := hf A B C E (he.symm ▸ hd)
    (dvd_mul_of_dvd_left (dvd_pow (harmonic_modulus_dvd D p) (by decide : 2 ≠ 0)) _)
  let T : Matrix (Fin 2) (Fin 2) ℚ_[p] := !![(A:ℚ_[p]),(B:ℚ_[p]);(C:ℚ_[p]),(E:ℚ_[p])]
  have eq : harmonicDeep D a b c d * N u = N v * T := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [T,A,B,C,E,harmonicDeep,harmonicShear,Matrix.mul_apply,Fin.sum_univ_two] <;>
      (try field_simp) <;> first | ring1 | linear_combination hk'
  rw [← Module.End.mul_apply,← map_mul,eq,map_mul,Module.End.mul_apply]
  exact congrArg (ρ (N v)) hfix

include hf in
theorem harmonic_gauss_fixed (a b c d : ℤ_[p]) (hd : IsUnit (a*d-b*((q:ℤ_[p])^2*c))) :
    η (harmonicDeep D a b c d).det • ρ (harmonicDeep D a b c d) (harmonicGaussVector ρ z hD hp) =
      harmonicGaussVector ρ z hD hp := by
  have he : r (a*d-b*((q:ℤ_[p])^2*c)) = r a * r d := by simp
  have hu := hd.map r
  rw [he,IsUnit.mul_iff] at hu
  have ht : η (harmonicDeep D a b c d).det = χ (r a * r d) := by
    have ht := harmonic_padic_reduction hD hp (a*d-b*((q:ℤ_[p])^2*c))
    rw [he,if_pos hd] at ht
    simpa [harmonicDeep,Matrix.det_fin_two] using ht
  let t := hu.1.unit * hu.2.unit⁻¹
  have htd : r d * t.val = r a := by
    change hu.2.unit.val * (hu.1.unit * hu.2.unit⁻¹).val = hu.1.unit.val
    rw [← Units.val_mul,mul_left_comm, mul_inv_cancel,mul_one]
  have hχ : χ (r a * r d) = χ t.val := by
    rw [← htd,show r d * t.val * r d = t.val * (r d * r d) by ring,map_mul,map_mul χ (r d)]
    have hn := (hu.2.map χ).ne_zero
    rcases (rational_restriction_primitive hD hp).choose_spec.2.1 (r d) with h|h|h
    · exact (hn h).elim
    · rw [h,one_mul,mul_one]
    · rw [h,neg_one_mul,neg_neg,mul_one]
  rw [ht,hχ]
  unfold harmonicGaussVector
  rw [map_sum,Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun u => ?_
  have h : r (a*L u-d*L (t*u)) = 0 := by
    rw [map_sub,map_mul,map_mul,harmonic_reduce_lift,harmonic_reduce_lift,Units.val_mul,
      ← mul_assoc,htd,sub_self]
  rw [map_smul,harmonic_deep_shear ρ z hf _ _ _ _ _ _ hd h,smul_smul,← map_mul]
  rfl

/- If the twisted space at this level is a line, every vector in it
has the stated sign. This also proves existence of the line under
the at-most-one-dimensional condition. -/
include hf hs in
theorem harmonic_ramified_line (ℓ : V →ₗ[ℂ] ℂ)
    (hℓ : ∀ x : ℤ_[p], ℓ (ρ (N x) z) = ZMod.stdAddChar (r x))
    (U : Submodule ℂ V)
    (hU : ∀ y : V, y ∈ U ↔ ∀ a b c d : ℤ_[p], IsUnit (a*d-b*((q:ℤ_[p])^2*c)) →
      η (harmonicDeep D a b c d).det • ρ (harmonicDeep D a b c d) y = y)
    [FiniteDimensional ℂ U] (hu : Module.finrank ℂ U ≤ 1) :
    Module.finrank ℂ U = 1 ∧ ∀ y ∈ U, η (W).det • ρ W y = η (-1:ℚ_[p]) • y := by
  let x := harmonicGaussVector ρ z hD hp
  have hx : x ∈ U := (hU x).mpr (harmonic_gauss_fixed ρ z hD hp hf)
  have hn : (⟨x,hx⟩ : U) ≠ 0 := fun h =>
    harmonic_gauss_vector_ne ρ z hD hp ℓ hℓ (congrArg Subtype.val h)
  have hd : 0 < Module.finrank ℂ U := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_,hn⟩
  have he : Module.finrank ℂ U = 1 := by omega
  refine ⟨he,fun y hy => ?_⟩
  obtain ⟨s,hs'⟩ := exists_smul_eq_of_finrank_eq_one he hn (⟨y,hy⟩ : U)
  have h : s • x = y := congrArg Subtype.val hs'
  rw [← h,map_smul,smul_comm,show η (W).det • ρ W x = η (-1:ℚ_[p]) • x from
    harmonic_fricke_gauss ρ z hD hp hf hs,smul_comm s]

end QuadraticTwists.Hilbert.Hecke
