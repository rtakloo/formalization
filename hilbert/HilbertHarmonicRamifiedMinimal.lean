import HilbertHarmonicRamifiedFricke


/-! §22, lines 5100–5107. Detect the exact conductor exponent by
orthogonality of the ramified Gauss translate to the two old spaces.
Use the generic newform dimension theorem (Schmidt 1.2.1(ii))
and a single Whittaker test at the unknown conductor, without a twisted conductor formula. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Matrix Finset
open scoped Classical InnerProductSpace
set_option maxHeartbeats 1300000

variable {D : ℤ} {p : ℕ} [Fact p.Prime]
local notation "q" => rationalModulus D p
local notation "R" => ZMod q
local notation "r" => rationalReduction D p
local notation "e" => rationalExponent D p
local notation "K" => ℚ_[p]
local notation "O" => ℤ_[p]
local notation "W" => (!![(0:ℚ_[p]),1;-((q:ℚ_[p])^2),0] : Matrix (Fin 2) (Fin 2) ℚ_[p])
local notation "L" => harmonicLift D p
local notation "N" => harmonicShear D p

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : Matrix (Fin 2) (Fin 2) ℚ_[p] →* Module.End ℂ V) (z : V)
    (hD : rationalFundamental D) (hp : p ∈ D.natAbs.primeFactors)
local notation "χ" => Classical.choose (rational_restriction_primitive hD hp)
local notation "η" => harmonicPadicChar hD hp
variable [NeZero (rationalModulus D p)]
    (hf : harmonicIwahoriFixed (p:=p) ρ z)
    (hs : ∀ (t : ℚ_[p]), t ≠ 0 → ∀ g : Matrix (Fin 2) (Fin 2) ℚ_[p], ρ (t • g) = ρ g)
    (hi : ∀ g : Matrix (Fin 2) (Fin 2) ℚ_[p], g.det ≠ 0 →
      ∀ u v : V, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u,v⟫_ℂ)
local notation "G" => harmonicGaussVector ρ z hD hp

omit [NeZero (rationalModulus D p)] in
theorem harmonic_last_unit :
    ∃ t : Rˣ, χ t.val ≠ 1 ∧ ∀ u : Rˣ,
      (p:O)^(e-1) ∣ L (t*u) - L u := by
  have ha : 0 < e := by unfold rationalExponent; split_ifs <;> decide
  have hb := (harmonic_padic_conductor hD hp (e-1)).not.mpr (by omega)
  push_neg at hb
  obtain ⟨v,hv,hn⟩ := hb
  rw [harmonic_padic_unit] at hn
  let t := Units.map ((r).toMonoidHom) v
  refine ⟨t,hn,fun u => ?_⟩
  have hd : (p:O)^(e-1) ∣ v.val-1 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker,map_sub,hv,map_one,sub_self]
  have hq : (p:O)^(e-1) ∣ (q:O) := by
    rw [rational_modulus_pow,Nat.cast_pow]
    exact pow_dvd_pow _ (Nat.sub_le _ _)
  have hl : (q:O) ∣ L (t*u) - v.val * L u := by
    apply harmonic_reduction_dvd
    rw [map_sub,map_mul,harmonic_reduce_lift,harmonic_reduce_lift,Units.val_mul]
    exact sub_self _
  convert dvd_add (hq.trans hl) (dvd_mul_of_dvd_left hd (L u)) using 1
  ring

include hi in
theorem harmonic_gauss_orth (y : V)
    (hy : ∀ x : O, ρ !![(1:K),(x:K)/p;0,1] y = y) :
    ⟪y,G⟫_ℂ = 0 := by
  obtain ⟨t,ht,hd⟩ := harmonic_last_unit hD hp
  have hn : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hc : 0 < e := by unfold rationalExponent; split_ifs <;> decide
  have hstep (u : Rˣ) : ⟪y,ρ (N (L (t*u))) z⟫_ℂ = ⟪y,ρ (N (L u)) z⟫_ℂ := by
    obtain ⟨x,hx⟩ := hd u
    have hk : ((L (t*u)):K) - (L u:K) = (p:K)^(e-1)*x := by
      simpa using congrArg (fun a : O => (a:K)) hx
    have hq : (q:K) = (p:K)^(e-1)*p := by
      rw [rational_modulus_pow,Nat.cast_pow,← pow_succ,Nat.sub_add_cancel hc]
    let A := !![(1:K),(x:K)/p;0,1]
    have hn' : (p:K)^(e-1) ≠ 0 := pow_ne_zero _ hn
    have he : N (L (t*u)) = A * N (L u) := by
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [A,harmonicShear,Matrix.mul_apply,Fin.sum_univ_two,hq]
      field_simp
      linear_combination ((p:K)^2*(p:K)^(e-1))*hk
    have hw := hi A (by simp [A,Matrix.det_fin_two]) y (ρ (N (L u)) z)
    rw [show ρ A y = y from hy x] at hw
    rw [he,map_mul,Module.End.mul_apply,hw]
  have h : ⟪y,G⟫_ℂ = χ t.val * ⟪y,G⟫_ℂ := by
    unfold harmonicGaussVector
    simp only [inner_sum,inner_smul_right,Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft t).symm _ _ ?_
    intro u
    obtain ⟨w,rfl⟩ := (Equiv.mulLeft t).surjective u
    rw [Equiv.symm_apply_apply]
    change χ (t*w).val * ⟪y,ρ (N (L (t*w))) z⟫_ℂ = _
    rw [hstep,Units.val_mul,map_mul,mul_assoc]
  exact (mul_eq_zero.mp (show (χ t.val-1)*⟪y,G⟫_ℂ = 0 by
    rw [sub_mul,one_mul,← h,sub_self])).resolve_left (sub_ne_zero.mpr ht)

include hf hs hi in
theorem harmonic_gauss_lower_orth (y : V)
    (hy : ∀ x : O, ρ !![(1:K),0;(p:K)^(2*e-1)*(x:K),1] y = y) :
    ⟪y,G⟫_ℂ = 0 := by
  have hn : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hc : 0 < e := by unfold rationalExponent; split_ifs <;> decide
  have hq : (q:K)^2 = (p:K)^(2*e-1)*p := by
    rw [rational_modulus_pow,Nat.cast_pow,← pow_mul,← pow_succ,Nat.sub_add_cancel (by omega),
      mul_comm e]
  have horth : ⟪ρ W y,G⟫_ℂ = 0 := by
    apply harmonic_gauss_orth ρ z hD hp hi
    intro x
    have eq : !![(1:K),(x:K)/p;0,1] * W =
        W * !![(1:K),0;(p:K)^(2*e-1)*((-x:O):K),1] := by
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply,Fin.sum_univ_two,hq]; field_simp; ring
    rw [← Module.End.mul_apply,← map_mul,eq,map_mul,Module.End.mul_apply,hy]
  have hw := harmonic_fricke_gauss ρ z hD hp hf hs
  have hd : (W).det = (q:K)^2 := by simp [Matrix.det_fin_two]
  rw [hd,map_pow,harmonic_padic_sq hD hp _ (Nat.cast_ne_zero.mpr (NeZero.ne q)),one_smul] at hw
  rw [← hi W (by rw [hd]; exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))) y G,
    hw,inner_smul_right,horth,mul_zero]

def harmonicPrimeLevel {p : ℕ} [Fact p.Prime] (n : ℕ) (a b x d : ℤ_[p]) :
    Matrix (Fin 2) (Fin 2) ℚ_[p] :=
  !![(a:ℚ_[p]),(b:ℚ_[p]);(p:ℚ_[p])^n*(x:ℚ_[p]),(d:ℚ_[p])]

def harmonicOldDiagonal (p : ℕ) [Fact p.Prime] (j : ℕ) :
    Matrix (Fin 2) (Fin 2) ℚ_[p] :=
  !![1,0;0,(p:ℚ_[p])^j]

variable (U : ℕ → Submodule ℂ V)
    (hU : ∀ n y, y ∈ U n ↔ ∀ a b x d : ℤ_[p], IsUnit (a*d-b*((p:ℤ_[p])^n*x)) →
      harmonicPadicChar hD hp (harmonicPrimeLevel n a b x d).det • ρ (harmonicPrimeLevel n a b x d) y = y)

omit [NeZero (rationalModulus D p)] in
include hU in
theorem harmonic_old_diagonal_mem (n j : ℕ) {c : ℕ} (hj : c+j ≤ n)
    {y : V} (hy : y ∈ U c) : ρ (harmonicOldDiagonal p j) y ∈ U n := by
  refine (hU n _).mpr ?_
  intro a b x d hd
  let b' := b*(p:O)^j
  let x' := (p:O)^(n-(c+j))*x
  have he : a*d-b'*((p:O)^c*x') = a*d-b*((p:O)^n*x) := by
    have eq : (p:O)^n = (p:O)^c*(p:O)^j*(p:O)^(n-(c+j)) := by
      rw [← pow_add,← pow_add,Nat.add_sub_of_le hj]
    unfold b' x'
    rw [eq]
    ring
  have hfix := (hU c y).mp hy a b' x' d (he.symm ▸ hd)
  have eq : (p:K)^n = (p:K)^c*(p:K)^j*(p:K)^(n-(c+j)) := by
    rw [← pow_add,← pow_add,Nat.add_sub_of_le hj]
  have hm : harmonicPrimeLevel n a b x d * harmonicOldDiagonal p j =
      harmonicOldDiagonal p j * harmonicPrimeLevel c a b' x' d := by
    apply Matrix.ext; intro i k
    fin_cases i <;> fin_cases k <;>
      simp [harmonicOldDiagonal,harmonicPrimeLevel,Matrix.mul_apply,Fin.sum_univ_two,b',x',eq] <;> ring
  have hdet : (harmonicPrimeLevel n a b x d).det = (harmonicPrimeLevel c a b' x' d).det := by
    simp [harmonicPrimeLevel,Matrix.det_fin_two,b',x',eq]
    ring
  rw [← Module.End.mul_apply,← map_mul,hm,map_mul,Module.End.mul_apply,hdet,← map_smul,hfix]

omit [NeZero (rationalModulus D p)] in
include hU in
theorem harmonic_shift_fixed {c : ℕ} {y : V} (hy : y ∈ U c) (j : ℕ) :
    ∀ x : O, ρ !![(1:K),(x:K)/p;0,1] (ρ (harmonicOldDiagonal p (j+1)) y) =
      ρ (harmonicOldDiagonal p (j+1)) y := by
  intro x
  let b := x*(p:O)^j
  have hfix := (hU c y).mp hy 1 b 0 1 (by simp)
  simp [harmonicPrimeLevel,Matrix.det_fin_two] at hfix
  have hn : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hm : !![(1:K),(x:K)/p;0,1] * harmonicOldDiagonal p (j+1) =
      harmonicOldDiagonal p (j+1) * !![(1:K),(b:K);0,1] := by
    apply Matrix.ext; intro i k
    fin_cases i <;> fin_cases k <;>
      simp [harmonicOldDiagonal,b,pow_succ,Matrix.mul_apply,Fin.sum_univ_two]
    field_simp; ring
  rw [← Module.End.mul_apply,← map_mul,hm,map_mul,Module.End.mul_apply]
  exact congrArg (ρ (harmonicOldDiagonal p (j+1))) hfix

include hU hf hs hi in
theorem harmonic_prior_orth {c : ℕ} (hc : c < 2*e) {y : V} (hy : y ∈ U c) :
    ⟪y,G⟫_ℂ = 0 := by
  apply harmonic_gauss_lower_orth ρ z hD hp hf hs hi
  intro x
  have he := (hU c y).mp hy 1 0 ((p:O)^(2*e-1-c)*x) 1 (by simp)
  have eq : (p:K)^(2*e-1) = (p:K)^c*(p:K)^(2*e-1-c) := by
    rw [← pow_add,Nat.add_sub_of_le (by omega : c ≤ 2*e-1)]
  simpa [harmonicPrimeLevel,Matrix.det_fin_two,eq,mul_assoc] using he

omit [NeZero (rationalModulus D p)] in
include hU hi in
theorem harmonic_shift_independent {c : ℕ} {y : V} (hy : y ∈ U c)
    (x : O) (hx : ρ !![(1:K),(x:K)/p;0,1] y ≠ y) (n : ℕ) :
    LinearIndependent ℂ (fun j : Fin n => ρ (harmonicOldDiagonal p j.val) y) := by
  let A := !![(1:K),(x:K)/p;0,1]
  let B := harmonicOldDiagonal p 1
  let f : ℕ → V := fun j => ρ (harmonicOldDiagonal p j) y
  have hzero : f 0 = y := by
    have h : harmonicOldDiagonal p 0 = 1 := by
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [harmonicOldDiagonal,Matrix.one_apply]
    simp [f,h]
  have hstep (j : ℕ) : f (j+1) = ρ B (f j) := by
    have h : harmonicOldDiagonal p (j+1) = B * harmonicOldDiagonal p j := by
      apply Matrix.ext; intro i k
      fin_cases i <;> fin_cases k <;>
        simp [B,harmonicOldDiagonal,Matrix.mul_apply,Fin.sum_univ_two,pow_succ,mul_comm]
    simp [f,h]
  have hn : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hb : B.det ≠ 0 := by simp [B,harmonicOldDiagonal,Matrix.det_fin_two,hn]
  change LinearIndependent ℂ (fun j : Fin n => f j.val)
  induction n with
  | zero => exact linearIndependent_empty_type
  | succ n ih =>
    rw [Fintype.linearIndependent_iff]
    intro a ha
    rw [Fin.sum_univ_succ] at ha
    simp only [Fin.val_zero,Fin.val_succ,hzero] at ha
    have hw := congrArg (ρ A) ha
    simp only [map_add,map_zero,map_smul,map_sum,
      show ∀ j : ℕ, ρ A (f (j+1)) = f (j+1) from
        fun j => harmonic_shift_fixed ρ hD hp U hU hy j x] at hw
    have h0 : a 0 = 0 := by
      by_contra he
      apply hx
      exact smul_right_injective V he (add_right_cancel (hw.trans ha.symm))
    rw [h0,zero_smul,zero_add] at ha
    simp only [hstep,← map_smul,← map_sum] at ha
    have he : (∑ i : Fin n, a i.succ • f i.val) = 0 := by
      apply (inner_self_eq_zero (𝕜:=ℂ)).mp
      rw [← hi B hb,ha,inner_zero_left]
    intro i
    refine Fin.cases h0 ?_ i
    exact (Fintype.linearIndependent_iff.mp ih (fun j => a j.succ) he)

include hU hi hf hs in
theorem harmonic_ramified_minimal (ℓ : V →ₗ[ℂ] ℂ)
    (hℓ : ∀ x : O, ℓ (ρ (N x) z) = ZMod.stdAddChar (r x))
    (c : ℕ) [∀ n, FiniteDimensional ℂ (U n)]
    (dim : ∀ n, Module.finrank ℂ (U n) = n+1-c)
    (y : V) (hy : y ∈ U c) (x : O) (hx : ρ !![(1:K),(x:K)/p;0,1] y ≠ y) :
    c = 2*e ∧ (∀ n < 2*e, U n = ⊥) ∧ Module.finrank ℂ (U (2*e)) = 1 ∧
      ∀ v ∈ U (2*e), η (W).det • ρ W v = η (-1:K) • v := by
  have hlevel (v : V) : v ∈ U (2*e) ↔ ∀ a b t d : O, IsUnit (a*d-b*((q:O)^2*t)) →
      η (harmonicDeep D a b t d).det • ρ (harmonicDeep D a b t d) v = v := by
    rw [hU]
    simp only [harmonicPrimeLevel,harmonicDeep,rational_modulus_pow,Nat.cast_pow,← pow_mul,
      mul_comm e]
  have hG : G ∈ U (2*e) := (hlevel G).mpr (harmonic_gauss_fixed ρ z hD hp hf)
  have hne : G ≠ 0 := harmonic_gauss_vector_ne ρ z hD hp ℓ hℓ
  have hd := dim (2*e)
  have hc : c = 2*e := by
    have hpos : 0 < Module.finrank ℂ (U (2*e)) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨G,hG⟩,fun h => hne (congrArg Subtype.val h)⟩
    by_contra h
    have lt : c < 2*e := by omega
    let f := fun j : Fin (2*e+1-c) => ρ (harmonicOldDiagonal p j.val) y
    have hspan : Submodule.span ℂ (Set.range f) = U (2*e) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        exact harmonic_old_diagonal_mem ρ hD hp U hU _ _ (by omega) hy
      have hli : LinearIndependent ℂ f := harmonic_shift_independent ρ hD hp hi U hU hy x hx _
      rw [finrank_span_eq_card hli,Fintype.card_fin,hd]
    have hz : ∀ u ∈ Submodule.span ℂ (Set.range f), ⟪u,G⟫_ℂ = 0 := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨j,rfl⟩ := hu
        unfold f
        cases j.val with
        | zero =>
          have h0 : harmonicOldDiagonal p 0 = 1 := by
            apply Matrix.ext; intro i k
            fin_cases i <;> fin_cases k <;> simp [harmonicOldDiagonal,Matrix.one_apply]
          rw [h0,map_one,Module.End.one_apply]
          exact harmonic_prior_orth ρ z hD hp hf hs hi U hU lt hy
        | succ j =>
          exact harmonic_gauss_orth ρ z hD hp hi _ (harmonic_shift_fixed ρ hD hp U hU hy j)
      | zero => exact inner_zero_left _
      | add _ _ _ _ ha hb => rw [inner_add_left,ha,hb,add_zero]
      | smul _ _ _ ha => rw [inner_smul_left,ha,mul_zero]
    rw [hspan] at hz
    exact hne (inner_self_eq_zero.mp (hz _ hG))
  refine ⟨hc,?_,harmonic_ramified_line ρ z hD hp hf hs ℓ hℓ _ hlevel (by omega)⟩
  intro n hn
  exact Submodule.finrank_eq_zero.mp (by rw [dim]; omega)

end QuadraticTwists.Hilbert.Hecke
