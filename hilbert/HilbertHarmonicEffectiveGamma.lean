import HilbertHarmonicPeterssonNew

/-! §22, lines 5090–5092. The effective level group consists of actual
permutations, so the central sign acts as the identity. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Matrix MeasureTheory
open scoped Classical
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ
set_option maxHeartbeats 2500000

def harmonicGammaMap (A : Mat) (z : ℂ) :=
  if 0 < z.im then harmonicMobius A z else z

theorem harmonic_gamma_upper (A : Mat) (det : A.det = 1) (z : ℂ) (hz : 0 < z.im) :
    (A 1 0:ℂ)*z + A 1 1 ≠ 0 ∧ 0 < (harmonicMobius A z).im := by
  rw [det_fin_two] at det
  have hd : (A 0 0:ℝ)*A 1 1 - A 0 1*(A 1 0:ℝ) = 1 := by exact_mod_cast det
  have h := harmonic_slash_factor
    (harmonicIntegralUnit ℝ (A 0 0) (A 0 1) (A 1 0) (A 1 1) det) _ _ _ _ rfl hd z hz
  simpa only [Complex.ofReal_intCast,harmonicMobius] using And.intro h.1 h.2.2.1

theorem harmonic_gamma_one (z : ℂ) : harmonicGammaMap 1 z = z := by
  simp [harmonicGammaMap,harmonicMobius]

theorem harmonic_gamma_mul (A B : Mat) (hb : B.det = 1) (z : ℂ) :
    harmonicGammaMap (A * B) z = harmonicGammaMap A (harmonicGammaMap B z) := by
  by_cases hz : 0 < z.im
  · obtain ⟨ne,pos⟩ := harmonic_gamma_upper B hb z hz
    simp only [harmonicGammaMap,if_pos hz,if_pos pos]
    unfold harmonicMobius
    rw [← div_div_div_cancel_right₀ ne]
    congr 1 <;> simp only [Matrix.mul_apply,Fin.sum_univ_two,Int.cast_add,Int.cast_mul] <;>
      field_simp <;> ring
  simp [harmonicGammaMap,hz]

theorem harmonic_gamma_inverse (A : Mat) (det : A.det = 1) :
    Function.LeftInverse (harmonicGammaMap (adjugate A)) (harmonicGammaMap A) ∧
    Function.RightInverse (harmonicGammaMap (adjugate A)) (harmonicGammaMap A) := by
  have hd : (adjugate A).det = 1 := by rw [det_adjugate,det,one_pow]
  constructor
  · intro z
    rw [← harmonic_gamma_mul _ _ det,adjugate_mul,det,one_smul,harmonic_gamma_one]
  intro z
  rw [← harmonic_gamma_mul _ _ hd,mul_adjugate,det,one_smul,harmonic_gamma_one]

def harmonicGammaPerm (A : Mat) (det : A.det = 1) : Equiv.Perm ℂ where
  toFun := harmonicGammaMap A
  invFun := harmonicGammaMap (adjugate A)
  left_inv := (harmonic_gamma_inverse A det).1
  right_inv := (harmonic_gamma_inverse A det).2

def harmonicGamma (N : ℕ) : Subgroup (Equiv.Perm ℂ) where
  carrier := {g | ∃ A : Mat, A.det = 1 ∧ (N:ℤ) ∣ A 1 0 ∧ ∀ z, g z = harmonicGammaMap A z}
  one_mem' := ⟨1,det_one,by simp,fun z => (harmonic_gamma_one z).symm⟩
  mul_mem' := by
    rintro g h ⟨A,ha,da,ga⟩ ⟨B,hb,db,gb⟩
    refine ⟨A*B,by rw [det_mul,ha,hb,one_mul],?_,?_⟩
    · rw [Matrix.mul_apply,Fin.sum_univ_two]
      exact dvd_add (dvd_mul_of_dvd_left da _) (dvd_mul_of_dvd_right db _)
    intro z
    change g (h z) = _
    rw [ga,gb,harmonic_gamma_mul _ _ hb]
  inv_mem' := by
    rintro g ⟨A,ha,da,ga⟩
    refine ⟨adjugate A,by rw [det_adjugate,ha,one_pow],?_,?_⟩
    · simpa [adjugate_fin_two] using da
    intro z
    apply g.injective
    rw [Equiv.Perm.apply_inv_self,ga]
    exact ((harmonic_gamma_inverse A ha).2 z).symm

theorem harmonic_effective_gamma (N : ℕ) : harmonicEffectiveLevel (harmonicGamma N) N := by
  refine ⟨?_,fun g => g.property,?_⟩
  · constructor
    intro g h he
    exact Subtype.ext (Equiv.ext he)
  intro A det dv
  exact ⟨⟨harmonicGammaPerm A det,A,det,dv,fun _ => rfl⟩,fun _ => rfl⟩

theorem harmonic_gamma_countable (N : ℕ) : Countable (harmonicGamma N) := by
  have act := (harmonic_effective_gamma N).2.1
  choose A det dv law using act
  have inj : Function.Injective A := by
    intro g h eq
    apply Subtype.ext
    apply Equiv.ext
    intro z
    change g • z = h • z
    rw [law,law,eq]
  have tuple : Function.Injective (fun B : Mat => (B 0 0,B 0 1,B 1 0,B 1 1)) := by
    intro B C he
    simp only [Prod.mk.injEq] at he
    ext i j
    fin_cases i <;> fin_cases j <;> simp [he.1,he.2.1,he.2.2.1,he.2.2.2]
  exact (tuple.comp inj).countable

def harmonicGammaMeas (N : ℕ) : MeasurableSpace (harmonicGamma N) := ⊤
attribute [local instance] harmonicGammaMeas harmonic_gamma_countable

theorem harmonic_gamma_singleton (N : ℕ) : MeasurableSingletonClass (harmonicGamma N) :=
  ⟨fun _ => trivial⟩
attribute [local instance] harmonic_gamma_singleton

theorem harmonic_gamma_measurable (N : ℕ) (g : harmonicGamma N) :
    Measurable (fun z : ℂ => g • z) := by
  obtain ⟨A,_,_,law⟩ := (harmonic_effective_gamma N).2.1 g
  simp_rw [law]
  apply Measurable.ite (measurableSet_lt measurable_const Complex.measurable_im)
  · unfold harmonicMobius
    fun_prop
  exact measurable_id

theorem harmonic_gamma_joint (N : ℕ) : MeasurableSMul₂ (harmonicGamma N) ℂ := by
  constructor
  have h : Measurable (fun p : ℂ × harmonicGamma N => p.2 • p.1) :=
    measurable_from_prod_countable (harmonic_gamma_measurable N)
  exact h.comp measurable_swap

theorem harmonic_gamma_action (N : ℕ) : MeasurableSMul (harmonicGamma N) ℂ := by
  letI := harmonic_gamma_joint N
  infer_instance

theorem harmonic_gamma_inclusion {m N : ℕ} (dvd : m ∣ N) :
    harmonicGamma N ≤ harmonicGamma m := by
  rintro g ⟨A,det,dv,law⟩
  exact ⟨A,det,dvd_trans (by exact_mod_cast dvd : (m:ℤ) ∣ N) dv,law⟩

/-- The level condition descends to the effective quotient. For a
matrix inducing the identity, evaluation at i and 2i suffices. -/
theorem harmonic_gamma_kernel (A : Mat) (det : A.det = 1)
    (eq : ∀ z, harmonicGammaMap A z = z) :
    A 1 0 = 0 ∧ A 0 1 = 0 ∧ A 0 0 = A 1 1 ∧ (A 1 1)^2 = 1 := by
  have fix (z : ℂ) (hz : 0 < z.im) :=
    (div_eq_iff (harmonic_gamma_upper A det z hz).1).mp
      (show harmonicMobius A z = z by simpa [harmonicGammaMap,hz] using eq z)
  have one := fix Complex.I (by simp)
  have two := fix (2 * Complex.I) (by simp)
  have hr := congrArg Complex.re one
  have hs := congrArg Complex.re two
  have hi := congrArg Complex.im one
  simp at hr hs hi
  have c : A 1 0 = 0 := by
    have : (A 1 0 : ℝ) = 0 := by linarith
    exact_mod_cast this
  have b : A 0 1 = 0 := by simp [c] at hr; exact hr
  have a : A 0 0 = A 1 1 := by exact_mod_cast hi
  refine ⟨c,b,a,?_⟩
  simpa [det_fin_two,c,a,pow_two] using det

theorem harmonic_gamma_membership (N : ℕ) (A : Mat) (det : A.det = 1) :
    harmonicGammaPerm A det ∈ harmonicGamma N ↔ (N:ℤ) ∣ A 1 0 := by
  refine ⟨?_,fun dv => ⟨A,det,dv,fun _ => rfl⟩⟩
  rintro ⟨B,hb,dv,law⟩
  let C := A * adjugate B
  have hinv : (adjugate B).det = 1 := by rw [det_adjugate,hb,one_pow]
  have hc : C.det = 1 := by unfold C; rw [det_mul,det,hinv,one_mul]
  have act (z) : harmonicGammaMap C z = z := by
    unfold C
    rw [harmonic_gamma_mul _ _ hinv]
    exact (law _).trans ((harmonic_gamma_inverse B hb).2 z)
  have zero := (harmonic_gamma_kernel C hc act).1
  have fac : C * B = A := by
    unfold C
    rw [Matrix.mul_assoc,adjugate_mul,hb,one_smul,Matrix.mul_one]
  rw [← fac,Matrix.mul_apply,Fin.sum_univ_two,zero,zero_mul,zero_add]
  exact dvd_mul_of_dvd_right dv _


theorem harmonic_gamma_transversal (p m : ℕ) (hp : p.Prime)
    (b d : ℤ) (bez : (p:ℤ)*d-(m:ℤ)*b = 1) (g : harmonicGamma m) :
    let R := fun q => harmonicGammaPerm (harmonicTraceRep p m b d q)
      (harmonic_trace_level p m b d bez q).1
    (∀ q, R q ∈ harmonicGamma m) ∧
    ∃! q, g.val * (R q)⁻¹ ∈ harmonicGamma (p*m) := by
  intro R
  refine ⟨fun q => (harmonic_gamma_membership m _ _).mpr
    (harmonic_trace_level p m b d bez q).2,?_⟩
  obtain ⟨A,ha,dv,act⟩ := g.property
  let B := harmonicTraceRep p m b d
  have test (q) : g.val * (R q)⁻¹ ∈ harmonicGamma (p*m) ↔
      (p:ℤ)*m ∣ A 1 0 * B q 1 1 - A 1 1 * B q 1 0 := by
    have hb : (B q).det = 1 := (harmonic_trace_level p m b d bez q).1
    have hi : (adjugate (B q)).det = 1 := by rw [det_adjugate,hb,one_pow]
    have hc : (A * adjugate (B q)).det = 1 := by rw [det_mul,ha,hi,one_mul]
    have eq : g.val * (R q)⁻¹ = harmonicGammaPerm _ hc := by
      ext z : 1
      change g.val (harmonicGammaMap (adjugate (B q)) z) = harmonicGammaMap (A * adjugate (B q)) z
      rw [act,harmonic_gamma_mul _ _ hi]
    rw [eq,harmonic_gamma_membership,Nat.cast_mul,Matrix.mul_apply,Fin.sum_univ_two,adjugate_fin_two]
    simp [sub_eq_add_neg]
  obtain ⟨q,hq,unique⟩ := harmonic_trace_cosets p m hp b d bez (A 0 0) (A 0 1) (A 1 0)
    (A 1 1) (by rwa [← det_fin_two]) dv
  exact ⟨q,(test q).mpr hq,fun j h => unique j ((test j).mp h)⟩

end QuadraticTwists.Hilbert.Hecke
