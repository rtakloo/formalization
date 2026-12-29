import HilbertHarmonicTwistGram
import HilbertResidueBalls

/-! §29, lines 7008–7014. The determinant shells in spherical
inversion are the full shells of §24. Count the neighbours by
reducing the two rows modulo the maximal ideal. A zero reduction
contributes every line, explaining the lower-order shell.
The Gram entry of §23 then gives the coefficient of Knightly–Li
[KL], Proposition 4.4 on the realized dual, including the Haar
normalization and the initial case used in inversion. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsLocalRing MeasureTheory Finset Matrix
open scoped Classical InnerProductSpace
attribute [local instance] localMeas localBorel localProper hHaar
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000

theorem harmonic_residue_lines {k : Type} [Field k] [Fintype k]
    (x y : Fin 2 → k) (h : x 0*y 1 = x 1*y 0) :
    (if (∀ j, y j = 0) then (1:ℂ) else 0) +
      (∑ b : k, if (∀ j, x j = b*y j) then (1:ℂ) else 0) =
      1 + if (∀ j, x j = 0) ∧ (∀ j, y j = 0) then (Fintype.card k:ℂ) else 0 := by
  by_cases hy : ∀ j, y j = 0
  · simp [hy]
  have he : ∃ b, ∀ j, x j = b*y j := by
    by_cases h0 : y 0 = 0
    · have h1 : y 1 ≠ 0 := fun e => hy (by intro j; fin_cases j <;> assumption)
      refine ⟨x 1 / y 1,?_⟩
      intro j
      fin_cases j
      · simp only [Fin.zero_eta,h0,mul_zero] at h ⊢
        exact (mul_eq_zero.mp h).resolve_right h1
      exact (div_mul_cancel₀ _ h1).symm
    refine ⟨x 0 / y 0,?_⟩
    intro j
    fin_cases j
    · exact (div_mul_cancel₀ _ h0).symm
    change x 1 = x 0 / y 0 * y 1
    field_simp
    exact h.symm
  obtain ⟨b,hb⟩ := he
  push_neg at hy
  obtain ⟨j,hj⟩ := hy
  have e (c : k) : (∀ i, x i = c*y i) ↔ c = b := by
    refine ⟨fun hc => mul_right_cancel₀ hj ((hc j).symm.trans (hb j)),?_⟩
    rintro rfl
    exact hb
  simp only [e,if_neg (show ¬ ∀ i, y i = 0 from fun H => hj (H j))]
  simp [show ¬ ∀ i, y i = 0 from fun H => hj (H j)]

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "O" => w.maximalIdeal.adicCompletionIntegers F
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "k₀" => O ⧸ maximalIdeal O
local notation "π₀" => Ideal.Quotient.mk (maximalIdeal O)
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

def harmonicNeighbor (a : K) (b : Option O) : M₂ :=
  match b with
  | none => !![1,0;0,a]
  | some c => !![a,-a*(c:K);0,1]

theorem harmonic_neighbor_det (a : K) (b : Option O) :
    (harmonicNeighbor w a b).det = a := by
  cases b <;> simp [harmonicNeighbor,det_fin_two]

theorem harmonic_rescale (M : M₂) (r : ℕ) (t : K)
    (ht : ‖t‖^2 * ‖M.det‖ = q^(-(r:ℝ))) :
    integralMatrix w M r ↔ ∀ i j, ‖t*M i j‖ ≤ 1 := by
  refine ⟨?_,fun h => ⟨t,ht,h⟩⟩
  rintro ⟨s,hs,h⟩ i j
  have hq : 0 < q := by exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have e := mul_right_cancel₀ (right_ne_zero_of_mul (ht.trans_ne
    (Real.rpow_pos_of_pos hq _).ne')) (ht.trans hs.symm)
  have en : ‖t‖ = ‖s‖ := by nlinarith [norm_nonneg t,norm_nonneg s]
  rw [norm_mul,en,← norm_mul]
  exact h i j

theorem harmonic_neighbor_criterion (a : K) (ha : ‖a‖ = q)
    (b : Option O) (M : M₂) (t : K) :
    (∀ i j, ‖t*(harmonicNeighbor w a b * M) i j‖ ≤ 1) ↔
      (∀ i j, ‖t*M i j‖ ≤ 1) ∧
      match b with
      | none => ∀ j, ‖t*M 1 j‖ ≤ q⁻¹
      | some c => ∀ j, ‖t*M 0 j - (c:K)*(t*M 1 j)‖ ≤ q⁻¹ := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hq' := (inv_lt_one_of_one_lt₀ hq).le
  have step (x : K) : ‖a*x‖ ≤ 1 ↔ ‖x‖ ≤ q⁻¹ := by
    rw [norm_mul,ha,← le_inv_mul_iff₀ (zero_lt_one.trans hq),mul_one]
  cases b with
  | none =>
    have e (j) : t*(harmonicNeighbor w a none*M) 1 j = a*(t*M 1 j) := by
      simp [harmonicNeighbor,Matrix.mul_apply,Fin.sum_univ_two,mul_left_comm]
    have f (j) : t*(harmonicNeighbor w a none*M) 0 j = t*M 0 j := by
      simp [harmonicNeighbor,Matrix.mul_apply,Fin.sum_univ_two]
    constructor
    · intro h
      have hy (j) : ‖t*M 1 j‖ ≤ q⁻¹ := (step _).mp (by rw [← e]; exact h 1 j)
      refine ⟨?_,hy⟩
      intro i j
      fin_cases i
      · exact (f j) ▸ h 0 j
      exact (hy j).trans hq'
    rintro ⟨h,h'⟩ i j
    fin_cases i
    · exact (f j).symm ▸ h 0 j
    exact (e j).symm ▸ (step _).mpr (h' j)
  | some c =>
    have hc := (completion_le w.maximalIdeal (c:K)).mpr c.property
    have e (j) : t*(harmonicNeighbor w a (some c)*M) 0 j =
        a*(t*M 0 j - (c:K)*(t*M 1 j)) := by
      simp [harmonicNeighbor,Matrix.mul_apply,Fin.sum_univ_two]
      ring
    have f (j) : t*(harmonicNeighbor w a (some c)*M) 1 j = t*M 1 j := by
      simp [harmonicNeighbor,Matrix.mul_apply,Fin.sum_univ_two]
    constructor
    · intro h
      have hy (j) := (f j) ▸ h 1 j
      have hx (j) : ‖t*M 0 j - (c:K)*(t*M 1 j)‖ ≤ q⁻¹ :=
        (step _).mp (by rw [← e]; exact h 0 j)
      refine ⟨?_,hx⟩
      intro i j
      fin_cases i
      · have le := (IsUltrametricDist.norm_add_le_max (t*M 0 j - (c:K)*(t*M 1 j))
          ((c:K)*(t*M 1 j))).trans (max_le ((hx j).trans hq')
            (by rw [norm_mul]; exact mul_le_one₀ hc (norm_nonneg _) (hy j)))
        rwa [sub_add_cancel] at le
      exact hy j
    rintro ⟨h,h'⟩ i j
    fin_cases i
    · change ‖t*(harmonicNeighbor w a (some c)*M) 0 j‖ ≤ 1
      rw [e,step]; exact h' j
    change ‖t*(harmonicNeighbor w a (some c)*M) 1 j‖ ≤ 1
    rw [f]; exact h 1 j

theorem harmonic_neighbor_scale (a : K) (ha : ‖a‖ = q)
    (b : Option O) (M : M₂) (r : ℕ) (t : K) :
    ‖t‖^2 * ‖(harmonicNeighbor w a b * M).det‖ = q^(-(r:ℝ)) ↔
    ‖t‖^2 * ‖M.det‖ = q^(-((r+1:ℕ):ℝ)) := by
  have hp : 0 < q := by exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  rw [det_mul,norm_mul,harmonic_neighbor_det,ha,Nat.cast_add,Nat.cast_one,
    neg_add,Real.rpow_add hp,Real.rpow_neg_one,← div_eq_mul_inv,eq_div_iff hp.ne']
  ring_nf

theorem harmonic_lower_scale (a : K) (ha : ‖a‖ = q)
    (M : M₂) (r : ℕ) (t : K) :
    ‖a*t‖^2 * ‖M.det‖ = q^(-(r:ℝ)) ↔
    ‖t‖^2 * ‖M.det‖ = q^(-((r+1+1:ℕ):ℝ)) := by
  have hp : 0 < q := by exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  rw [norm_mul,ha, Nat.cast_add,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two,
    neg_add,Real.rpow_add hp,Real.rpow_neg hp.le 2,Real.rpow_two,
    ← div_eq_mul_inv,eq_div_iff (pow_ne_zero 2 hp.ne')]
  ring_nf

theorem harmonic_scaled_det (M : M₂) (t : K) :
    ‖t*M 0 0 * (t*M 1 1) - t*M 0 1 * (t*M 1 0)‖ = ‖t‖^2 * ‖M.det‖ := by
  rw [← norm_pow,← norm_mul,det_fin_two]
  congr 1
  ring

theorem harmonic_lower_test (a : K) (ha : ‖a‖ = q) (M : M₂)
    (r : ℕ) (t : K) (ht : ‖t‖^2 * ‖M.det‖ = q^(-((r+1:ℕ):ℝ))) :
    (∀ i j, ‖t*M i j‖ ≤ q⁻¹) ↔ r ≠ 0 ∧ integralMatrix w M (r-1) := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hp := zero_lt_one.trans hq
  cases r with
  | zero =>
    simp only [Nat.zero_add,Nat.cast_one,Real.rpow_neg_one] at ht
    refine ⟨?_,fun h => (h.1 rfl).elim⟩
    intro h
    have e (i j k l) : ‖t*M i j * (t*M k l)‖ < q⁻¹ := by
      rw [norm_mul]
      exact (mul_le_mul (h i j) (h k l) (norm_nonneg _) (inv_pos.mpr hp).le).trans_lt
        (mul_lt_of_lt_one_right (inv_pos.mpr hp) (inv_lt_one_of_one_lt₀ hq))
    have hh := (show ‖t*M 0 0 * (t*M 1 1) - t*M 0 1 * (t*M 1 0)‖ ≤
        max ‖t*M 0 0 * (t*M 1 1)‖ ‖t*M 0 1 * (t*M 1 0)‖ by
          rw [sub_eq_add_neg]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])).trans_lt
      (max_lt (e 0 0 1 1) (e 0 1 1 0))
    rw [harmonic_scaled_det,ht] at hh
    exact (lt_irrefl _ hh).elim
  | succ r =>
    rw [Nat.succ_sub_one,harmonic_rescale w M r (a*t)
      ((harmonic_lower_scale w a ha M r t).mpr ht),and_iff_right (Nat.succ_ne_zero r)]
    simp only [mul_assoc,norm_mul,ha,← le_inv_mul_iff₀ hp,mul_one]

def harmonicCount (M : M₂) (r : ℕ) : ℂ := if integralMatrix w M r then 1 else 0

/-- In a nonempty outer shell reduce one integral representative.
Its reduction has rank at most one. Rank zero is precisely the inner
shell, with the determinant excluding rank zero at the initial step. -/
theorem harmonic_count_neighbors [Fintype (k₀)] (a : K) (ha : ‖a‖ = q)
    (lift : k₀ → O) (hl : ∀ x, π₀ (lift x) = x) (M : M₂) (r : ℕ) :
    harmonicCount w (harmonicNeighbor w a none*M) r +
      (∑ x : k₀, harmonicCount w (harmonicNeighbor w a (some (lift x))*M) r) =
    harmonicCount w M (r+1) +
      (q:ℂ) * (if r = 0 then 0 else harmonicCount w M (r-1)) := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hp := zero_lt_one.trans hq
  by_cases h : integralMatrix w M (r+1)
  · rw [show harmonicCount w M (r+1) = 1 from if_pos h]
    obtain ⟨t,ht,hM⟩ := h
    let V (i j : Fin 2) : O := ⟨t*M i j,(completion_le w.maximalIdeal _).mp (hM i j)⟩
    let x := fun j => π₀ (V 0 j)
    let y := fun j => π₀ (V 1 j)
    have hd : x 0*y 1 = x 1*y 0 := by
      unfold x y
      rw [← map_mul,← map_mul,residue_equal]
      change ‖t*M 0 0 * (t*M 1 1) - t*M 0 1 * (t*M 1 0)‖ ≤ _
      rw [harmonic_scaled_det,ht,← Real.rpow_neg_one]
      apply Real.rpow_le_rpow_of_exponent_le hq.le
      simp
    have z (i j) : π₀ (V i j) = 0 ↔ ‖t*M i j‖ ≤ q⁻¹ := by
      rw [← map_zero (π₀),residue_equal]
      change ‖t*M i j - 0‖ ≤ _ ↔ _
      rw [sub_zero]
    have h₁ : (∀ j, y j = 0) ↔ integralMatrix w (harmonicNeighbor w a none*M) r := by
      rw [harmonic_rescale w _ _ t ((harmonic_neighbor_scale w a ha none M r t).mpr ht),
        harmonic_neighbor_criterion w a ha,and_iff_right hM]
      exact forall_congr' (z 1)
    have h₂ (b : k₀) : (∀ j, x j = b*y j) ↔
        integralMatrix w (harmonicNeighbor w a (some (lift b))*M) r := by
      rw [harmonic_rescale w _ _ t ((harmonic_neighbor_scale w a ha _ M r t).mpr ht),
        harmonic_neighbor_criterion w a ha,and_iff_right hM]
      apply forall_congr'
      intro j
      change π₀ (V 0 j) = b * π₀ (V 1 j) ↔ _
      conv_lhs => rhs; lhs; rw [← hl b]
      rw [← map_mul,residue_equal]
      rfl
    have h₃ : (∀ j, x j = 0) ∧ (∀ j, y j = 0) ↔ r ≠ 0 ∧ integralMatrix w M (r-1) := by
      rw [← harmonic_lower_test w a ha M r t ht]
      unfold x y
      simp only [z]
      constructor
      · rintro ⟨h₀,h₁'⟩ i
        fin_cases i <;> assumption
      exact fun h => ⟨h 0,h 1⟩
    have hc : Fintype.card (k₀) = Ideal.absNorm w.maximalIdeal.asIdeal :=
      Nat.card_eq_fintype_card.symm.trans (completion_card w.maximalIdeal)
    letI := Ideal.Quotient.field (maximalIdeal O)
    have e := harmonic_residue_lines x y hd
    simp only [h₃] at e
    simp only [h₁,h₂,hc] at e
    unfold harmonicCount
    rw [e]
    by_cases hr : r = 0
    · simp [hr]
    by_cases hi : integralMatrix w M (r-1) <;> simp [hr,hi]
  have hn (b : Option O) : ¬ integralMatrix w (harmonicNeighbor w a b*M) r := by
    rintro ⟨t,ht,hM⟩
    exact h ⟨t,(harmonic_neighbor_scale w a ha b M r t).mp ht,
      ((harmonic_neighbor_criterion w a ha b M t).mp hM).1⟩
  have hlo : r ≠ 0 → ¬ integralMatrix w M (r-1) := by
    intro hr
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
    rw [Nat.succ_sub_one]
    rintro ⟨s,hs,hM⟩
    have ha' : a ≠ 0 := norm_pos_iff.mp (ha.symm ▸ hp)
    let t := a⁻¹*s
    have ht := (harmonic_lower_scale w a ha M n t).mp (by
      unfold t
      rwa [mul_inv_cancel_left₀ ha'])
    have he := (harmonic_lower_test w a ha M (n+1) t ht).mpr
      ⟨Nat.succ_ne_zero _,by rw [Nat.add_sub_cancel]; exact ⟨s,hs,hM⟩⟩
    exact h ⟨t,ht,fun i j => (he i j).trans (inv_lt_one_of_one_lt₀ hq).le⟩
  by_cases hr : r = 0
  · simp only [harmonicCount,if_neg (hn _),if_neg h,if_pos hr,sum_const_zero,mul_zero]
  simp only [harmonicCount,if_neg (hn _),if_neg h,if_neg hr,if_neg (hlo hr),sum_const_zero,mul_zero]

variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d) (D : MixedFamily w L)
local notation "a₀" => D.family.a
local notation "f₁" => frickeRep w a₀ D.family.ne 1

def harmonicRaw (r : ℕ) (g : L.D.G) : ℂ :=
  (shellWeight w r : ℂ)⁻¹ * harmonicShell w L r g

theorem harmonic_raw_lift (m : InvertibleAt w) (r : ℕ) :
    harmonicRaw w L r (L.H.e (projAt w m)) = harmonicCount w m.val r := by
  have e : L.H.e (projAt w m) = originalEquiv w L (pglAtHomeo w (projAt w m)) := by
    change _ = L.H.e ((pglAtHomeo w).symm (pglAtHomeo w (projAt w m)))
    rw [Homeomorph.symm_apply_apply]
  rw [harmonicRaw,harmonicShell,Function.comp_apply,e,ContinuousMulEquiv.symm_apply_apply,
    pgl_shell_lift,sphericalMatrix,harmonicCount]
  split
  · exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (shell_positive w r).ne')
  exact mul_zero _

def harmonicStep (b : Option O) : L.D.G :=
  L.H.e (projAt w ⟨harmonicNeighbor w a₀ b,by rw [harmonic_neighbor_det]; exact D.family.ne⟩)

theorem harmonic_raw_recursion [Fintype (k₀)] (ha : ‖a₀‖ = q)
    (lift : k₀ → O) (hl : ∀ x, π₀ (lift x) = x) (r : ℕ) (g : L.D.G) :
    harmonicRaw w L r (harmonicStep w L D none*g) +
      (∑ x : k₀, harmonicRaw w L r (harmonicStep w L D (some (lift x))*g)) =
    harmonicRaw w L (r+1) g + (q:ℂ)*(if r = 0 then 0 else harmonicRaw w L (r-1) g) := by
  obtain ⟨y,rfl⟩ := L.H.e.surjective g
  obtain ⟨m,rfl⟩ := Quotient.mk_surjective y
  change harmonicRaw w L r (harmonicStep w L D none*L.H.e (projAt w m)) +
    (∑ x : k₀, harmonicRaw w L r (harmonicStep w L D (some (lift x))*L.H.e (projAt w m))) =
      harmonicRaw w L (r+1) (L.H.e (projAt w m)) +
        (q:ℂ)*(if r = 0 then 0 else harmonicRaw w L (r-1) (L.H.e (projAt w m)))
  simp only [harmonicStep,← L.H.mul,harmonic_raw_lift]
  exact harmonic_count_neighbors w a₀ ha lift hl m.val r

theorem harmonic_step_gram (hc : BallConductor (F:=F) w τ d)
    (σ : L.D.Ω) (v : L.D.X σ) (hv : v ∈ invariantSpace L.D (D.family.levels 0) σ)
    (hn : ‖v‖ = 1) (b : Option O) :
    ⟪v,L.D.ρ σ (harmonicStep w L D b) v⟫_ℂ = (D.x σ:ℂ) := by
  let k (c : O) : InvertibleAt w := ⟨!![0,1;-1,(c:K)],by simp [det_fin_two]⟩
  let g (c : O) := L.H.e (projAt w (k c))
  have hg (c : O) : L.D.ρ σ (g c) v = v := by
    refine hv _ ((D.family.member 0 _).mpr ⟨k c,?_,rfl⟩)
    simp [k,levelRep,det_fin_two,(completion_le w.maximalIdeal (c:K)).mpr c.property]
  have he := (harmonic_spherical_gram w L D hc σ v hv hn).2
  cases b with
  | none =>
    have e : harmonicStep w L D none = g 0 * L.H.e (projAt w f₁) := by
      rw [show g 0 = L.H.e (projAt w (k 0)) from rfl,← L.H.mul]
      apply congrArg L.H.e
      apply congrArg (projAt w)
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [harmonicNeighbor,k,frickeRep,Matrix.mul_apply,Fin.sum_univ_two]
    rw [e,L.D.rep,← he]
    have u := ambient_unitary w L.D L.ψ L.P L.h L.H σ (g 0) v
      (L.D.ρ σ (L.H.e (projAt w f₁)) v)
    change ⟪L.D.ρ σ (g 0) v,L.D.ρ σ (g 0) _⟫_ℂ = _ at u
    rw [hg] at u
    exact u
  | some c =>
    have e : harmonicStep w L D (some c) = L.H.e (projAt w f₁) * g c := by
      rw [show g c = L.H.e (projAt w (k c)) from rfl,← L.H.mul]
      apply congrArg L.H.e
      apply congrArg (projAt w)
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [harmonicNeighbor,k,frickeRep,Matrix.mul_apply,Fin.sum_univ_two]
    rw [e,L.D.rep,hg,he]

variable (σ : L.D.Ω) (v : L.D.X σ)
local notation "ρ" => L.D.ρ σ
local notation "μ₀" => L.D.μ
local notation "V" => invariantSpace L.D (D.family.levels 0) σ
local notation "B" => harmonicRaw w L
local notation "N" => harmonicStep w L D

def harmonicRawMoment (r : ℕ) := ⟪v,∫ g, B r g • ρ g v ∂μ₀⟫_ℂ

theorem harmonic_raw_integrable (r : ℕ) : testIntegrable μ₀ ρ (B r) := by
  intro u
  simp only [harmonicRaw,MulAction.mul_smul]
  exact (smooth_integrable L.D (harmonic_shell_regular w L r) σ u).smul ((shellWeight w r : ℂ)⁻¹)

theorem harmonic_raw_eigen (hc : BallConductor (F:=F) w τ d)
    (hv : v ∈ V) (hn : ‖v‖ = 1) (r : ℕ) :
    (∫ g, B r g • ρ g v ∂μ₀) = harmonicRawMoment w L σ v r • v := by
  have hs := (harmonic_spherical_gram w L D hc σ v hv hn).1
  have hd : Module.finrank ℂ V = 1 := by
    rw [D.family.dim,hs]
  have hn' : (⟨v,hv⟩ : V) ≠ 0 := by
    intro h
    have e : v = 0 := congrArg Subtype.val h
    simp [e] at hn
  have hm : (∫ g, B r g • ρ g v ∂μ₀) ∈ V := by
    simp only [harmonicRaw,MulAction.mul_smul,integral_smul]
    exact (V).smul_mem _ (harmonic_shell_range w L D r σ ⟨v,rfl⟩)
  obtain ⟨b,hb⟩ := exists_smul_eq_of_finrank_eq_one hd hn' (⟨_,hm⟩ : V)
  have e : b • v = ∫ g, B r g • ρ g v ∂μ₀ := congrArg Subtype.val hb
  rw [harmonicRawMoment,← e,inner_smul_right,inner_self_eq_norm_sq_to_K,hn]
  simp

theorem harmonic_step_moment (hc : BallConductor (F:=F) w τ d)
    (hv : v ∈ V) (hn : ‖v‖ = 1) (r : ℕ) (b : Option O) :
    ⟪v,∫ g, B r (N b*g) • ρ g v ∂μ₀⟫_ℂ =
      harmonicRawMoment w L σ v r * (D.x σ:ℂ) := by
  have h := LinearMap.congr_fun (translated_action μ₀ ρ (B r) (L.D.rep σ)
    (harmonic_raw_integrable w L σ r) (N b)) v
  change (∫ g, B r (N b*g) • ρ g v ∂μ₀) = ρ (N b)⁻¹ (∫ g, B r g • ρ g v ∂μ₀) at h
  have u := ambient_unitary w L.D L.ψ L.P L.h L.H σ (N b) v (ρ (N b)⁻¹ v)
  change ⟪ρ (N b) v,ρ (N b) (ρ (N b)⁻¹ v)⟫_ℂ = ⟪v,ρ (N b)⁻¹ v⟫_ℂ at u
  rw [← L.D.rep,mul_inv_cancel,packetBad_one] at u
  rw [h,harmonic_raw_eigen w L D σ v hc hv hn,map_smul,inner_smul_right,
    ← u,← inner_conj_symm,harmonic_step_gram w L D hc σ v hv hn,Complex.conj_ofReal]

local notation "J" => harmonicRawMoment w L σ v
/-- Left Haar translation inserts inverse neighbours. Unitarity
conjugates their common real Gram entry back to itself. -/
theorem harmonic_moment_recursion (hc : BallConductor (F:=F) w τ d)
    (hv : v ∈ V) (hn : ‖v‖ = 1) (r : ℕ) :
    J (r+1) = ((q:ℂ)+1)*(D.x σ:ℂ)*J r - (q:ℂ)*(if r = 0 then 0 else J (r-1)) := by
  have hq : 1 < Ideal.absNorm w.maximalIdeal.asIdeal :=
    NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  haveI : Finite (k₀) := Nat.finite_of_card_ne_zero (by
    rw [completion_card]
    exact (zero_lt_one.trans hq).ne')
  letI := Fintype.ofFinite (k₀)
  have hk : Fintype.card (k₀) = Ideal.absNorm w.maximalIdeal.asIdeal :=
    Nat.card_eq_fintype_card.symm.trans (completion_card w.maximalIdeal)
  choose lift hl using (show Function.Surjective (π₀) from Ideal.Quotient.mk_surjective)
  have ha : ‖a₀‖ = q := by
    rw [← D.family.common σ]
    exact (D.family.fricke σ).norm
  let T (b : Option O) (g : L.D.G) := B r (N b*g) • ρ g v
  let S (i : ℕ) (g : L.D.G) := B i g • ρ g v
  have hT (b) : Integrable (T b) μ₀ :=
    translated_integrable μ₀ ρ (B r) (L.D.rep σ) (harmonic_raw_integrable w L σ r) (N b) v
  have hS (i) : Integrable (S i) μ₀ := harmonic_raw_integrable w L σ i v
  let c : ℂ := if r = 0 then 0 else q
  have E (g) : T none g + ∑ x, T (some (lift x)) g = S (r+1) g + c • S (r-1) g := by
    unfold T S c
    rw [← Finset.sum_smul,← add_smul,harmonic_raw_recursion w L D ha lift hl r,add_smul]
    split <;> simp only [mul_zero,zero_smul,MulAction.mul_smul]
  have e := integral_congr_ae (μ := μ₀) (Filter.Eventually.of_forall E)
  rw [integral_add (hT none) (integrable_finset_sum _ (fun x _ => hT (some (lift x)))),
    integral_finset_sum _ (fun x _ => hT (some (lift x))),
    integral_add (hS (r+1)) (show Integrable (fun g => c • S (r-1) g) μ₀ from (hS (r-1)).smul c),integral_smul] at e
  have H := congrArg (fun z => ⟪v,z⟫_ℂ) e
  have ht (b) : ⟪v,∫ g, T b g ∂μ₀⟫_ℂ = J r * (D.x σ:ℂ) :=
    harmonic_step_moment w L D σ v hc hv hn r b
  have hs (i) : ⟪v,∫ g, S i g ∂μ₀⟫_ℂ = J i := rfl
  simp only [inner_add_right,inner_sum,inner_smul_right,ht,hs,sum_const,card_univ,hk,
    nsmul_eq_mul] at H
  rw [eq_sub_iff_add_eq]
  by_cases hr : r = 0 <;> simp only [c,hr,if_true,if_false,Complex.ofReal_natCast] at H ⊢ <;>
    linear_combination -H

attribute [local instance] projMeas projBorel
theorem harmonic_raw_pair (mass : L.D.μ (D.family.levels 0) = 1) (r : ℕ) :
    J r = ∫ y in sphericalSet w r, ⟪v,ρ (L.H.e y) v⟫_ℂ ∂sphericalHaar w := by
  let b := fun y => ⟪v,ρ (L.H.e y) v⟫_ℂ
  simp only [harmonicRawMoment,harmonicRaw,MulAction.mul_smul,integral_smul,inner_smul_right]
  rw [harmonic_shell_pairing w L D mass]
  change _ * (∫ y, sphericalTest w r y * b y ∂sphericalHaar w) = _
  simp only [sphericalTest,← Set.indicator_mul_left _ _ b]
  rw [integral_indicator (spherical_set_open w r).measurableSet,integral_const_mul,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (shell_positive w r).ne')]

/-- The initial integral is one by volume normalization. Each step
puts one power of the square root of the residue cardinality into
the unweighted moment. -/
theorem harmonic_raw_formula (mass : L.D.μ (D.family.levels 0) = 1)
    (hc : BallConductor (F:=F) w τ d) (hv : v ∈ V) (hn : ‖v‖ = 1) (r : ℕ) :
    J r = (Real.sqrt q:ℂ)^r * (Typical.U r (harmonicEigen w L D σ):ℂ) := by
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have h₀ : J 0 = 1 := by
    rw [harmonic_raw_pair w L D σ v mass]
    apply spherical_unit w (sphericalHaar w) _ (sphericalHaar_mass w)
    intro m hm
    have hmem : L.H.e (projAt w m) ∈ D.family.levels 0 :=
      (D.family.member _ _).mpr ⟨m,hm,rfl⟩
    rw [hv _ hmem,inner_self_eq_norm_sq_to_K,hn]
    simp
  have h₁ : ((q:ℂ)+1)*(D.x σ:ℂ) = (Real.sqrt q:ℂ)*(harmonicEigen w L D σ:ℂ) := by
    have hr := Real.sqrt_pos.mpr hq
    rw [← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_mul,← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    rw [harmonicEigen,← mul_assoc,mul_add,← pow_two,Real.sq_sqrt hq.le,mul_inv_cancel₀ hr.ne']
  have h₂ : (q:ℂ) = (Real.sqrt q:ℂ)^2 := by rw [← Complex.ofReal_pow,Real.sq_sqrt hq.le]
  induction r using Nat.twoStepInduction with
  | zero => simp [h₀,Typical.U]
  | one =>
    rw [harmonic_moment_recursion w L D σ v hc hv hn 0,h₀,h₁]
    simp [Typical.U]
  | more n ih ih' =>
    rw [harmonic_moment_recursion w L D σ v hc hv hn (n+1),if_neg (Nat.succ_ne_zero _),
      Nat.add_sub_cancel,ih,ih',h₁,h₂,Typical.U,Complex.ofReal_sub,Complex.ofReal_mul]
    ring

/-- The coefficient expected by harmonic_shell_action, now derived on
the realized dual using the level-one Gram entry and Haar normalization. -/
theorem harmonic_kl_coefficient (mass : L.D.μ (D.family.levels 0) = 1)
    (hc : BallConductor (F:=F) w τ d) (hs : (D.label σ).1 = 0)
    (α : ℂ) (ha : ‖α‖ = 1)
    (hb : (D.family.table σ).table.b = (α+α⁻¹) * (Real.sqrt q:ℂ)⁻¹)
    (hv : v ∈ V) (hn : ‖v‖ = 1) (r : ℕ) :
    (∫ y in sphericalSet w r, ⟪v,ρ (L.H.e y) v⟫_ℂ ∂sphericalHaar w) =
      (↑(q^((r:ℝ)/2)) : ℂ) * ∑ j ∈ range (r+1), α^(2*(j:ℤ)-(r:ℤ)) := by
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hα := norm_pos_iff.mp (show 0 < ‖α‖ by rw [ha]; exact zero_lt_one)
  obtain ⟨u,z,_,_,h,hx⟩ := (harmonic_satake_coordinate w L D σ hs).2
  have hy : α+α⁻¹ = (harmonicEigen w L D σ:ℂ) :=
    (mul_right_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'))
      (hb.symm.trans h)).trans hx.symm
  have hp : (Real.sqrt q)^r = q^((r:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hq.le]
    congr 1
    ring
  rw [← harmonic_raw_pair w L D σ v mass,harmonic_raw_formula w L D σ v mass hc hv hn,
    ← Complex.ofReal_pow,hp,← satake_laurent α hα,
    satake_polynomial α α⁻¹ (mul_inv_cancel₀ hα) _ hy]

theorem harmonic_kl_action (mass : L.D.μ (D.family.levels 0) = 1)
    (hc : BallConductor (F:=F) w τ d) (r : ℕ) (π : L.D.Ω) (u : L.D.X π)
    (hu : u ∈ invariantSpace L.D (D.family.levels 0) π) :
    (∫ g, harmonicShell w L r g • L.D.ρ π g u ∂L.D.μ) =
      (Typical.U r (harmonicEigen w L D π):ℂ) • u := by
  refine harmonic_shell_action w L D mass ?_ r π u hu
  intro ξ hξ α ha hb z hz hn i _
  exact harmonic_kl_coefficient w L D ξ z mass hc hξ α ha hb hz hn i


/-- The exact auxiliary-place hypothesis in harmonic_local_continuous
and harmonic_local_box_twist. Both conductor and volume inputs already
occur among their other assumptions. -/
theorem harmonic_kl_auxiliary {ψ : ∀ p : FinitePlace F, fieldAt p → ℂ}
    {δ : FinitePlace F → ℕ} (P : ∀ p, TracePlace p (ψ p) (δ p))
    (A : ∀ p, MixedFamily p (P p)) (E T : Finset (FinitePlace F))
    (hc : ∀ p, BallConductor (F:=F) p (ψ p) (δ p))
    (mass : ∀ p ∉ E, (P p).D.μ ((A p).family.levels 0) = 1) (hd : Disjoint E T) :
    ∀ p ∈ T, ∀ r ξ, ∀ u ∈ invariantSpace (P p).D ((A p).family.levels 0) ξ,
      (∫ g, harmonicShell p (P p) r g • (P p).D.ρ ξ g u ∂(P p).D.μ) =
        (Typical.U r (harmonicEigen p (P p) (A p) ξ):ℂ) • u := by
  intro p hp
  exact harmonic_kl_action p (P p) (A p)
    (mass p (fun he => Finset.disjoint_left.mp hd he hp)) (hc p)

end QuadraticTwists.Hilbert.Hecke
