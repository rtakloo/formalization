import HilbertHarmonicSteinbergSum
import HilbertHarmonicGoodIntegral
import HilbertHarmonicLevelCRT

/-! §30, lines 7031–7035. The p+1 terms of the Steinberg sum are
permuted modulo the actual projective subgroup of exponent one. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsLocalRing IsDedekindDomain.HeightOneSpectrum
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable (w : FinitePlace ℚ)
local notation "K" => fieldAt w
local notation "O" => w.maximalIdeal.adicCompletionIntegers ℚ
local notation "κ" => (O ⧸ maximalIdeal O)
local notation "π₀" => Ideal.Quotient.mk (maximalIdeal O)
local notation "G" => LocalPGL K
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

def harmonicCellRep {p : ℕ} : Option (Fin p) → G
  | none => 1
  | some j => harmonicSteinbergCell w j.val

theorem harmonic_cell_column {p : ℕ} (i : Option (Fin p)) :
    ∃ m : InvertibleAt w, levelRep w 0 m ∧ localClass (detUnit m) = harmonicCellRep w i ∧
      m.val 0 0 = (match i with | none => (1:K) | some j => (j.val:K)) ∧
      m.val 1 0 = (match i with | none => (0:K) | some _ => -1) := by
  cases i with
  | none =>
    refine ⟨⟨1, by simp⟩,by simp [levelRep],?_,by simp,by simp⟩
    rw [show detUnit (⟨1,by simp⟩ : InvertibleAt w) = 1 by
      apply Units.ext; rw [detUnit_val]; rfl,map_one]
    rfl
  | some j =>
    refine ⟨⟨!![(j.val:K),1;-1,0],by simp [Matrix.det_fin_two]⟩,?_,rfl,rfl,rfl⟩
    simp [levelRep,Matrix.det_fin_two,harmonic_crt_nat w j.val]

theorem harmonic_cell_factor {p : ℕ} (m : InvertibleAt w) (h : levelRep w 0 m)
    (i : Option (Fin p))
    (small : (match i with | none => ‖m.val 1 0‖ | some j => ‖m.val 0 0 + (j.val:K)*m.val 1 0‖) ≤ q⁻¹) :
    ∃ u ∈ kOneImage w 1, localClass (detUnit m) = harmonicCellRep w i * u := by
  rw [kOneImage_eq]
  obtain ⟨hd,h00,h01,h10,h11⟩ := h
  rw [pow_zero,inv_one] at h10
  cases i with
  | none =>
    refine ⟨_,⟨m,?_,rfl⟩,?_⟩
    · change levelRep w 1 m
      rw [levelRep,pow_one]
      exact ⟨hd,h00,h01,small,h11⟩
    · rw [harmonicCellRep,one_mul]; rfl
  | some j =>
    let L : LocalMat K := !![0,-1;1,(j.val:K)]
    have hL : L.det = 1 := by simp [L,Matrix.det_fin_two]
    let b : InvertibleAt w := ⟨L*m.val, by rw [Matrix.det_mul,hL,one_mul]; exact m.property⟩
    refine ⟨_,⟨b,?_,rfl⟩,?_⟩
    · change levelRep w 1 b
      simp only [levelRep,b,Matrix.det_mul,hL,one_mul,hd,pow_one]
      simpa [L,Matrix.mul_apply,Fin.sum_univ_two] using
        And.intro h10 (And.intro h11 (And.intro
          (show ‖m.val 0 0 + (j.val:K)*m.val 1 0‖ ≤ q⁻¹ from small)
          (harmonic_crt_row w j.val _ _ h01 h11)))
    change localClass (detUnit m) = harmonicSteinbergCell w j.val * localClass (detUnit b)
    rw [harmonicSteinbergCell,← map_mul]
    apply congrArg localClass
    apply Units.ext
    rw [Units.val_mul,detUnit_val,detUnit_val,detUnit_val]
    dsimp only [b]
    rw [← mul_assoc,show (!![(j.val:K),1;-1,0] : LocalMat K) * L = 1 by
      ext i k; fin_cases i <;> fin_cases k <;> simp [L,Matrix.mul_apply,Fin.sum_univ_two],one_mul]

theorem harmonic_cell_reduce (p : ℕ) (hp : p.Prime) (hw : harmonicRatNorm w = p)
    (x y : Option (Fin p) → O)
    (dist : ∀ i j, π₀ (x i) * π₀ (y j) = π₀ (x j) * π₀ (y i) → i = j) :
    ∃ σ : Equiv.Perm (Option (Fin p)), ∀ i,
      (match σ i with | none => ‖(y i:K)‖ | some j => ‖(x i:K) + (j.val:K)*(y i:K)‖) ≤ q⁻¹ := by
  letI : Field κ := Ideal.Quotient.field _
  obtain ⟨e,he⟩ := harmonic_good_residues w p hp hw
  have sel (i) : ∃ j : Option (Fin p),
      match j with | none => π₀ (y i) = 0 | some t => π₀ (x i) = e t * π₀ (y i) := by
    by_cases h : π₀ (y i) = 0
    · exact ⟨none,h⟩
    refine ⟨some (e.symm (π₀ (x i) / π₀ (y i))),?_⟩
    simp [div_mul_cancel₀ _ h]
  choose f hf using sel
  have hin : Function.Injective f := by
    intro i j h
    have a := hf i
    have b := hf j
    rw [h] at a
    apply dist
    cases h' : f j with
    | none => simp [h'] at a b; rw [a,b,mul_zero,mul_zero]
    | some t => simp [h'] at a b; rw [a,b]; ring
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hin),fun i => ?_⟩
  change (match f i with | none => ‖(y i:K)‖ | some j => ‖(x i:K) + (j.val:K)*(y i:K)‖) ≤ _
  have h := hf i
  cases h' : f i with
  | none =>
    simp [h'] at h
    simpa using (residue_equal w (y i) 0).mp (by rw [h,map_zero])
  | some j =>
    simp [h'] at h
    have h₀ := (residue_equal w (x i) (-(j.val:O)*y i)).mp
      (by rw [map_mul,he]; exact h)
    simpa [sub_eq_add_neg] using h₀

/-- For any integral unit representative, fixing the residue line of the
first basis vector amounts to membership in the exponent-one image. -/
theorem harmonic_cell_stabilizer (m : InvertibleAt w) (h : levelRep w 0 m) :
    localClass (detUnit m) ∈ kOneImage w 1 ↔ ‖m.val 1 0‖ ≤ q⁻¹ := by
  rw [kOneImage_eq]
  constructor
  · rintro ⟨n,hn,he⟩
    change levelRep w 1 n at hn
    change localClass (detUnit n) = localClass (detUnit m) at he
    obtain ⟨s,hs⟩ := local_class_scale he
    rw [detUnit_val,detUnit_val] at hs
    have hd := h.1
    rw [hs,Matrix.det_smul,norm_mul,norm_pow,hn.1,mul_one,Fintype.card_fin] at hd
    have hu : ‖s.val‖ = 1 := by nlinarith [norm_nonneg s.val]
    rw [hs,Matrix.smul_apply,smul_eq_mul,norm_mul,hu,one_mul]
    simpa only [pow_one] using hn.2.2.2.1
  · intro hc
    refine ⟨m,?_,rfl⟩
    change levelRep w 1 m
    exact ⟨h.1,h.2.1,h.2.2.1,by simpa only [pow_one] using hc,h.2.2.2.2⟩

theorem harmonic_cell_permutation (p : ℕ) (hp : p.Prime) (hw : harmonicRatNorm w = p)
    (g : G) (hg : g ∈ unitAt w) :
    ∃ σ : Equiv.Perm (Option (Fin p)), ∀ i, ∃ u ∈ kOneImage w 1,
      g * harmonicCellRep w i = harmonicCellRep w (σ i) * u := by
  rw [← kOneImage_zero,kOneImage_eq] at hg
  obtain ⟨m,h,hm⟩ := hg
  change levelRep w 0 m at h
  change localClass (detUnit m) = g at hm
  rw [← hm]
  have hh (i j) : ‖m.val i j‖ ≤ 1 := by
    obtain ⟨_,a,b,c,d⟩ := h
    rw [pow_zero,inv_one] at c
    fin_cases i <;> fin_cases j <;> assumption
  let a (i j) : O := ⟨m.val i j,(completion_le w.maximalIdeal _).mp (hh i j)⟩
  have det : π₀ (a 0 0) * π₀ (a 1 1) - π₀ (a 0 1) * π₀ (a 1 0) ≠ 0 := by
    rw [← map_mul,← map_mul,← map_sub,← map_zero (π₀),ne_eq,residue_equal]
    change ¬ ‖m.val 0 0 * m.val 1 1 - m.val 0 1 * m.val 1 0 - 0‖ ≤ _
    have hq : 1 < q := by exact_mod_cast (harmonic_rat_prime w).one_lt
    rw [sub_zero,← Matrix.det_fin_two,h.1]
    exact not_le.mpr (inv_lt_one_of_one_lt₀ hq)
  let X (r : Fin 2) : Option (Fin p) → O := fun i =>
    match i with | none => a r 0 | some t => a r 0 * t.val - a r 1
  obtain ⟨e,he⟩ := harmonic_good_residues w p hp hw
  have diff (i j : Fin p) (hij : (i.val:κ) = (j.val:κ)) : i = j := by
    apply e.injective
    rw [← he,← he,map_neg,map_neg,map_natCast,map_natCast,hij]
  have dist (i j) : π₀ (X 0 i) * π₀ (X 1 j) = π₀ (X 0 j) * π₀ (X 1 i) → i = j := by
    cases i <;> cases j <;> simp only [X,map_sub,map_mul,map_natCast]
    · intro; trivial
    · intro h'; exfalso; apply det; linear_combination -h'
    · intro h'; exfalso; apply det; linear_combination h'
    · rename_i i j
      intro h'
      have hz : (π₀ (a 0 0) * π₀ (a 1 1) - π₀ (a 0 1) * π₀ (a 1 0)) *
          ((i.val:κ) - j.val) = 0 := by linear_combination -h'
      exact congrArg some (diff _ _ (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left det)))
  obtain ⟨σ,hσ⟩ := harmonic_cell_reduce w p hp hw (X 0) (X 1) dist
  refine ⟨σ,fun i => ?_⟩
  obtain ⟨b,hb,heq,b₀,b₁⟩ := harmonic_cell_column w i
  let m' : InvertibleAt w := ⟨m.val*b.val,by
    rw [Matrix.det_mul]; exact mul_ne_zero m.property b.property⟩
  have hb' (r s) : ‖b.val r s‖ ≤ 1 := by
    obtain ⟨_,a',b',c',d'⟩ := hb
    rw [pow_zero,inv_one] at c'
    fin_cases r <;> fin_cases s <;> assumption
  have h' : levelRep w 0 m' := by
    have hmul := integral_entries_mul hh hb'
    refine ⟨?_,hmul _ _,hmul _ _,?_,hmul _ _⟩
    · rw [show m'.val = m.val*b.val from rfl, Matrix.det_mul,norm_mul,h.1,hb.1,one_mul]
    · rw [pow_zero,inv_one]; exact hmul _ _
  have col (r) : m'.val r 0 = (X r i:K) := by
    change (m.val * b.val) r 0 = _
    rw [Matrix.mul_apply,Fin.sum_univ_two,b₀,b₁]
    cases i <;> simp [X,a,sub_eq_add_neg]
  rw [← heq,← map_mul,show detUnit m * detUnit b = detUnit m' by
    apply Units.ext; rw [Units.val_mul,detUnit_val,detUnit_val,detUnit_val]]
  apply harmonic_cell_factor w m' h' (σ i)
  simpa only [col] using hσ i

local notation "Q" => TraceQuotient ℚ
local notation "Λ" => MonoidHom.range (diagonalPGL ℚ)
local notation "J" => (fun g => ((ttFiniteInsert w g,1) : TraceGroup ℚ))

theorem harmonic_cell_cancel (p : ℕ) (hp : p.Prime) (hw : harmonicRatNorm w = p)
    (V : Submodule ℂ (Q → ℂ)) (φ : Q → ℂ) (hφ : φ ∈ V)
    (stable : ∀ g : G, ∀ f ∈ V, (fun x => f (quotientRight Λ (J g) x)) ∈ V)
    (nosph : ∀ f ∈ V, (∀ g ∈ unitAt w, ∀ x, f (quotientRight Λ (J g) x) = f x) → f = 0)
    (fix : ∀ u ∈ kOneImage w 1, ∀ x, φ (quotientRight Λ (J u) x) = φ x) (x : Q) :
    φ x + (∑ j ∈ Finset.range p, φ (quotientRight Λ
      (ttFiniteInsert w (harmonicSteinbergCell w j),1) x)) = 0 := by
  let S : Q → ℂ := ∑ i : Option (Fin p), fun y => φ (quotientRight Λ (J (harmonicCellRep w i)) y)
  have hs : S ∈ V := V.sum_mem fun _ _ => stable _ _ hφ
  have zero : S = 0 := by
    apply nosph S hs
    intro g hg y
    obtain ⟨σ,hσ⟩ := harmonic_cell_permutation w p hp hw g hg
    simp only [S,Finset.sum_apply]
    apply Fintype.sum_equiv σ
    intro i
    obtain ⟨u,hu,he⟩ := hσ i
    have a := harmonic_level_insert_mul w g (harmonicCellRep w i)
    have b := harmonic_level_insert_mul w (harmonicCellRep w (σ i)) u
    dsimp only at a b
    rw [quotientRight_apply,← a,he,b,← quotientRight_apply,fix u hu]
  have one : J 1 = 1 := by
    have h := harmonic_level_insert_mul w 1 1
    rw [one_mul] at h
    exact (mul_left_cancel (h.symm.trans (mul_one _).symm))
  have h := congrFun zero x
  simp only [S,Pi.add_apply,Finset.sum_apply,Fintype.sum_option,harmonicCellRep,one,
    quotientRight_one,Pi.zero_apply] at h
  rw [← Fin.sum_univ_eq_sum_range]
  exact h

end QuadraticTwists.Hilbert.Hecke
