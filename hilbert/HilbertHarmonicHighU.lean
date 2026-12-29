import HilbertHarmonicSteinbergSlot

/-! §30, lines 7031–7035. The U sum at conductor exponent at least
two is fixed one level lower, hence vanishes. -/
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

theorem harmonic_high_reduce (p : ℕ) (hp : p.Prime) (hw : harmonicRatNorm w = p)
    (m : InvertibleAt w) (h : levelRep w 1 m) :
    ∃ σ : Equiv.Perm (Fin p), ∀ j,
      ‖m.val 0 1 - (j.val:K)*m.val 0 0 -
        (-((σ j).val:K)*(m.val 1 1 - (j.val:K)*m.val 1 0))‖ ≤ q⁻¹ := by
  letI : Field κ := Ideal.Quotient.field _
  have hq : 1 < q := by exact_mod_cast (harmonic_rat_prime w).one_lt
  have hc : ‖m.val 1 0‖ ≤ q⁻¹ := by simpa only [pow_one] using h.2.2.2.1
  have hh (i j) : ‖m.val i j‖ ≤ 1 := by
    obtain ⟨_,a,b,_,d⟩ := h
    have c := hc.trans (inv_lt_one_of_one_lt₀ hq).le
    fin_cases i <;> fin_cases j <;> assumption
  let a (i j) : O := ⟨m.val i j,(completion_le w.maximalIdeal _).mp (hh i j)⟩
  have det : π₀ (a 0 0) * π₀ (a 1 1) - π₀ (a 0 1) * π₀ (a 1 0) ≠ 0 := by
    rw [← map_mul,← map_mul,← map_sub,← map_zero (π₀),ne_eq,residue_equal]
    change ¬ ‖m.val 0 0 * m.val 1 1 - m.val 0 1 * m.val 1 0 - 0‖ ≤ _
    rw [sub_zero,← Matrix.det_fin_two,h.1]
    exact not_le.mpr (inv_lt_one_of_one_lt₀ hq)
  have hz : π₀ (a 1 0) = 0 := by
    rw [← map_zero (π₀),residue_equal]
    simpa [a] using hc
  rw [hz,mul_zero,sub_zero] at det
  obtain ⟨ha,hd⟩ := mul_ne_zero_iff.mp det
  obtain ⟨e,he⟩ := harmonic_good_residues w p hp hw
  let f := fun j => e.symm ((π₀ (a 0 1) + e j * π₀ (a 0 0)) / π₀ (a 1 1))
  have hin : Function.Injective f := by
    intro i j h'
    exact e.injective (mul_right_cancel₀ ha (add_left_cancel
      ((div_left_inj' hd).mp (e.symm.injective h'))))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hin),fun j => ?_⟩
  have hr := (residue_equal w (a 0 1 + (-(j.val:O))*a 0 0)
    ((-((f j).val:O))*(a 1 1 + (-(j.val:O))*a 1 0))).mp (by
      rw [map_add,map_mul,map_mul,map_add,map_mul,hz,mul_zero,add_zero,he,he]
      simp only [f,Equiv.apply_symm_apply,div_mul_cancel₀ _ hd])
  simpa [a,sub_eq_add_neg] using hr

theorem harmonic_high_permute (p : ℕ) (hp : p.Prime) (hw : harmonicRatNorm w = p)
    (r : ℕ) (hr : 1 ≤ r) (g : G) (hg : g ∈ kOneImage w r) :
    ∃ σ : Equiv.Perm (Fin p), ∀ j, ∃ u ∈ kOneImage w (r+1),
      g * harmonicGoodAt w j.val p (by exact_mod_cast hp.ne_zero) =
        harmonicGoodAt w (σ j).val p (by exact_mod_cast hp.ne_zero) * u := by
  rw [kOneImage_eq] at hg
  obtain ⟨m,h,hm⟩ := hg
  change levelRep w r m at h
  change localClass (detUnit m) = g at hm
  rw [← hm]
  have hq : 1 < q := by exact_mod_cast (harmonic_rat_prime w).one_lt
  have h1 : levelRep w 1 m := by
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1.trans ?_,h.2.2.2.2⟩
    simp only [← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hq.le hr)
  obtain ⟨σ,hσ⟩ := harmonic_high_reduce w p hp hw m h1
  refine ⟨σ,fun j => ?_⟩
  let i : K := (σ j).val
  let t : K := j.val
  let A := m.val 0 0 + i*m.val 1 0
  let D := m.val 1 1 - t*m.val 1 0
  let B := (m.val 0 1 - t*m.val 0 0 - (-i*D))/(p:K)
  let L : LocalMat K := !![A,B;(p:K)*m.val 1 0,D]
  have hn := harmonic_axis_nonzero w p hp.pos
  have hd : L.det = m.val.det := by
    simp [L,A,B,D,Matrix.det_fin_two]
    field_simp
    ring
  let b : InvertibleAt w := ⟨L,hd.trans_ne m.property⟩
  have norm : ‖(p:K)‖ = q⁻¹ := by rw [← hw]; exact harmonic_local_generator w
  have hc : ‖m.val 1 0‖ ≤ 1 := by
    simpa using h1.2.2.2.1.trans (inv_le_one_of_one_le₀ (by simpa using hq.le : 1 ≤ q^1))
  rw [kOneImage_eq]
  refine ⟨_,⟨b,?_,rfl⟩,?_⟩
  · change levelRep w (r+1) b
    refine ⟨?_,?_,?_,?_,?_⟩
    · change ‖L.det‖ = 1; rw [hd,h.1]
    · exact harmonic_crt_row w (σ j).val _ _ h.2.1 hc
    · change ‖B‖ ≤ 1
      unfold B
      rw [norm_div,norm,div_le_iff₀ (by positivity),one_mul]
      exact hσ j
    · change ‖(p:K)*m.val 1 0‖ ≤ _
      rw [norm_mul,norm,pow_succ,mul_inv_rev]
      exact mul_le_mul_of_nonneg_left h.2.2.2.1 (by positivity)
    · change ‖D‖ ≤ 1
      simpa [D,t,sub_eq_add_neg] using harmonic_crt_row w j.val _ _ h.2.2.2.2
        (show ‖-m.val 1 0‖ ≤ 1 by simpa using hc)
  change _ = harmonicGoodAt w (σ j).val p (by exact_mod_cast hp.ne_zero) * localClass (detUnit b)
  unfold harmonicGoodAt
  rw [← map_mul,← map_mul]
  apply congrArg localClass
  apply Units.ext
  simp only [Units.val_mul,detUnit_val]
  ext s l
  fin_cases s <;> fin_cases l <;>
    simp [b,L,A,B,D,i,t,Matrix.mul_apply,Fin.sum_univ_two] <;> (first | ring1 | (field_simp; ring))


variable {τ : fieldAt w → ℂ} {d : ℕ}
  (L : TracePlace w τ d) (D : MixedFamily w L) (σ : L.D.Ω)
local notation "R" => (fun g => L.D.ρ σ (originalEquiv w L g))

theorem harmonic_high_local (p : ℕ) (hp : p.Prime)
    (hw : harmonicRatNorm w = p) (hc : 2 ≤ (D.label σ).1) :
    ∑ j ∈ Finset.range p, R (harmonicGoodAt w j p (by exact_mod_cast hp.ne_zero)) (oldVector (D.family.table σ).table 0) = 0 := by
  let r := (D.label σ).1 - 1
  have hr : 1 ≤ r := by unfold r; omega
  have he : r+1 = (D.label σ).1 := by unfold r; omega
  have fix (k : G) (hk : k ∈ kOneImage w (r+1)) : R k (oldVector (D.family.table σ).table 0) = (oldVector (D.family.table σ).table 0) := by
    rw [he,kOneImage_eq] at hk
    obtain ⟨m,hm,rfl⟩ := hk
    exact (D.family.table σ).fixed m hm
  let S := ∑ j : Fin p, R (harmonicGoodAt w j.val p (by exact_mod_cast hp.ne_zero)) (oldVector (D.family.table σ).table 0)
  let V := invariantSpace L.D (D.family.levels r) σ
  have hs : S ∈ V := by
    apply (kOne_fixed_iff w L D.family r σ S).mpr
    intro g hg
    obtain ⟨π,hπ⟩ := harmonic_high_permute w p hp hw r hr g hg
    unfold S
    rw [map_sum]
    apply Fintype.sum_equiv π
    intro i
    obtain ⟨k,hk,h⟩ := hπ i
    rw [← L.D.rep,← map_mul,h,map_mul,L.D.rep,fix k hk]
  rw [← Fin.sum_univ_eq_sum_range]
  change S = 0
  letI := D.family.finite r σ
  have dim : Module.finrank ℂ V = r+1-(D.label σ).1 := D.family.dim r σ
  apply Classical.byContradiction
  intro hnz
  have pos : 0 < Module.finrank ℂ V :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨S,hs⟩,fun e => hnz (congrArg Subtype.val e)⟩
  omega

end QuadraticTwists.Hilbert.Hecke

namespace QuadraticTwists.Hilbert.Hecke
open NumberField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
local notation "P" => FinitePlace ℚ
local notation "G" => TraceGroup ℚ
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))

local notation "Q" => TraceQuotient ℚ

variable {τ : ∀ v : P, fieldAt v → ℂ} {d : P → ℕ}
    (M : ∀ v, TracePlace v (τ v) (d v)) (J : ∀ v, MixedFamily v (M v))
    (σ : ∀ v, (M v).D.Ω) (E : Finset P)
local notation "u₀" => (fun v : E => harmonicAxisNew M J σ v)
variable (Φ : TraceQuotient ℚ → MultilinearMap ℂ (fun v : E => (M v).D.X (σ v)) ℂ)

local notation "Λ" => MonoidHom.range (diagonalPGL ℚ)
theorem harmonic_high_slot
    (act : ∀ (g : G) (v : E) (m : InvertibleAt v.val),
      Φ (q (g * harmonicInsert v.val m)) u₀ =
      Φ (q g) (Function.update (β := fun v : E => (M v).D.X (σ v)) u₀ v
        ((M v).D.ρ (σ v) ((M v).H.e (projAt v.val m))
        (harmonicAxisNew M J σ v))))
    (N : Ideal (𝓞 ℚ))
    (lev : ∀ a ∈ KLLevelSet N, ∀ y, Φ (quotientRight Λ (a,1) y) u₀ = Φ y u₀)
    (i : E) (p : ℕ) (hp : p.Prime) (hw : harmonicRatNorm i.val = p)
    (cond : 2 ≤ ((J i).label (σ i)).1) :
    (∀ x : Q, (∑ j ∈ Finset.range p, Φ (quotientRight Λ
      (harmonicGoodRep j p (by exact_mod_cast hp.ne_zero)) x) u₀) = 0) ∧
    ∀ n : ℕ, harmonicTranslateLaw (harmonicUpperAxis n (fun y => Φ y u₀)) p 0 0 := by
  have hu (v : P) (hv : v ≠ i.val) : ‖finiteEmbedding v (p:ℚ)‖ = 1 := by
    rw [map_natCast]
    exact harmonic_local_other v p hp (fun a => hv ((harmonic_rat_inverse v).symm.trans
      ((congrArg harmonicRatPlace (a.trans hw.symm)).trans (harmonic_rat_inverse i.val))))
  have hz (x : Q) : (∑ j ∈ Finset.range p, Φ (quotientRight Λ
      (harmonicGoodRep j p (by exact_mod_cast hp.ne_zero)) x) u₀) = 0 := by
    have h := congrArg ((Φ x).toLinearMap u₀ i)
      (harmonic_high_local i.val (M i) (J i) (σ i) p hp hw cond)
    rw [map_sum,map_zero] at h
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro j _
    have he := harmonic_good_insert N (fun y => Φ y u₀) lev i.val j p
      (by exact_mod_cast hp.ne_zero) hu x
    exact he.trans (harmonic_steinberg_slot M J σ E Φ act i x _)
  refine ⟨hz,fun n => ?_⟩
  have h := harmonic_level_U_translate n p hp.pos (fun y => Φ y u₀) 0
    (by intro x; rw [hz,mul_zero,zero_mul])
  rwa [mul_zero] at h

end QuadraticTwists.Hilbert.Hecke
