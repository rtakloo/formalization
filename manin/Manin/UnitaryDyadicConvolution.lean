import Manin.UnitaryContactConvolution
import Manin.UnitaryResidueCutoff
import Mathlib.GroupTheory.GroupAction.ConjAct

/-! Provisional A139. §29, v1 lines 6755–6761, 6770–6789, 6804–6808 and
6880–6917. Iterate the two-factor estimate on consecutive blocks and apply
the triple estimate with counting norms. The order bound, pair estimate
and triple estimate are inputs. The reduction map need not be injective. -/

namespace Manin

open Finset Real
open scoped Classical

variable {G R : Type} [Group G] [Fintype G] [Group R] [DecidableEq R]
    {n : ℕ} {q δ : ℝ}

/-- Convolution in the indicated order, with counting measure. -/
noncomputable def unitaryFiniteConvolution (μ ν : G → ℝ) (g : G) : ℝ :=
  ∑ x, μ x * ν (x⁻¹ * g)

/-- Counting norm without a factor of the inverse group order. -/
noncomputable def unitaryCountingL2 (μ : G → ℝ) : ℝ := √(∑ x, μ x ^ 2)

/-- The hypotheses on a single probability in Proposition 29.1. -/
structure UnitaryDyadicLaw (n : ℕ) (q : ℝ) (red : G →* R) (μ : G → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  mass : ∑ x, μ x = 1
  reduced : ∀ y, unitaryResiduePush red μ y ≤ q ^ (-(n : ℝ) + 1 / 12)

/-- The two-factor bound of §29, with both inputs subject to the reduction bound. -/
def UnitaryDyadicPair (n : ℕ) (q δ : ℝ) (red : G →* R) : Prop :=
  ∀ μ ν, UnitaryDyadicLaw n q red μ → UnitaryDyadicLaw n q red ν →
    unitaryCountingL2 (unitaryFiniteConvolution μ ν) ≤
      max (q ^ (-δ) * max (unitaryCountingL2 μ) (unitaryCountingL2 ν))
        (q ^ (1 / 12 : ℝ) / √(Fintype.card G))

/-- The triple estimate of §29 on probabilities, before applying any norm bounds. -/
def UnitaryDyadicTriple (q : ℝ) (H : Subgroup G) : Prop :=
  ∀ μ ν ρ : G → ℝ, (∀ x, 0 ≤ μ x) → (∀ x, 0 ≤ ν x) → (∀ x, 0 ≤ ρ x) →
    (∑ x, μ x) = 1 → (∑ x, ν x) = 1 → (∑ x, ρ x) = 1 → ∀ g,
    let σ := unitaryFiniteConvolution (unitaryFiniteConvolution μ ν) ρ
    |σ g - unitaryContactProjection H σ g| ≤
      √(2 * (Fintype.card G : ℝ) / (q - 1)) *
        unitaryCountingL2 μ * unitaryCountingL2 ν * unitaryCountingL2 ρ

private lemma convolution_test_aux (μ ν F : G → ℝ) :
    ∑ g, unitaryFiniteConvolution μ ν g * F g = ∑ x, μ x * ∑ y, ν y * F (x * y) := by
  simp only [unitaryFiniteConvolution, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft x) (fun g ↦ μ x * ν (x⁻¹ * g) * F g)]
  simp [mul_assoc]

private lemma convolution_assoc_aux (μ ν ρ : G → ℝ) :
    unitaryFiniteConvolution (unitaryFiniteConvolution μ ν) ρ =
      unitaryFiniteConvolution μ (unitaryFiniteConvolution ν ρ) := by
  funext g
  change ∑ t, unitaryFiniteConvolution μ ν t * ρ (t⁻¹ * g) = _
  rw [convolution_test_aux]
  simp [unitaryFiniteConvolution, mul_inv_rev, mul_assoc]

private lemma convolution_reduced_aux (red : G →* R) (μ ν : G → ℝ) (y : R) :
    unitaryResiduePush red (unitaryFiniteConvolution μ ν) y =
      ∑ x, μ x * unitaryResiduePush red ν ((red x)⁻¹ * y) := by
  simpa [unitaryResiduePush, sum_filter, map_mul, eq_inv_mul_iff_mul_eq, mul_ite, ite_mul] using
    convolution_test_aux μ ν (fun g ↦ if red g = y then 1 else 0)

/-- Reduction preserves the required bound at every pairing, including when
the individual probabilities are concentrated on single lifts. -/
theorem UnitaryDyadicLaw.convolution {red : G →* R} {μ ν : G → ℝ}
    (hμ : UnitaryDyadicLaw n q red μ) (hν : UnitaryDyadicLaw n q red ν) :
    UnitaryDyadicLaw n q red (unitaryFiniteConvolution μ ν) := by
  refine ⟨fun g ↦ sum_nonneg fun x _ ↦ mul_nonneg (hμ.nonneg x) (hν.nonneg _), ?_, ?_⟩
  · simpa [hμ.mass, hν.mass] using convolution_test_aux μ ν (fun _ ↦ 1)
  · intro y
    rw [convolution_reduced_aux]
    calc
      _ ≤ ∑ x, μ x * q ^ (-(n : ℝ) + 1 / 12) :=
        sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hν.reduced _) (hμ.nonneg x)
      _ = _ := by rw [← sum_mul, hμ.mass, one_mul]

omit [Group G] in
private lemma counting_l2_le_one_aux {μ : G → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (hm : ∑ x, μ x = 1) : unitaryCountingL2 μ ≤ 1 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨zero_le_one, ?_⟩
  rw [one_pow, ← hm]
  refine sum_le_sum fun x _ ↦ ?_
  rw [sq]
  exact mul_le_of_le_one_right (hμ x)
    ((single_le_sum (fun t _ ↦ hμ t) (mem_univ x)).trans_eq hm)

/-- The ordered convolution of a list, with the identity mass for an empty list. -/
noncomputable def unitaryDyadicConvolution : List (G → ℝ) → G → ℝ
  | [] => fun x ↦ if x = 1 then 1 else 0
  | μ :: l => unitaryFiniteConvolution μ (unitaryDyadicConvolution l)

private lemma dyadic_probability_aux (l : List (G → ℝ))
    (h : ∀ μ ∈ l, (∀ x, 0 ≤ μ x) ∧ (∑ x, μ x) = 1) :
    (∀ x, 0 ≤ unitaryDyadicConvolution l x) ∧ (∑ x, unitaryDyadicConvolution l x) = 1 := by
  induction l with
  | nil =>
    simp [unitaryDyadicConvolution]
    intro x
    split <;> norm_num
  | cons μ l ih =>
    obtain ⟨hp, hm⟩ := h μ (by simp)
    obtain ⟨hp', hm'⟩ := ih (fun ν hv ↦ h ν (by simp [hv]))
    refine ⟨fun g ↦ sum_nonneg fun x _ ↦ mul_nonneg (hp x) (hp' _), ?_⟩
    simpa [unitaryDyadicConvolution, hm, hm'] using
      convolution_test_aux μ (unitaryDyadicConvolution l) (fun _ ↦ 1)

private lemma dyadic_test_aux {r : ℕ} (ν : Fin r → G → ℝ) (F : G → ℝ) :
    ∑ g, unitaryDyadicConvolution (List.ofFn ν) g * F g =
      ∑ x : Fin r → G, (∏ b, ν b (x b)) * F (unitaryContactProduct x) := by
  induction r generalizing F with
  | zero => simp [unitaryDyadicConvolution, unitaryContactProduct]
  | succ r ih =>
    rw [List.ofFn_succ, unitaryDyadicConvolution, convolution_test_aux,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r + 1) ↦ G)), Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [ih (fun b ↦ ν b.succ) (fun y ↦ F (x * y)), mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    simp [unitaryContactProduct, List.ofFn_succ, Fin.prod_univ_succ, mul_assoc]

/-- Identify the ordered list product with the normalized fiber sum used by
the contact estimate. Every individual normalization is exactly one. -/
theorem unitary_contact_convolution_eq_dyadic {r : ℕ} (ν : Fin r → G → ℝ)
    (hm : ∀ b, ∑ g, ν b g = 1) :
    unitaryContactConvolution ν = unitaryDyadicConvolution (List.ofFn ν) := by
  funext g
  have h := dyadic_test_aux ν (fun x ↦ if x = g then 1 else 0)
  rw [← Fintype.sum_fiberwise unitaryContactProduct
    (fun x ↦ (∏ b, ν b (x b)) * (if unitaryContactProduct x = g then 1 else 0))] at h
  have hs (y : G) (x : {u : Fin r → G // unitaryContactProduct u = y}) :
      unitaryContactProduct x.val = y := x.property
  simpa [unitaryContactConvolution, hm, hs] using h.symm

private lemma dyadic_pair_bound_aux (hq : 1 ≤ q) (hδ : 0 < δ) (k : ℕ) (a : ℝ)
    (ha : 0 ≤ a) :
    max (q ^ (-δ) * max (q ^ (-((k : ℝ) * δ))) a) a ≤
      max (q ^ (-(((k + 1 : ℕ) : ℝ) * δ))) a := by
  refine max_le ?_ (le_max_right _ _)
  rw [mul_max_of_nonneg _ _ (by positivity)]
  refine max_le ?_ ((mul_le_of_le_one_left ha
    (rpow_le_one_of_one_le_of_nonpos hq (neg_nonpos.mpr hδ.le))).trans (le_max_right _ _))
  rw [← rpow_add (zero_lt_one.trans_le hq), Nat.cast_succ]
  exact le_max_of_le_left (le_of_eq (congrArg (fun t : ℝ ↦ q ^ t) (by ring)))

/-- Remove a consecutive prefix of length `2^k`. Its product is a probability
with the original reduction bound, and the rest of the list keeps its order. -/
theorem unitary_dyadic_prefix {red : G →* R} (hq : 1 ≤ q) (hδ : 0 < δ)
    (hpair : UnitaryDyadicPair n q δ red) (k : ℕ) (l : List (G → ℝ))
    (hl : 2 ^ k ≤ l.length) (h : ∀ μ ∈ l, UnitaryDyadicLaw n q red μ) :
    ∃ μ : G → ℝ, ∃ t : List (G → ℝ), UnitaryDyadicLaw n q red μ ∧
      unitaryCountingL2 μ ≤ max (q ^ (-((k : ℝ) * δ)))
        (q ^ (1 / 12 : ℝ) / √(Fintype.card G)) ∧
      t.length = l.length - 2 ^ k ∧ (∀ ν ∈ t, UnitaryDyadicLaw n q red ν) ∧
      unitaryDyadicConvolution l = unitaryFiniteConvolution μ (unitaryDyadicConvolution t) := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => simp at hl
    | cons μ t =>
      have hμ := h μ (by simp)
      refine ⟨μ, t, hμ, le_max_of_le_left ?_, by simp, fun ν hv ↦ h ν (by simp [hv]), rfl⟩
      simpa using counting_l2_le_one_aux hμ.nonneg hμ.mass
  | succ k ih =>
    rw [pow_succ] at hl
    obtain ⟨μ, t, hμ, hm, ht, ht', he⟩ := ih l (by omega) h
    obtain ⟨ν, u, hν, hn, hu, hu', he'⟩ := ih t (by omega) ht'
    refine ⟨unitaryFiniteConvolution μ ν, u, hμ.convolution hν, ?_, ?_, hu', ?_⟩
    · refine (hpair μ ν hμ hν).trans ?_
      refine le_trans (max_le_max (mul_le_mul_of_nonneg_left (max_le hm hn) (by positivity))
        le_rfl) (dyadic_pair_bound_aux hq hδ k _ (by positivity))
    · rw [pow_succ]
      omega
    · rw [he, he', convolution_assoc_aux]

private lemma right_convolution_aux (μ ν : G → ℝ) (g : G) :
    unitaryFiniteConvolution μ ν g = ∑ y, μ (g * y⁻¹) * ν y := by
  rw [unitaryFiniteConvolution, ← Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulLeft g))
    (fun x ↦ μ x * ν (x⁻¹ * g))]
  simp

private lemma projection_convolution_aux (H : Subgroup G) [H.Normal] (μ ν : G → ℝ)
    (g : G) :
    unitaryContactProjection H (unitaryFiniteConvolution μ ν) g =
      ∑ y, unitaryContactProjection H μ (g * y⁻¹) * ν y := by
  simp only [unitaryContactProjection, right_convolution_aux, div_mul_eq_mul_div, ← sum_div,
    sum_mul]
  rw [sum_comm]
  refine congrArg (fun t : ℝ ↦ t / Fintype.card H) (sum_congr rfl fun y _ ↦ ?_)
  rw [← Equiv.sum_comp (MulAut.conjNormal y⁻¹ : MulAut H).toEquiv
    (fun h ↦ μ (g * (h : G)⁻¹ * y⁻¹) * ν y)]
  simp [mul_inv_rev, mul_assoc]

/-- Right convolution by an arbitrary probability preserves the pointwise
error bound for the normal subgroup projection. -/
theorem unitary_dyadic_remainder (H : Subgroup G) [H.Normal] (μ ν : G → ℝ)
    (hν : ∀ x, 0 ≤ ν x) (hm : ∑ x, ν x = 1) {E : ℝ}
    (hflat : ∀ g, |μ g - unitaryContactProjection H μ g| ≤ E) (g : G) :
    |unitaryFiniteConvolution μ ν g -
      unitaryContactProjection H (unitaryFiniteConvolution μ ν) g| ≤ E := by
  rw [right_convolution_aux, projection_convolution_aux, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ y, E * ν y := by
      refine sum_le_sum fun y _ ↦ ?_
      rw [← sub_mul, abs_mul, abs_of_nonneg (hν y)]
      exact mul_le_mul_of_nonneg_right (hflat _) (hν y)
    _ = E := by rw [← mul_sum, hm, mul_one]

private lemma dyadic_threshold_aux {m : ℝ} (hm : 0 < m) (hq : 1 ≤ q)
    {k : ℕ} (hsize : m ≤ q ^ (2 * ((k : ℝ) * δ))) :
    q ^ (-((k : ℝ) * δ)) ≤ q ^ (1 / 12 : ℝ) / √m := by
  have hq' := zero_lt_one.trans_le hq
  have hs : √m ≤ q ^ ((k : ℝ) * δ) := by
    apply Real.sqrt_le_iff.mpr
    rw [← rpow_two, ← rpow_mul hq'.le, mul_comm _ (2 : ℝ)]
    exact ⟨by positivity, hsize⟩
  rw [le_div_iff₀ (by positivity), rpow_neg hq'.le]
  calc
    _ ≤ (q ^ ((k : ℝ) * δ))⁻¹ * q ^ ((k : ℝ) * δ) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)
    _ ≤ _ := one_le_rpow hq (by norm_num)

private lemma dyadic_triple_rate_aux {m : ℝ} (hm : 0 < m) (hq : 2 ≤ q) :
    √(2 * m / (q - 1)) * (q ^ (1 / 12 : ℝ) / √m) *
      (q ^ (1 / 12 : ℝ) / √m) * (q ^ (1 / 12 : ℝ) / √m) ≤
      2 * q ^ (-1 / 4 : ℝ) / m := by
  have hp : 0 < q := by linarith
  have hq' : 0 < q - 1 := by linarith
  have hs : √(2 * m / (q - 1)) ≤ 2 * √m / √q := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [div_pow, mul_pow, sq_sqrt hm.le, sq_sqrt hp.le, div_le_div_iff₀ hq' hp]
    nlinarith [mul_le_mul_of_nonneg_right hq hm.le]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs (by positivity)) (by positivity)) (by positivity)) ?_
  rw [show √q = q ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow q,
    show (-1 / 4 : ℝ) = 1 / 12 + 1 / 12 + 1 / 12 - 1 / 2 by norm_num,
    rpow_sub hp, rpow_add hp, rpow_add hp]
  exact le_of_eq (by
    conv_rhs => rw [← sq_sqrt hm.le]
    field_simp
    rw [← sq_sqrt hm.le, Real.sqrt_sq (sqrt_nonneg _)]
    ring)

/-- Three consecutive dyadic blocks suffice once the order condition holds.
Any further factors are included in the final probability. -/
theorem unitary_dyadic_convolution_at_depth {red : G →* R} (H : Subgroup G) [H.Normal]
    (hq : 2 ≤ q) (hδ : 0 < δ) (hpair : UnitaryDyadicPair n q δ red)
    (htriple : UnitaryDyadicTriple q H) (k : ℕ)
    (hsize : (Fintype.card G : ℝ) ≤ q ^ (2 * ((k : ℝ) * δ)))
    {r : ℕ} (hr : 3 * 2 ^ k ≤ r) (ν : Fin r → G → ℝ)
    (hν : ∀ b, UnitaryDyadicLaw n q red (ν b)) (g : G) :
    |unitaryContactConvolution ν g - unitaryContactProjection H (unitaryContactConvolution ν) g|
      ≤ 2 * q ^ (-1 / 4 : ℝ) / Fintype.card G := by
  have hq' : 1 ≤ q := by linarith
  have h := unitary_dyadic_prefix hq' hδ hpair k
  have hl : ∀ μ ∈ List.ofFn ν, UnitaryDyadicLaw n q red μ := by
    intro μ hμ
    obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hμ
    exact hν b
  obtain ⟨a, t, ha, h₁, ht, ht', he⟩ := h (List.ofFn ν) (by rw [List.length_ofFn]; omega) hl
  rw [List.length_ofFn] at ht
  obtain ⟨b, u, hb, h₂, hu, hu', he'⟩ := h t (by omega) ht'
  obtain ⟨c, v, hc, h₃, _, hv', he''⟩ := h u (by omega) hu'
  have hm : (0 : ℝ) < Fintype.card G := by positivity
  have hs := dyadic_threshold_aux hm hq' hsize
  rw [max_eq_right hs] at h₁ h₂ h₃
  rw [unitary_contact_convolution_eq_dyadic ν (fun i ↦ (hν i).mass), he, he', he'',
    ← convolution_assoc_aux, ← convolution_assoc_aux]
  obtain ⟨hp, hp'⟩ := dyadic_probability_aux v fun μ hμ ↦
    ⟨(hv' μ hμ).nonneg, (hv' μ hμ).mass⟩
  refine unitary_dyadic_remainder H _ _ hp hp' (fun x ↦ ?_) g
  refine (htriple a b c ha.nonneg hb.nonneg hc.nonneg ha.mass hb.mass hc.mass x).trans ?_
  refine le_trans ?_ (dyadic_triple_rate_aux hm hq)
  refine mul_le_mul ?_ h₃ (sqrt_nonneg _) (by positivity)
  refine mul_le_mul ?_ h₂ (sqrt_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left h₁ (sqrt_nonneg _)

/-- Proposition 29.1 after the group order, pair and triple estimates.
The threshold depends only on the dimension, depth and pair saving.
The order constant is absorbed by requiring `q ≥ C`. -/
theorem unitary_dyadic_convolution (n f : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ (q C : ℝ), 2 ≤ q → C ≤ q →
      ∀ {G R : Type} [Group G] [Fintype G] [Group R] [Fintype R] [DecidableEq R]
        (red : G →* R) (H : Subgroup G) [H.Normal],
        (Fintype.card G : ℝ) ≤ C * q ^ ((n : ℝ) * f) →
        UnitaryDyadicPair n q δ red → UnitaryDyadicTriple q H →
        ∀ {r : ℕ}, N ≤ r → ∀ ν : Fin r → G → ℝ,
          (∀ b, UnitaryDyadicLaw n q red (ν b)) → ∀ g,
          |unitaryContactConvolution ν g -
            unitaryContactProjection H (unitaryContactConvolution ν) g| ≤
            2 * q ^ (-1 / 4 : ℝ) / Fintype.card G := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((((n : ℝ) * f + 1) / 2) / δ)
  rw [div_lt_iff₀ hδ, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)] at hk
  refine ⟨3 * 2 ^ k, ?_⟩
  intro q C hq hC G R _ _ _ _ _ red H _ hsize hpair htriple r hr ν hν g
  have hq' : 1 ≤ q := by linarith
  apply unitary_dyadic_convolution_at_depth H hq hδ hpair htriple k _ hr ν hν g
  refine hsize.trans ((mul_le_mul_of_nonneg_right hC (by positivity)).trans ?_)
  rw [mul_comm, ← rpow_add_one (by linarith : q ≠ 0)]
  exact rpow_le_rpow_of_exponent_le hq' (by linarith)

end Manin
