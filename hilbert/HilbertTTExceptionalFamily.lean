import HilbertTTCompactBounds
import HilbertTestPacket

/-! §27, v1 lines 6098–6146. A single dilation of a compact lift gives
integral representatives. Primitivity is unnecessary for support bounds.
The exceptional denominator is fixed before the choice of Hecke data. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain Finset Oscillation
open scoped nonZeroDivisors
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

theorem tt_integral_lift (f : ProjectiveAt w → ℂ) (hf : Continuous f)
    (hc : HasCompactSupport f) :
    ∃ C : Set M₂, IsCompact C ∧ (∀ M ∈ C, M.det ≠ 0) ∧
      (∀ M ∈ C, ∀ i j, ‖M i j‖ ≤ 1) ∧
      ∀ M : InvertibleAt w, f (projAt w M) ≠ 0 → ∃ z : Kˣ, (z:K) • M.val ∈ C := by
  obtain ⟨T,hT⟩ := projective_fixed w f hf hc
  let B := fun M : M₂ => ∑ i, ∑ j, ‖M i j‖
  have hB : Continuous B := by unfold B; fun_prop
  obtain ⟨b,hb⟩ := T.compact.bddAbove_image hB.continuousOn
  have hex : ∃ x : K, max 0 b < ‖x‖ := by
    letI := completionNorm w.maximalIdeal
    exact NormedField.exists_lt_norm K _
  obtain ⟨x,hx⟩ := hex
  have hx0 := lt_of_le_of_lt (le_max_left _ _) hx
  have hn := inv_ne_zero (norm_pos_iff.mp hx0)
  have hcont : Continuous (fun M : M₂ => x⁻¹ • M) := by
    apply continuous_matrix
    intro i j
    simp only [Matrix.smul_apply,smul_eq_mul]
    fun_prop
  refine ⟨_, T.compact.image hcont, ?_, ?_, ?_⟩
  · rintro _ ⟨M,hM,rfl⟩
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hn) (T.invertible M hM)
  · rintro _ ⟨M,hM,rfl⟩ i j
    change ‖x⁻¹ * M i j‖ ≤ 1
    rw [norm_mul,norm_inv,inv_mul_le_iff₀ hx0,mul_one]
    calc
      _ ≤ ∑ k, ‖M i k‖ := single_le_sum (fun k _ => norm_nonneg _) (mem_univ j)
      _ ≤ B M := single_le_sum (fun k _ => sum_nonneg fun l _ => norm_nonneg (M k l)) (mem_univ i)
      _ ≤ b := hb ⟨M,hM,rfl⟩
      _ ≤ _ := (le_max_right 0 b).trans hx.le
  · intro M h
    obtain ⟨s,hs⟩ := (hT M).2 h
    have hs0 : s ≠ 0 := by
      intro he
      exact T.invertible _ hs (by simp [he])
    exact ⟨Units.mk0 _ (mul_ne_zero hn hs0),s • M.val,hs,(mul_smul _ _ _).symm⟩

def ttHits (f : LocalTests F) (t : F) : Prop :=
  ∃ (a b : Kˣ) (M : InvertibleAt w),
    M.val = ttRegularMatrix (FinitePlace.embedding w.maximalIdeal t) (a,b) ∧
      f.test w (projAt w M) ≠ 0

theorem tt_exceptional_bounds (f : LocalTests F) :
    ∃ D : Finset ℕ, ∀ t : F, t ≠ 0 → t ≠ 1 → ttHits w f t →
      ∃ n ∈ D, ∀ x ∈ ({t/(1-t),1+t/(1-t)} : Set F),
        w x ≤ (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^n := by
  obtain ⟨C,hc,hn,hi,hl⟩ := tt_integral_lift w _ (f.cont w) (f.compact w)
  obtain ⟨D,hD⟩ := tt_compact_bounds w C hc hn hi
  refine ⟨D,?_⟩
  rintro t ht ht1 ⟨a,b,M,hm,hf⟩
  obtain ⟨z,hz⟩ := hl M hf
  rw [hm] at hz
  exact hD t ht ht1 ⟨z,a,b,hz⟩

local notation "J" => FractionalIdeal (𝓞 F)⁰ F

theorem tt_exceptional_family (f : LocalTests F) (E : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ L : Ideal (𝓞 F), L ≠ ⊥ ∧
    ∀ {S : Set (Ideal (𝓞 F))} {Y : ℝ} (C : Ideal (𝓞 F))
      (r : Places S Y → ℕ) (α t : F), α ∈ ((C * idealIndex r : Ideal (𝓞 F)):J) →
      α ≠ 0 → t ≠ 0 → t ≠ 1 →
      let u := t/(1-t)
      let z := -α*u
      let y := α*(1+u)
      (∀ x ∈ ({u,1+u} : Set F), ∀ q, goodPlace q x ≤ normP q ^ r q) →
      (∀ v ∈ E, ttHits (FinitePlace.mk v) f t) →
      (∀ v : HeightOneSpectrum (𝓞 F), v ∉ E → (∀ q : Places S Y, goodPrime q ≠ v) →
        ∀ x ∈ ({u,1+u} : Set F), FinitePlace.mk v x ≤ 1) →
      z ∈ groupOf ((C:J)/(L:J)) ∧ y ∈ groupOf ((C:J)/(L:J)) ∧
        z ≠ 0 ∧ y ≠ 0 ∧ z+y = α ∧ t = -z/y := by
  choose D hD using fun v : HeightOneSpectrum (𝓞 F) => tt_exceptional_bounds (FinitePlace.mk v) f
  refine ⟨_,tt_fixed_ne E D,?_⟩
  intro S Y C r α t ha ha0 ht ht1 u z y hg he ho
  refine tt_fixed_shift E D C r α t ha ha0 ht ht1 hg ?_ ho
  intro v hv
  simpa only [FinitePlace.maximalIdeal_mk] using hD v t ht ht1 (he v hv)

end QuadraticTwists.Hilbert.Hecke
