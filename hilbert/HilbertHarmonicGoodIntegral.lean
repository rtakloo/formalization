import HilbertHarmonicGoodLocal
import HilbertTTPrincipalAction
import Mathlib.Algebra.CharP.CharAndCard

/-! §22, line 5097. The degree-one spherical integral on the rational
quotient. Index the right cosets by the negatives of the residues. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsLocalRing MeasureTheory Multiplicative
open scoped Classical QuotientGroup
attribute [local instance] localMeas localBorel localProper projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
variable (w : FinitePlace ℚ)
local notation "K" => fieldAt w
local notation "O" => w.maximalIdeal.adicCompletionIntegers ℚ
local notation "κ" => (O ⧸ maximalIdeal O)
local notation "π₀" => Ideal.Quotient.mk (maximalIdeal O)
local notation "G" => LocalPGL K
local notation "D" => (fun y : Kˣ => localClass (mellinUnit y))
local notation "N" => (fun x : K => localClass (axisUnit x))

theorem harmonic_good_residues (p : ℕ) (hp : p.Prime) (hw : harmonicRatNorm w = p) :
    ∃ e : Fin p ≃ κ, ∀ j : Fin p, π₀ (-(j.val:O)) = e j := by
  have hc : Nat.card κ = p := (completion_card w.maximalIdeal).trans hw
  letI : Finite κ := Nat.finite_of_card_ne_zero (hc.trans_ne hp.ne_zero)
  letI := Fintype.ofFinite κ
  letI : Fact p.Prime := ⟨hp⟩
  have h : Fintype.card κ = p := Nat.card_eq_fintype_card.symm.trans hc
  letI : CharP κ p := charP_of_card_eq_prime p h
  let f : Fin p → κ := fun j => π₀ (-(j.val:O))
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    apply CharP.natCast_injOn_Iio κ p i.isLt j.isLt
    simpa [f] using hij
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨hf,by rw [Fintype.card_fin,h]⟩), fun _ => rfl⟩

theorem harmonic_good_integral {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (p : ℕ) (hp : p.Prime) (hw : harmonicRatNorm w = p)
    (f : G → X) (fix : ∀ g k, k ∈ unitAt w → f (g*k) = f g) :
    (∫ y in sphericalSet w 1, f (pglAtHomeo w y) ∂sphericalHaar w) =
    (∑ j ∈ Finset.range p, f (harmonicGoodAt w j p (by exact_mod_cast hp.ne_zero))) +
      f (harmonicGoodAt w 0 (p:ℚ)⁻¹ (inv_ne_zero (by exact_mod_cast hp.ne_zero))) := by
  have hc : Nat.card κ = p := (completion_card w.maximalIdeal).trans hw
  letI : Finite κ := Nat.finite_of_card_ne_zero (hc.trans_ne hp.ne_zero)
  letI := Fintype.ofFinite κ
  obtain ⟨e,he⟩ := harmonic_good_residues w p hp hw
  let lift : κ → O := fun x => -((e.symm x).val:O)
  have hl (x : κ) : π₀ (lift x) = x := (he _).trans (e.apply_symm_apply x)
  have hn : ‖(p:K)‖ = (p:ℝ)⁻¹ := by simpa only [hw] using harmonic_local_generator w
  let a : Kˣ := Units.mk0 (p:K) (norm_ne_zero_iff.mp
    (hn.trans_ne (inv_ne_zero (by exact_mod_cast hp.ne_zero))))
  have ha : a ∈ ttLayer (Valued.v : Valuation K ℤₘ₀) 1 := by
    change Valued.v (p:K) = ttVal (1:ℤ)
    have hq : Ideal.absNorm w.maximalIdeal.asIdeal = p := hw
    simpa [Nat.cast_one] using (tt_norm_val w (p:K) 1).mp (by simpa [hq, Real.rpow_neg_one] using hn)
  have hlast : D a⁻¹ = harmonicGoodAt w 0 (p:ℚ)⁻¹ (inv_ne_zero (by exact_mod_cast hp.ne_zero)) := by
    apply congrArg localClass
    apply Units.ext
    rw [detUnit_val]
    change (!![((a⁻¹:Kˣ):K),0;0,1] : LocalMat K) =
      !![finiteEmbedding w (p:ℚ)⁻¹,-((0:ℕ):K);0,1]
    simp [a]
  have ht (j : Fin p) : N (lift (e j) : K) * D a =
      harmonicGoodAt w j.val p (by exact_mod_cast hp.ne_zero) := by
    rw [← map_mul]
    apply congrArg localClass
    apply Units.ext
    rw [Units.val_mul,detUnit_val]
    change (!![1,(lift (e j):K);0,1] : LocalMat K) * !![(a:K),0;0,1] =
      !![finiteEmbedding w (p:ℚ),-(j.val:K);0,1]
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [lift,a,Matrix.mul_apply,Fin.sum_univ_two]
  rw [sphericalHaar,(pglAtHomeo w).symm.measurableEmbedding.setIntegral_map]
  simp only [Homeomorph.apply_symm_apply]
  rw [tt_principal_sum w a ha lift hl f fix, hlast,add_comm,← Fin.sum_univ_eq_sum_range]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun j => congrArg f (ht j).symm) |>.symm

local notation "Λ" => MonoidHom.range (diagonalPGL ℚ)
local notation "Q" => TraceQuotient ℚ
local notation "J" => (fun g => ((ttFiniteInsert w g,1) : TraceGroup ℚ))

theorem harmonic_good_classical (M : Ideal (𝓞 ℚ)) (φ : Q → ℂ)
    (lev : ∀ b ∈ KLLevelSet M, ∀ y, φ (quotientRight Λ (b,1) y) = φ y)
    (away : localExponent M w = 0) (n p : ℕ) (hp : p.Prime) (hw : harmonicRatNorm w = p)
    (l : ℂ) (eigen : ∀ x : Q, (Real.sqrt p : ℂ)⁻¹ *
      (∫ y in sphericalSet w 1, φ (quotientRight Λ (J (pglAtHomeo w y)) x)
        ∂sphericalHaar w) = l * φ x) :
    harmonicTranslateLaw (harmonicUpperAxis n φ) p ((p:ℂ)^(2*n+1))
      ((p:ℂ)^n * (Real.sqrt p : ℂ) * l) := by
  apply harmonic_good_local M φ lev n p hp l
  rw [← show w = harmonicRatPlace p from
    (harmonic_rat_inverse w).symm.trans (congrArg harmonicRatPlace hw)]
  intro x
  let f : G → ℂ := fun g => φ (quotientRight Λ (J g) x)
  have fix (g k : G) (hk : k ∈ unitAt w) : f (g*k) = f g := by
    have hu : ttFiniteInsert w k ∈ KLLevelSet M := by
      intro j
      by_cases h : j = w
      · subst j
        rwa [tt_finsert_same,away,kOneImage_zero]
      rw [tt_finsert_other _ _ h]
      exact harmonic_kl_one M j
    have r := lev _ hu (quotientRight Λ (J g) x)
    rw [quotientRight_apply, ← harmonic_level_insert_mul] at r
    exact r
  have h := eigen x
  change (Real.sqrt p : ℂ)⁻¹ * (∫ y in sphericalSet w 1, f (pglAtHomeo w y)
    ∂sphericalHaar w) = l * φ x at h
  rw [harmonic_good_integral w p hp hw f fix] at h
  exact h

end QuadraticTwists.Hilbert.Hecke
