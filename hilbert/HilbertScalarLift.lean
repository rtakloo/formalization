import HilbertAdelicTest

/-! Open cell. A scalar witness may depend on the point of the orbit.
The determinant fixes its norm, so a single power works throughout. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Real Finset
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "O" => w.maximalIdeal.adicCompletionIntegers F
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
attribute [local instance] localMeas localBorel localProper hHaar pairSigma pairInv

def integralMatrix (M : Matrix (Fin 2) (Fin 2) K) (r : ℕ) : Prop :=
  ∃ t : K, ‖t‖^2 * ‖M.det‖ = q^(-(r:ℝ)) ∧ ∀ i j, ‖t * M i j‖ ≤ 1

theorem integral_order (t : K) (ht : ‖t‖ ≤ 1) (hn : t ≠ 0) :
    ∃ j : ℕ, ‖t‖ = q^(-(j:ℝ)) := by
  let v := w.maximalIdeal
  let a : O := ⟨t,(completion_le v t).mp ht⟩
  obtain ⟨j,hj⟩ := completion_order v a (fun e => hn (congrArg Subtype.val e))
  obtain ⟨p,hp⟩ := completion_generator v
  refine ⟨j,?_⟩
  rw [← completion_power v p hp j]
  have h : Valued.v t = Valued.v (algebraMap O K (p^j)) := by
    rw [map_pow,map_pow,show algebraMap O K p = (p:K) from rfl,hp,← WithZero.coe_pow,
      show Multiplicative.ofAdd (-1:ℤ)^j = Multiplicative.ofAdd (-(j:ℤ)) by apply Multiplicative.toAdd.injective; simp]
    exact hj
  exact congrArg (fun u => ((WithZeroMulInt.toNNReal
    (NumberField.RingOfIntegers.HeightOneSpectrum.absNorm_ne_zero v) u):ℝ)) h

def orbitMatrix (x : Fˣ) (z : pairAt w) :=
  cell z.1 z.2 (FinitePlace.embedding w.maximalIdeal (x:F))

theorem scalar_lift (x : Fˣ) (r : ℕ) (a : pairAt w → ℂ)
    (ha : AEStronglyMeasurable a (pairHaar w)) (hn : a ≠ 0)
    (hb : ∀ z, ‖a z‖ ≤ q^(-(r:ℝ)/2))
    (hs : ∀ z, a z ≠ 0 → integralMatrix w (orbitMatrix w x z) r) :
    sphericalLift w x r a := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hn
  obtain ⟨t,ht,hm⟩ := hs z hz
  unfold orbitMatrix at ht
  rw [cell_det] at ht
  have hq : 0 < q := by exact_mod_cast (zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))
  have h0 : t ≠ 0 := by
    intro e
    rw [e,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at ht
    exact (Real.rpow_pos_of_pos hq _).ne ht
  obtain ⟨j,hj⟩ := integral_order w t (by simpa [orbitMatrix,cell] using hm 1 0) h0
  obtain ⟨p,hp⟩ := completion_generator w.maximalIdeal
  let c := q^(-(r:ℝ)/2)
  have hc : 0 < c := Real.rpow_pos_of_pos hq _
  have he := (completion_power w.maximalIdeal p hp j).trans hj.symm
  refine ⟨p,j,fun y => a y / (c:ℂ),(c:ℂ),hp,by rw [he,ht],by simp only [div_eq_mul_inv]; exact ha.mul aestronglyMeasurable_const,?_,?_,?_,?_⟩
  · intro y
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    exact div_le_one_of_le₀ (hb y) hc.le
  · intro y hy i l
    obtain ⟨s,hss,hh⟩ := hs y (fun e => hy (by simp only [e,zero_div]))
    unfold orbitMatrix at hss
    rw [cell_det] at hss
    have hst := mul_right_cancel₀ (norm_ne_zero_iff.mpr
      ((map_ne_zero (FinitePlace.embedding w.maximalIdeal)).mpr x.ne_zero)) (ht.trans hss.symm)
    apply (completion_le w.maximalIdeal _).mp
    rw [norm_mul,he,(sq_eq_sq₀ (norm_nonneg t) (norm_nonneg s)).mp hst,← norm_mul]
    exact hh i l
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
  · funext y
    exact (mul_div_cancel₀ _ (by exact_mod_cast hc.ne' : (c:ℂ) ≠ 0)).symm

end QuadraticTwists.Hilbert.Hecke
