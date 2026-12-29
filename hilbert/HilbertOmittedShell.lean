import HilbertTestPacket

/-! §25. At an omitted place the determinant is a unit and the
unramified exponent is zero. The scalar then has norm one. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Real Finset Filter
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "Q" => HeightOneSpectrum (𝓞 F)

def integralPair (w : P) (z : pairAt w) : Prop :=
  z.1 ∈ w.maximalIdeal.adicCompletionIntegers F ∧ z.2 ∈ w.maximalIdeal.adicCompletionIntegers F

def localPair (z : A × A) (w : P) : pairAt w :=
  (z.1.2 w.maximalIdeal,z.2.2 w.maximalIdeal)

theorem shell_unit (w : P) (x : Fˣ) (h : w (x:F) = 1) (z : pairAt w) :
    integralMatrix w (orbitMatrix w x z) 0 ↔ integralPair w z := by
  let b := FinitePlace.embedding w.maximalIdeal (x:F)
  have he : ‖b‖ = 1 := (FinitePlace.norm_embedding_eq w _).trans h
  have hd : ‖(orbitMatrix w x z).det‖ = 1 := by rw [orbitMatrix,cell_det]; exact he
  constructor
  · rintro ⟨t,ht,hm⟩
    simp only [hd,Nat.cast_zero,neg_zero,Real.rpow_zero,mul_one] at ht
    have hu : ‖t‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [ht,one_pow])
    have hi (i j) := hm i j
    simp only [norm_mul,hu,one_mul] at hi
    exact ⟨(completion_le _ _).mp (hi 0 0),(completion_le _ _).mp (hi 1 1)⟩
  rintro ⟨h1,h2⟩
  refine ⟨1,by simp [hd],?_⟩
  intro i j
  rw [one_mul,completion_le]
  have hb : b ∈ w.maximalIdeal.adicCompletionIntegers F := (completion_le _ _).mp he.le
  fin_cases i <;> fin_cases j
  · exact h1
  · exact sub_mem (mul_mem h1 h2) hb
  · exact one_mem (w.maximalIdeal.adicCompletionIntegers F)
  · exact h2

theorem omitted_shell (w : P) (x : Fˣ) (h : w (x:F) = 1) (z : pairAt w) :
    shellTest w x 0 z = if integralPair w z then 1 else 0 := by
  simp [shellTest,shellWeight,Set.indicator,shell_unit w x h]

theorem integral_outside (z : A × A) (T : Finset P) :
    z ∈ (cylinder T).prod (cylinder T) ↔ ∀ w ∉ T, integralPair w (localPair z w) := by
  constructor
  · rintro ⟨h1,h2⟩ w hw
    have he : FinitePlace.mk w.maximalIdeal ∉ T := by simpa
    exact ⟨h1 _ he,h2 _ he⟩
  intro hh
  have hi (v : Q) (hv : FinitePlace.mk v ∉ T) :
      z.1.2 v ∈ v.adicCompletionIntegers F ∧ z.2.2 v ∈ v.adicCompletionIntegers F := by
    let p := fun u : Q => z.1.2 u ∈ u.adicCompletionIntegers F ∧ z.2.2 u ∈ u.adicCompletionIntegers F
    have he : p (FinitePlace.mk v).maximalIdeal := hh _ hv
    rw [FinitePlace.maximalIdeal_mk] at he
    exact he
  exact ⟨fun v hv => (hi v hv).1,fun v hv => (hi v hv).2⟩

theorem integral_cofinite (z : A × A) :
    {w : P | ¬ integralPair w (localPair z w)}.Finite := by
  have he : ∀ᶠ v : Q in cofinite,
      z.1.2 v ∈ v.adicCompletionIntegers F ∧ z.2.2 v ∈ v.adicCompletionIntegers F :=
    z.1.2.property.and z.2.2.property
  exact (eventually_cofinite.mp he).preimage FinitePlace.maximalIdeal_injective.injOn

end QuadraticTwists.Hilbert.Hecke
