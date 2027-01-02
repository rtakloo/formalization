import Manin.LayerConductor
import Manin.PadicCharacter
import Manin.PrimeFibers
import Mathlib.NumberTheory.NumberField.FinitePlaces
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Tate's trace character at a finite place. The ring of multipliers of the trace dual
into the local integers defines the absolute different. The inverse assertion uses
only discreteness of the valuation, including at ramified places. -/

namespace Manin
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped nonZeroDivisors
universe u
variable {K : Type u} [Field K] [NumberField K]

/-! ### The prime below the place and the continuous embedding -/

/-- A small p-adic rational has bounded image, even if the target norm
is a nontrivial power of the p-adic one. -/
theorem layer_rat_bound {p : ℕ} [Fact p.Prime] {E : Type u} [NormedField E] [CharZero E]
    (hi : ∀ z : ℤ, ‖(z : E)‖ ≤ 1) (hd : ∀ n : ℕ, ¬ p ∣ n → ‖(n : E)‖ = 1)
    (q : ℚ) (h : ‖(q : ℚ_[p])‖ ≤ 1) : ‖(q : E)‖ ≤ 1 := by
  have hu := PadicInt.isUnit_iff.mp (PadicInt.isUnit_den q h)
  have hn : ¬ p ∣ q.den := by
    rw [← Int.natCast_dvd_natCast, ← PadicInt.norm_int_lt_one_iff_dvd, Int.cast_natCast, hu]
    exact lt_irrefl _
  rw [Rat.cast_def, norm_div, hd _ hn, div_one]
  exact hi _

theorem layer_padic_extension {p : ℕ} [hp : Fact p.Prime]
    {E : Type u} [NormedField E] [CharZero E] [CompleteSpace E]
    (hsmall : ‖(p : E)‖ < 1)
    (hb : ∀ q : ℚ, ‖(q : ℚ_[p])‖ ≤ 1 → ‖(q : E)‖ ≤ 1) :
    ∃ f : ℚ_[p] →+* E, Continuous f := by
  let i : ℚ →+* ℚ_[p] := Rat.castHom _
  let f : ℚ →+* E := Rat.castHom _
  letI : PseudoMetricSpace ℚ := PseudoMetricSpace.induced i inferInstance
  have h : IsUniformInducing i := ⟨rfl⟩
  have hd : DenseRange i := by
    rw [Metric.denseRange_iff]
    intro x ε hε
    obtain ⟨r,hr⟩ := Padic.rat_dense p x hε
    exact ⟨r, by rw [dist_eq_norm]; exact hr⟩
  have hu : UniformContinuous f := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hsmall
    have hp₀ : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have he : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    refine ⟨‖(p : ℚ_[p]) ^ n‖, norm_pos_iff.mpr (pow_ne_zero _ hp₀), ?_⟩
    intro x y hxy
    change dist (i x) (i y) < _ at hxy
    rw [dist_eq_norm, ← map_sub] at hxy ⊢
    have hx := hb ((x-y)/(p : ℚ)^n) (by
      rw [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, norm_div,
        div_le_one (norm_pos_iff.mpr (pow_ne_zero n hp₀))]
      exact hxy.le)
    rw [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, norm_div,
      div_le_one (norm_pos_iff.mpr (pow_ne_zero n he)), norm_pow] at hx
    exact hx.trans_lt hn
  exact ⟨IsDenseInducing.extendRingHom h hd hu,
    (uniformContinuous_uniformly_extend h hd hu).continuous⟩

omit [NumberField K] in
theorem layer_v_prime (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ rationalPrimeBelow v ∣ n := by
  rw [← Int.natCast_dvd_natCast, ← Ideal.mem_span_singleton, span_rationalPrimeBelow,
    Ideal.mem_comap, map_natCast]

def layerPrimeFact (v : HeightOneSpectrum (𝓞 K)) : Fact (rationalPrimeBelow v).Prime :=
  ⟨rationalPrimeBelow_prime v⟩

attribute [local instance] layerPrimeFact

theorem layer_padic_exists (v : HeightOneSpectrum (𝓞 K)) :
    ∃ f : ℚ_[rationalPrimeBelow v] →+* v.adicCompletion K, Continuous f := by
  letI : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap
    (algebraMap K (v.adicCompletion K)).injective
  apply layer_padic_extension
  · have h := (FinitePlace.norm_lt_one_iff_mem v (rationalPrimeBelow v)).mpr
      ((layer_v_prime v _).mpr dvd_rfl)
    simpa using h
  · apply layer_rat_bound
    · intro z
      have h := FinitePlace.norm_le_one v z
      simpa using h
    · intro n hn
      have h := (FinitePlace.norm_eq_one_iff_not_mem v n).mpr (mt (layer_v_prime v n).mp hn)
      simpa using h

/-! ### Finiteness of the local extension by density -/

abbrev LayerBase (v : HeightOneSpectrum (𝓞 K)) := ℚ_[rationalPrimeBelow v]

def layerPadicMap (v : HeightOneSpectrum (𝓞 K)) : LayerBase v →+* v.adicCompletion K :=
  (layer_padic_exists v).choose

def layerPadicAlgebra (v : HeightOneSpectrum (𝓞 K)) : Algebra (LayerBase v) (v.adicCompletion K) :=
  (layerPadicMap v).toAlgebra

attribute [local instance] layerPadicAlgebra

theorem layer_padic_continuous (v : HeightOneSpectrum (𝓞 K)) :
    Continuous (algebraMap (LayerBase v) (v.adicCompletion K)) :=
  (layer_padic_exists v).choose_spec

def layerPadicAction (v : HeightOneSpectrum (𝓞 K)) :
    ContinuousSMul (LayerBase v) (v.adicCompletion K) :=
  continuousSMul_of_algebraMap _ _ (layer_padic_continuous v)

attribute [local instance] layerPadicAction

theorem layer_v_norm (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    x ∈ v.adicCompletionIntegers K ↔ ‖x‖ ≤ 1 :=
  (Valued.toNormedField.norm_le_one_iff (x := x)).symm

theorem layer_int_extension {p : ℕ} [Fact p.Prime] {E : Type u} [NormedField E]
    (f : ℚ_[p] →+* E) (hf : Continuous f) (hz : ∀ z : ℤ, ‖(z : E)‖ ≤ 1)
    (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) : ‖f x‖ ≤ 1 := by
  have hc : Continuous (fun y : ℤ_[p] => ‖f y‖) := (hf.comp continuous_subtype_val).norm
  have h (y : ℤ_[p]) : ‖f y‖ ≤ 1 := by
    refine (PadicInt.denseRange_intCast (p := p)).induction_on
      (p := fun y : ℤ_[p] => ‖f y‖ ≤ 1) y (isClosed_le hc continuous_const) ?_
    intro z
    rw [PadicInt.coe_intCast, map_intCast]
    exact hz z
  exact h ⟨x,hx⟩

theorem layer_base_integral (v : HeightOneSpectrum (𝓞 K)) (x : LayerBase v)
    (hx : ‖x‖ ≤ 1) :
    algebraMap (LayerBase v) (v.adicCompletion K) x ∈ v.adicCompletionIntegers K := by
  rw [layer_v_norm]
  exact layer_int_extension _ (layer_padic_continuous v)
    (fun z => by simpa using FinitePlace.norm_le_one v z) x hx

theorem layer_dense (v : HeightOneSpectrum (𝓞 K)) :
    DenseRange (algebraMap K (v.adicCompletion K)) :=
  UniformSpace.Completion.denseRange_coe (α := WithVal (v.valuation K))

theorem layer_spans (v : HeightOneSpectrum (𝓞 K)) :
    Submodule.span (LayerBase v) (Set.range fun i =>
      algebraMap K (v.adicCompletion K) (integralBasis K i)) = ⊤ := by
  let f := algebraMap K (v.adicCompletion K)
  let S := Submodule.span (LayerBase v) (Set.range fun i => f (integralBasis K i))
  haveI : Module.Finite (LayerBase v) S := Module.Finite.span_of_finite _ (Set.finite_range _)
  refine top_unique fun x _ => (layer_dense v).induction_on (p := fun y => y ∈ S)
    x S.closed_of_finiteDimensional ?_
  intro a
  letI : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap f.injective
  change f a ∈ S
  rw [← (integralBasis K).sum_repr a, map_sum]
  apply S.sum_mem
  intro i _
  rw [Rat.smul_def]
  rw [map_mul, map_ratCast]
  have hi := S.smul_mem (((integralBasis K).repr a i : ℚ) : LayerBase v)
    (Submodule.subset_span (s := Set.range fun i => f (integralBasis K i)) (Set.mem_range_self i))
  rwa [Algebra.smul_def, map_ratCast] at hi

def layerPadicFinite (v : HeightOneSpectrum (𝓞 K)) :
    FiniteDimensional (LayerBase v) (v.adicCompletion K) := by
  let S := Submodule.span (LayerBase v) (Set.range fun i =>
    algebraMap K (v.adicCompletion K) (integralBasis K i))
  haveI : Module.Finite (LayerBase v) S := Module.Finite.span_of_finite _ (Set.finite_range _)
  exact FiniteDimensional.of_surjective S.subtype fun x =>
    ⟨⟨x, show x ∈ S by rw [show S = ⊤ from layer_spans v]; trivial⟩,rfl⟩

/-! ### Inverting a module of local multipliers -/

open Multiplicative

/-- The multiplier inverse inside this one completion. -/
def layerPolar (v : HeightOneSpectrum (𝓞 K)) (A : Set (v.adicCompletion K)) :
    Set (v.adicCompletion K) := {d | ∀ x ∈ A, d * x ∈ v.adicCompletionIntegers K}

theorem layer_v_step (v : HeightOneSpectrum (𝓞 K)) :
    ∃ π : v.adicCompletion K, π⁻¹ ∉ v.adicCompletionIntegers K ∧
      ∀ y : v.adicCompletion K, Valued.v y < 1 → π⁻¹ * y ∈ v.adicCompletionIntegers K := by
  obtain ⟨p,hp⟩ := v.valuation_exists_uniformizer K
  let π := (p : v.adicCompletion K)
  have hπ : Valued.v π = ofAdd (-1 : ℤ) :=
    (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v p).trans hp
  refine ⟨π, ?_, ?_⟩
  · rw [HeightOneSpectrum.not_mem_adicCompletionIntegers, map_inv₀, hπ,
      ← WithZero.coe_inv, WithZero.one_lt_coe, ← ofAdd_zero, ← ofAdd_neg, ofAdd_lt]
    decide
  · intro y hy
    by_cases hz : Valued.v y = 0
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, hz, mul_zero]
      exact zero_le_one
    obtain ⟨d,hd⟩ : ∃ d : ℤ, Valued.v y = ofAdd d := Option.ne_none_iff_exists'.mp hz
    rw [hd, WithZero.coe_lt_one, ← ofAdd_zero, ofAdd_lt] at hy
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, map_inv₀, hπ, hd,
      ← WithZero.coe_inv, ← WithZero.coe_mul, WithZero.coe_le_one, ← toAdd_le,
      toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd, toAdd_one]
    omega

/-- Discreteness separates any element outside a lattice by an integral
multiplier test. No bound on the index or ramification is required. -/
theorem layer_polar_polar (v : HeightOneSpectrum (𝓞 K)) (A : Set (v.adicCompletion K))
    (hz : 0 ∈ A) (hm : ∀ t ∈ v.adicCompletionIntegers K, ∀ y ∈ A, t * y ∈ A) :
    layerPolar v (layerPolar v A) = A := by
  ext x
  constructor
  · intro hx
    by_contra hn
    have hx₀ : x ≠ 0 := fun e => hn (e.symm ▸ hz)
    obtain ⟨π,hπ,hstep⟩ := layer_v_step v
    apply hπ
    have eq : x * (π⁻¹ * x⁻¹) = π⁻¹ := by rw [mul_left_comm, mul_inv_cancel₀ hx₀, mul_one]
    rw [← eq]
    refine hx (π⁻¹ * x⁻¹) ?_
    intro y hy
    rw [mul_assoc]
    apply hstep
    by_contra! h
    have hy₀ : y ≠ 0 := by
      rintro rfl
      simp at h
    have hi : (x⁻¹ * y)⁻¹ ∈ v.adicCompletionIntegers K := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀]
      exact inv_le_one_of_one_le₀ h
    apply hn
    convert hm _ hi _ hy using 1
    field_simp
  · intro hx d hd
    rw [mul_comm]
    exact hd x hx

/-! ### The character, its normalization and its annihilator -/

attribute [local instance] layerPadicFinite

/-- The trace to the rational completion under this place. -/
def layerTrace (v : HeightOneSpectrum (𝓞 K)) :
    v.adicCompletion K →ₗ[LayerBase v] LayerBase v :=
  Algebra.trace (LayerBase v) (v.adicCompletion K)

theorem layer_trace_continuous (v : HeightOneSpectrum (𝓞 K)) :
    Continuous (layerTrace v) := (layerTrace v).continuous_of_finiteDimensional

/-- The complementary module, defined by trace integrality on every local integer. -/
def layerCodifferent (v : HeightOneSpectrum (𝓞 K)) : Set (v.adicCompletion K) :=
  {x | ∀ t ∈ v.adicCompletionIntegers K, ‖layerTrace v (t * x)‖ ≤ 1}

/-- The absolute local different is the multiplier inverse of the trace dual. -/
def layerDifferent (v : HeightOneSpectrum (𝓞 K)) : Set (v.adicCompletion K) :=
  layerPolar v (layerCodifferent v)

theorem layer_codifferent_inverse (v : HeightOneSpectrum (𝓞 K)) :
    layerPolar v (layerDifferent v) = layerCodifferent v := by
  apply layer_polar_polar
  · intro t _
    simp
  · intro t ht y hy a ha
    rw [← mul_assoc]
    exact hy _ (mul_mem ha ht)

/-- The rational character of the existing p-adic construction. -/
def layerRationalCharacter (v : HeightOneSpectrum (𝓞 K)) : AddChar (LayerBase v) ℂ :=
  (exists_standard_padic_character (rationalPrimeBelow v)).choose

theorem layer_character_sign (v : HeightOneSpectrum (𝓞 K)) (a : ℤ) (n : ℕ) :
    layerRationalCharacter v ((a : LayerBase v) / (rationalPrimeBelow v : LayerBase v) ^ n) =
      Complex.exp (((a : ℂ) / (rationalPrimeBelow v : ℂ) ^ n) * (2 * Real.pi * Complex.I)) :=
  (exists_standard_padic_character (rationalPrimeBelow v)).choose_spec.2.1 a n

def layerTraceCharacter (v : HeightOneSpectrum (𝓞 K)) : AddChar (v.adicCompletion K) ℂ :=
  (layerRationalCharacter v).compAddMonoidHom (layerTrace v).toAddMonoidHom

theorem layer_character_continuous (v : HeightOneSpectrum (𝓞 K)) :
    Continuous (layerTraceCharacter v) :=
  (exists_standard_padic_character (rationalPrimeBelow v)).choose_spec.2.2.2.comp
    (layer_trace_continuous v)

theorem layer_character_norm (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    ‖layerTraceCharacter v x‖ = 1 :=
  (exists_standard_padic_character (rationalPrimeBelow v)).choose_spec.2.2.1 (layerTrace v x)

theorem layer_character_kernel (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    layerTraceCharacter v x = 1 ↔ ‖layerTrace v x‖ ≤ 1 :=
  (exists_standard_padic_character (rationalPrimeBelow v)).choose_spec.1 (layerTrace v x)

/-- Tate's annihilator with every integral test and both inclusions. -/
theorem layer_annihilator (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    (∀ t ∈ v.adicCompletionIntegers K, layerTraceCharacter v (t * x) = 1) ↔
      x ∈ layerPolar v (layerDifferent v) := by
  rw [layer_codifferent_inverse]
  exact forall₂_congr fun t _ => layer_character_kernel v (t * x)

theorem layer_htate (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K)
    (h : ∀ t ∈ v.adicCompletionIntegers K, layerTraceCharacter v (t * x) = 1) :
    ∀ d ∈ layerDifferent v, d * x ∈ v.adicCompletionIntegers K := by
  intro d hd
  rw [mul_comm]
  exact (layer_annihilator v x).mp h d hd

/-- The exact conductor application, isolating the global image condition. -/
theorem layer_conductor_of_different
    (hdiff : ∀ v : HeightOneSpectrum (𝓞 K), ∀ d ∈ differentIdeal ℤ (𝓞 K),
      algebraMap (𝓞 K) (v.adicCompletion K) d ∈ layerDifferent v) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ x ∉ v.adicCompletionIntegers K,
      ∃ t ∈ v.adicCompletionIntegers K, layerTraceCharacter v (t * x) ≠ 1 :=
  cofinite_layer_conductor (fun v => layerTraceCharacter v) layerDifferent layer_htate hdiff

theorem layer_character_nontrivial (v : HeightOneSpectrum (𝓞 K)) :
    ∃ x : v.adicCompletion K, layerTraceCharacter v x ≠ 1 := by
  obtain ⟨x,hx⟩ := Algebra.trace_surjective (LayerBase v) (v.adicCompletion K)
    (rationalPrimeBelow v : LayerBase v)⁻¹
  refine ⟨x, ?_⟩
  rw [Ne, layer_character_kernel, layerTrace, hx, norm_inv, not_le,
    padicNormE.norm_p, inv_inv]
  exact_mod_cast (rationalPrimeBelow_prime v).one_lt

end
end Manin
