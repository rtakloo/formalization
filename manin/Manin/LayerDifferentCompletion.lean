import Manin.LayerTateAnnihilator
import Mathlib.Algebra.Algebra.Hom.Rat

/-! The absolute different at one completion. Trace-dual coordinates give the
forward inclusion. Approximation of the projection onto a single place by
global integers gives the reverse, also above a split or ramified prime. -/

namespace Manin
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped nonZeroDivisors
universe u
variable {K : Type u} [Field K] [NumberField K]

/-! ### Trace-dual bases and orthogonality -/

open Module

abbrev LayerIndex (K : Type u) [Field K] [NumberField K] := Free.ChooseBasisIndex ℤ (𝓞 K)

def layerDual (K : Type u) [Field K] [NumberField K] : Basis (LayerIndex K) ℚ K :=
  (Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K) (integralBasis K)

theorem layer_trace_dual (i : LayerIndex K) (x : K) :
    Algebra.trace ℚ K (layerDual K i * x) = (integralBasis K).repr x i := by
  change Algebra.traceForm ℚ K (layerDual K i) x = _
  rw [layerDual, ← LinearMap.BilinForm.toDual_def, LinearMap.BilinForm.dualBasis,
    Basis.map_apply, LinearEquiv.apply_symm_apply]
  rw [Basis.coe_dualBasis]; rfl

theorem layer_dual_mem (i : LayerIndex K) :
    layerDual K i ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [FractionalIdeal.mem_dual (show (1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 from one_ne_zero)]
  intro a ha
  obtain ⟨x, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
  change Algebra.trace ℚ K (layerDual K i * _) ∈ _
  rw [layer_trace_dual, integralBasis_repr_apply]
  exact ⟨_, rfl⟩

theorem layer_diff_dual (d : 𝓞 K) (hd : d ∈ differentIdeal ℤ (𝓞 K)) (i : LayerIndex K) :
    ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = algebraMap (𝓞 K) K d * layerDual K i := by
  have h : algebraMap (𝓞 K) K d ∈
      (↑(differentIdeal ℤ (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :=
    (FractionalIdeal.mem_coeIdeal _).mpr ⟨d,hd,rfl⟩
  rw [coeIdeal_differentIdeal ℤ ℚ K (𝓞 K),
    FractionalIdeal.mem_inv_iff (FractionalIdeal.dual_ne_zero ℤ ℚ (show (1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 from one_ne_zero))] at h
  exact (FractionalIdeal.mem_one_iff _).mp (h _ (layer_dual_mem i))

/-- Trace-dual bases separate *all* embeddings, including those above distinct primes. -/
theorem layer_orthogonal {E : Type*} [Field E] [CharZero E] [IsAlgClosed E]
    (σ τ : K →ₐ[ℚ] E) [Decidable (σ = τ)] :
    ∑ i, σ (layerDual K i) * τ (integralBasis K i) = if σ = τ then 1 else 0 := by
  classical
  let A : Matrix (LayerIndex K) (K →ₐ[ℚ] E) E := Matrix.of fun i φ => φ (integralBasis K i)
  let B : Matrix (K →ₐ[ℚ] E) (LayerIndex K) E := Matrix.of fun φ i => φ (layerDual K i)
  let e : LayerIndex K ≃ (K →ₐ[ℚ] E) := Fintype.equivOfCardEq (by
    rw [AlgHom.card, Module.finrank_eq_card_basis (integralBasis K)])
  have hab : A * B = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    change ∑ φ : K →ₐ[ℚ] E, φ (integralBasis K i) * φ (layerDual K j) = _
    simp_rw [← map_mul]
    rw [← trace_eq_sum_embeddings, mul_comm, layer_trace_dual, Basis.repr_self, Finsupp.single_apply]
    split <;> simp_all only [eq_comm, map_one, map_zero, ↓reduceIte]
  have h := congrArg (fun M => M σ τ) ((Matrix.mul_eq_one_comm_of_equiv e).mp hab)
  by_cases he : σ = τ <;> simpa only [Matrix.mul_apply, Matrix.one_apply, A, B, Matrix.of_apply, he, if_true, if_false] using h

/-! ### Expansion at one place -/

/-- Project the global trace-dual expansion onto one local field. Distinct
local embeddings remain distinct on the global field by the span hypothesis. -/
theorem layer_local_expansion_aux {F : Type} [Field F] [CharZero F]
    {L : Type u} [Field L] [Algebra F L] [FiniteDimensional F L]
    {C : Type u} [Field C] [CharZero C] [IsAlgClosed C] [Algebra F C]
    (ρ : L →ₐ[F] C) (g : K →+* L)
    (hs : Submodule.span F (Set.range fun i => g (integralBasis K i)) = ⊤) (x : L) :
    ∑ i, g (layerDual K i) * algebraMap F L (Algebra.trace F L (g (integralBasis K i) * x)) = x := by
  classical
  let res : (L →ₐ[F] C) → K →ₐ[ℚ] C := fun σ => (σ.toRingHom.comp g).toRatAlgHom
  have hr : Function.Injective res := by
    intro σ τ h
    apply AlgHom.ext
    intro y
    have hy : y ∈ Submodule.span F (Set.range fun i => g (integralBasis K i)) := by rw [hs]; trivial
    induction hy using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      exact DFunLike.congr_fun h (integralBasis K i)
    | zero => rw [map_zero, map_zero]
    | add a b ha hb h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | smul r a ha ih => rw [map_smul, map_smul, ih]
  apply (show Function.Injective ρ from ρ.injective)
  rw [map_sum]
  have ht (y : L) : ρ (algebraMap F L (Algebra.trace F L y)) = ∑ σ : L →ₐ[F] C, σ y :=
    (ρ.commutes _).trans (trace_eq_sum_embeddings C)
  simp only [map_mul, ht, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  have h (σ : L →ₐ[F] C) :
      ∑ i, ρ (g (layerDual K i)) * σ (g (integralBasis K i)) =
        if ρ = σ then 1 else 0 := by
    have hh := layer_orthogonal (res ρ) (res σ)
    rw [hr.eq_iff] at hh
    exact hh
  simp_rw [← Finset.sum_mul, h]
  simp

theorem layer_local_expansion {F : Type} [Field F] [CharZero F]
    {L : Type u} [Field L] [Algebra F L] [FiniteDimensional F L]
    (g : K →+* L)
    (hs : Submodule.span F (Set.range fun i => g (integralBasis K i)) = ⊤) (x : L) :
    ∑ i, g (layerDual K i) * algebraMap F L (Algebra.trace F L (g (integralBasis K i) * x)) = x := by
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  exact layer_local_expansion_aux (IsScalarTower.toAlgHom F L (AlgebraicClosure L)) g hs x

/-! ### The exact image premise of the conductor theorem -/

attribute [local instance] layerPrimeFact layerPadicAlgebra layerPadicAction layerPadicFinite

/-- Every global different element is in the local different at this *one*
place, with no exclusion of ramification. -/
theorem layer_hdiff (v : HeightOneSpectrum (𝓞 K)) (d : 𝓞 K)
    (hd : d ∈ differentIdeal ℤ (𝓞 K)) :
    algebraMap (𝓞 K) (v.adicCompletion K) d ∈ layerDifferent v := by
  intro x hx
  let g := algebraMap K (v.adicCompletion K)
  have h := layer_local_expansion (F := LayerBase v) g (layer_spans v) x
  rw [← h, Finset.mul_sum]
  apply sum_mem
  intro i _
  rw [← mul_assoc]
  apply mul_mem
  · obtain ⟨a,ha⟩ := layer_diff_dual d hd i
    have hg : g (algebraMap (𝓞 K) K d) = algebraMap (𝓞 K) (v.adicCompletion K) d := rfl
    rw [← hg, ← map_mul, ← ha]
    exact HeightOneSpectrum.coe_mem_adicCompletionIntegers v a
  · apply layer_base_integral
    apply hx
    rw [integralBasis_apply]
    exact HeightOneSpectrum.coe_mem_adicCompletionIntegers v _

/-! ### Extension through the localization at the chosen prime -/

/-- Integral elements of the multiplier inverse form an ideal of the local integers. -/
def layerDifferentIdeal (v : HeightOneSpectrum (𝓞 K)) : Ideal (v.adicCompletionIntegers K) where
  carrier := {d | (d : v.adicCompletion K) ∈ layerDifferent v}
  zero_mem' := by
    intro x _
    simp
    exact zero_mem _
  add_mem' := by
    intro a b ha hb x hx
    change ((a : v.adicCompletion K) + b) * x ∈ v.adicCompletionIntegers K
    rw [add_mul]
    exact add_mem (ha x hx) (hb x hx)
  smul_mem' := by
    intro a b hb x hx
    change ((a : v.adicCompletion K) * b) * x ∈ v.adicCompletionIntegers K
    rw [mul_assoc]
    exact mul_mem a.property (hb x hx)

/-- Extension of the global ideal to the completed integer ring. -/
theorem layer_different_extension (v : HeightOneSpectrum (𝓞 K)) :
    Ideal.map (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
      (differentIdeal ℤ (𝓞 K)) ≤ layerDifferentIdeal v := by
  exact Ideal.map_le_iff_le_comap.mpr fun d hd => layer_hdiff v d hd

theorem layer_invert (v : HeightOneSpectrum (𝓞 K)) (s : v.asIdeal.primeCompl) :
    IsUnit (algebraMap (𝓞 K) (v.adicCompletionIntegers K) s) := by
  let g := algebraMap (𝓞 K) (v.adicCompletionIntegers K)
  have hs : ‖(g s : v.adicCompletion K)‖ = 1 :=
    (FinitePlace.norm_eq_one_iff_not_mem v s.val).mpr s.property
  have hi : (g s : v.adicCompletion K)⁻¹ ∈ v.adicCompletionIntegers K := by
    rw [layer_v_norm, norm_inv, hs, inv_one]
  have hn : (g s : v.adicCompletion K) ≠ 0 := norm_pos_iff.mp (by rw [hs]; exact zero_lt_one)
  exact isUnit_iff_exists_inv.mpr ⟨⟨_,hi⟩, Subtype.ext (mul_inv_cancel₀ hn)⟩

theorem layer_local_factor {A B : Type*} [CommRing A] [CommRing B]
    (P : Ideal A) [P.IsPrime] (g : A →+* B)
    (hu : ∀ s : P.primeCompl, IsUnit (g s)) (I : Ideal A) :
    ∃ f : Localization.AtPrime P →+* B, f.comp (algebraMap A _) = g ∧
      Ideal.map f (Ideal.map (algebraMap A _) I) = Ideal.map g I := by
  let f : Localization.AtPrime P →+* B := IsLocalization.lift hu
  have hf : f.comp (algebraMap A _) = g := RingHom.ext (fun a => IsLocalization.lift_eq hu a)
  refine ⟨f,hf,?_⟩
  rw [Ideal.map_map, hf]

/-- Inverting every element outside the chosen prime before extending
to the completed integers gives the very same ideal. -/
theorem layer_different_localize (v : HeightOneSpectrum (𝓞 K)) :
    ∃ f : Localization.AtPrime v.asIdeal →+* v.adicCompletionIntegers K,
      f.comp (algebraMap (𝓞 K) _) = algebraMap (𝓞 K) (v.adicCompletionIntegers K) ∧
      Ideal.map f (Ideal.map (algebraMap (𝓞 K) _) (differentIdeal ℤ (𝓞 K))) =
        Ideal.map (algebraMap (𝓞 K) (v.adicCompletionIntegers K)) (differentIdeal ℤ (𝓞 K)) :=
  layer_local_factor v.asIdeal _ (layer_invert v) _

/-! ### Approximating a projection with controlled denominators -/

theorem layer_fraction_mul {p : ℕ} {q r : ℚ} (hq : PadicFraction p q)
    (hr : PadicFraction p r) : PadicFraction p (q*r) := by
  obtain ⟨n,a,ha⟩ := hq
  obtain ⟨m,b,hb⟩ := hr
  refine ⟨n+m,a*b,?_⟩
  rw [pow_add, Int.cast_mul, ← ha, ← hb]
  ring

theorem layer_fraction_sum {p : ℕ} {α : Type*} (s : Finset α) (q : α → ℚ)
    (h : ∀ i, PadicFraction p (q i)) : PadicFraction p (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact padicFraction_add (h i) ih

/-- The subgroup ℤ[1/p] is dense in the rational completion. -/
theorem layer_fraction_limit {p : ℕ} [hp : Fact p.Prime] (x : ℚ_[p]) :
    ∃ q : ℕ → ℚ, (∀ n, PadicFraction p (q n)) ∧
      Tendsto (fun n => (q n : ℚ_[p])) atTop (𝓝 x) := by
  choose a ha hb using fun n : ℕ => exists_padic_fraction (x / (p : ℚ_[p])^n)
  refine ⟨fun n => a n * (p : ℚ)^n, fun n => layer_fraction_mul (ha n)
    ⟨0,(p : ℤ)^n,by simp⟩, ?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _)
    _ (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (padicNormE.norm_p_lt_one (p := p)))
  intro n
  rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, norm_sub_rev]
  have h := mul_le_mul_of_nonneg_right (hb n) (norm_nonneg ((p : ℚ_[p]) ^ n))
  rw [← norm_mul, sub_mul, div_mul_cancel₀ _ (pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)),
    one_mul, norm_pow] at h
  exact h

theorem layer_integral_of_coordinates (x : K)
    (hx : ∀ i, ∃ a : ℤ, (integralBasis K).repr x i = (a : ℚ)) :
    ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = x := by
  apply (mem_span_integralBasis K).mp
  rw [← (integralBasis K).sum_repr x]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨a,ha⟩ := hx i
  rw [ha, Int.cast_smul_eq_zsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

omit [NumberField K] in
open Polynomial in
theorem layer_integral_of_defect (x : K) (a : 𝓞 K)
    (ha : algebraMap (𝓞 K) K a = x * x - x) :
    ∃ b : 𝓞 K, algebraMap (𝓞 K) K b = x := by
  have h : IsIntegral ℤ (x * x - x) := ha ▸ a.property
  have hi : IsIntegral ℤ x := by
    apply IsIntegral.of_aeval_monic (p := X * (X - C (1 : ℤ)))
      (monic_X.mul (monic_X_sub_C _)) (by rw [natDegree_mul monic_X.ne_zero (monic_X_sub_C _).ne_zero, natDegree_X, natDegree_X_sub_C]; decide)
    simpa [mul_sub] using h
  exact ⟨⟨x,hi⟩,rfl⟩

/-! ### Coordinates of the idempotence defect -/

/-- In an integral basis the multiplication table has integer entries.
Consequently the p-power denominator condition survives z² - z. -/
theorem layer_fraction_square {p : ℕ} (q : LayerIndex K → ℚ)
    (h : ∀ i, PadicFraction p (q i)) (i : LayerIndex K) :
    let z := ∑ j, q j • integralBasis K j
    PadicFraction p ((integralBasis K).repr (z * z - z) i) := by
  let f := (integralBasis K).coord i
  have hc (a : 𝓞 K) : PadicFraction p (f (algebraMap (𝓞 K) K a)) := by
    change PadicFraction p ((integralBasis K).repr _ i)
    rw [integralBasis_repr_apply]
    exact ⟨0, (RingOfIntegers.basis K).repr a i, by simp⟩
  let z := ∑ j, q j • integralBasis K j
  change PadicFraction p (f (z * z - z))
  rw [map_sub, sub_eq_add_neg]
  apply padicFraction_add
  · unfold z
    rw [Finset.sum_mul, map_sum]
    apply layer_fraction_sum
    intro a
    rw [smul_mul_assoc, map_smul, smul_eq_mul, Finset.mul_sum, map_sum]
    apply layer_fraction_mul (h a)
    apply layer_fraction_sum
    intro b
    rw [mul_smul_comm, map_smul, smul_eq_mul, integralBasis_apply, integralBasis_apply,
      ← map_mul (algebraMap (𝓞 K) K)]
    exact layer_fraction_mul (h b) (hc _)
  · apply padicFraction_neg
    unfold z
    rw [map_sum]
    apply layer_fraction_sum
    intro a
    rw [map_smul, smul_eq_mul, integralBasis_apply]
    exact layer_fraction_mul (h a) (hc _)

/-! ### The two trace limits -/

/-- Approximate the functional given by one local trace in the global trace pairing. -/
theorem layer_trace_approx (v : HeightOneSpectrum (𝓞 K))
    (q : ℕ → LayerIndex K → ℚ)
    (hq : ∀ i, Tendsto (fun n => (q n i : LayerBase v)) atTop
      (𝓝 (layerTrace v (algebraMap K (v.adicCompletion K) (layerDual K i))))) (x : K) :
    Tendsto (fun n => (Algebra.trace ℚ K (x * (∑ i, q n i • integralBasis K i)) : LayerBase v))
      atTop (𝓝 (layerTrace v (algebraMap K (v.adicCompletion K) x))) := by
  let g := algebraMap K (v.adicCompletion K)
  have h (i : LayerIndex K) :
      (Algebra.trace ℚ K (x * integralBasis K i) : LayerBase v) =
        (((layerDual K).repr x i : ℚ) : LayerBase v) := by
    congr 1
    conv_lhs => rw [← (layerDual K).sum_repr x]
    rw [Finset.sum_mul, map_sum]
    simp only [smul_mul_assoc, map_smul, layer_trace_dual, Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  have e : layerTrace v (g x) =
      ∑ i, ((Algebra.trace ℚ K (x * integralBasis K i) : ℚ) : LayerBase v) *
        layerTrace v (g (layerDual K i)) := by
    letI : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap g.injective
    simp_rw [h]
    conv_lhs => rw [← (layerDual K).sum_repr x]
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Rat.smul_def, map_mul, map_ratCast, ← map_ratCast
      (algebraMap (LayerBase v) (v.adicCompletion K)), ← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [e]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
  apply tendsto_finset_sum
  intro i _
  rw [mul_comm (_ : LayerBase v)]
  exact (hq i).mul tendsto_const_nhds

/-- The same limit for the squares expresses idempotence of the local projection. -/
theorem layer_trace_square_approx (v : HeightOneSpectrum (𝓞 K))
    (q : ℕ → LayerIndex K → ℚ)
    (hq : ∀ i, Tendsto (fun n => (q n i : LayerBase v)) atTop
      (𝓝 (layerTrace v (algebraMap K (v.adicCompletion K) (layerDual K i))))) (x : K) :
    let z := fun n => ∑ i, q n i • integralBasis K i
    Tendsto (fun n => (Algebra.trace ℚ K (x * (z n * z n)) : LayerBase v))
      atTop (𝓝 (layerTrace v (algebraMap K (v.adicCompletion K) x))) := by
  let g := algebraMap K (v.adicCompletion K)
  have e : layerTrace v (g x) =
      ∑ i, layerTrace v (g (layerDual K i)) * layerTrace v (g (x * integralBasis K i)) := by
    have hh := congrArg (layerTrace v)
      (layer_local_expansion (F := LayerBase v) g (layer_spans v) (g x))
    rw [map_sum] at hh
    refine hh.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm, map_mul g, mul_comm (g x)]
    rfl
  rw [e]
  let z := fun n => ∑ i, q n i • integralBasis K i
  have a (n : ℕ) : x * (z n * z n) = ∑ i, q n i • ((x * integralBasis K i) * z n) := by
    rw [← mul_assoc]
    change (x * ∑ i, q n i • integralBasis K i) * z n = _
    conv_lhs => lhs; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    simp only [mul_smul_comm, smul_mul_assoc]
  change Tendsto (fun n => (Algebra.trace ℚ K (x * (z n * z n)) : LayerBase v)) _ _
  simp only [a, map_sum, map_smul, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
  exact tendsto_finset_sum _ fun i _ => (hq i).mul (layer_trace_approx v q hq (x * integralBasis K i))

/-! ### Approximation in the local integer ring -/

/-- A global element integral at a single finite place has a denominator
outside that prime. No principal generator for the prime is needed. -/
theorem layer_unit_denominator (v : HeightOneSpectrum (𝓞 K)) (a : K)
    (ha : v.valuation K a ≤ 1) :
    ∃ s m : 𝓞 K, s ∉ v.asIdeal ∧ a * algebraMap (𝓞 K) K s = algebraMap (𝓞 K) K m := by
  obtain ⟨⟨r, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) a
  change a * algebraMap (𝓞 K) K d = algebraMap (𝓞 K) K r at hd
  rw [show a = IsLocalization.mk' K r d from IsLocalization.eq_mk'_iff_mul_eq.mpr hd,
    v.valuation_of_mk', div_le_one₀ (show 0 < v.intValuation d from v.intValuation_zero_le d)] at ha
  have hd₀ : (Ideal.span {(d : 𝓞 K)} : Ideal (𝓞 K)) ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact nonZeroDivisors.coe_ne_zero d
  obtain ⟨n, J, hJ, hfac⟩ := WfDvdMonoid.max_power_factor hd₀ v.irreducible
  have hr : r ∈ v.asIdeal ^ n := by
    rw [← Ideal.dvd_span_singleton, ← v.intValuation_le_pow_iff_dvd]
    exact ha.trans ((v.intValuation_le_pow_iff_dvd _ _).mpr ⟨J, hfac⟩)
  obtain ⟨s, hs, hunit⟩ := Set.not_subset.mp
    (show ¬ (J : Set (𝓞 K)) ⊆ v.asIdeal from mt Ideal.dvd_iff_le.mpr hJ)
  have hdiv : r * s ∈ Ideal.span {(d : 𝓞 K)} := by
    rw [hfac]
    exact Ideal.mul_mem_mul hr hs
  obtain ⟨m, hm⟩ := Ideal.mem_span_singleton.mp hdiv
  refine ⟨s, m, hunit, ?_⟩
  apply mul_right_cancel₀ (show algebraMap (𝓞 K) K d ≠ 0 from
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr
      (nonZeroDivisors.coe_ne_zero d))
  rw [mul_right_comm, hd, ← map_mul, hm, map_mul, mul_comm]

/-- Approximate a locally integral element of the number field by global
integers using a residue inverse of its denominator. -/
theorem layer_integral_approx (v : HeightOneSpectrum (𝓞 K)) (a : K)
    (ha : algebraMap K (v.adicCompletion K) a ∈ v.adicCompletionIntegers K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : 𝓞 K, dist (algebraMap K (v.adicCompletion K) a)
      (algebraMap (𝓞 K) (v.adicCompletion K) b) < ε := by
  let x := algebraMap K (v.adicCompletion K) a
  let f := algebraMap (𝓞 K) (v.adicCompletion K)
  have hva : v.valuation K a ≤ 1 := by
    rw [← v.valuedAdicCompletion_eq_valuation' a]
    exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ v).mp ha
  obtain ⟨s, m, hs, hm⟩ := layer_unit_denominator v a hva
  obtain ⟨t, u, hu, hsum⟩ := v.isMaximal.exists_inv hs
  have hu' : ‖f u‖ < 1 := (FinitePlace.norm_lt_one_iff_mem v u).mpr hu
  have hmx : x * f s = f m := by
    simpa only [map_mul] using congrArg (algebraMap K (v.adicCompletion K)) hm
  have htx : f (t * m) = (1 - f u) * x := by
    have he : f t * f s = 1 - f u := by
      rw [eq_sub_iff_add_eq, ← map_mul, ← map_add, hsum, map_one]
    rw [← he, map_mul, ← hmx]
    ring
  have aux (n : ℕ) : ∃ b, x - f b = f u ^ n * x := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨t*m + u*b, ?_⟩
      rw [map_add, map_mul f u, htx, pow_succ', mul_assoc, ← hb]
      ring
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hu'
  obtain ⟨b, hb⟩ := aux n
  refine ⟨b, ?_⟩
  change dist x (f b) < ε
  rw [dist_eq_norm, hb, norm_mul, norm_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) ((layer_v_norm v x).mp ha)) hn

/-- Global integers are dense in the ring of integers at each finite place. -/
theorem layer_integer_dense (v : HeightOneSpectrum (𝓞 K)) :
    DenseRange (algebraMap (𝓞 K) (v.adicCompletionIntegers K)) := by
  rw [Metric.denseRange_iff]
  intro x ε hε
  let f := algebraMap K (v.adicCompletion K)
  let g := algebraMap (𝓞 K) (v.adicCompletion K)
  have hhalf := half_pos hε
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp (layer_dense v) x (min (ε/2) 1)
    (lt_min hhalf zero_lt_one)
  have hd : x.val - f a ∈ v.adicCompletionIntegers K := by
    rw [layer_v_norm, ← dist_eq_norm]
    exact (lt_min_iff.mp ha).2.le
  have hi : f a ∈ v.adicCompletionIntegers K := by
    simpa only [sub_sub_cancel] using (v.adicCompletionIntegers K).sub_mem x.property hd
  obtain ⟨b, hb⟩ := layer_integral_approx v a hi hhalf
  refine ⟨b, ?_⟩
  change dist x.val (g b) < ε
  exact (dist_triangle _ (f a) _).trans_lt
    ((add_lt_add (lt_min_iff.mp ha).1 hb).trans_eq (add_halves ε))

/-! ### Trace integrality of the global complementary module -/

/-- Approximate the single-place trace by global traces against global
integers. The coordinate defect z²-z tends to zero p-adically and has
only p-power denominators. Eventually it is integral, forcing z integral. -/
theorem layer_projector (v : HeightOneSpectrum (𝓞 K)) :
    ∃ z : ℕ → K, (∀ᶠ n in atTop, ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = z n) ∧
      ∀ x : K, Tendsto (fun n => (Algebra.trace ℚ K (x * z n) : LayerBase v))
        atTop (𝓝 (layerTrace v (algebraMap K (v.adicCompletion K) x))) := by
  let g := algebraMap K (v.adicCompletion K)
  choose r hr ht using fun i => layer_fraction_limit
    (layerTrace v (g (layerDual K i)))
  let q := fun n i => r i n
  let z := fun n => ∑ i, q n i • integralBasis K i
  refine ⟨z, ?_, layer_trace_approx v q ht⟩
  have h (i : LayerIndex K) :
      ∀ᶠ n in atTop, ∃ a : ℤ, (integralBasis K).repr (z n * z n - z n) i = (a : ℚ) := by
    have hlim : Tendsto (fun n => ((integralBasis K).repr (z n * z n - z n) i : LayerBase v))
        atTop (𝓝 0) := by
      have hl := (layer_trace_square_approx v q ht (layerDual K i)).sub
        (layer_trace_approx v q ht (layerDual K i))
      rw [sub_self] at hl
      simp only [← layer_trace_dual]
      simp only [mul_sub, map_sub, Rat.cast_sub]
      exact hl
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with n hn
    apply padicFraction_integral (layer_fraction_square (K := K) (q n) (fun i => hr i n) i)
    rw [dist_zero_right] at hn
    exact hn.le
  filter_upwards [eventually_all.mpr h] with n hn
  obtain ⟨a,ha⟩ := layer_integral_of_coordinates _ hn
  exact layer_integral_of_defect (z n) a ha

/-- Global complementary module elements pass every integral test at v. -/
theorem layer_dual_local (v : HeightOneSpectrum (𝓞 K))
    (a : K) (ha : a ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)) :
    algebraMap K (v.adicCompletion K) a ∈ layerCodifferent v := by
  let g := algebraMap K (v.adicCompletion K)
  obtain ⟨z,hz,ht⟩ := layer_projector v
  rw [FractionalIdeal.mem_dual (show (1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 from one_ne_zero)] at ha
  have h (b : 𝓞 K) : ‖layerTrace v (g (algebraMap (𝓞 K) K b) * g a)‖ ≤ 1 := by
    rw [mul_comm, ← map_mul]
    apply le_of_tendsto (ht _).norm
    filter_upwards [hz] with n hn
    obtain ⟨c,hc⟩ := hn
    have hi : algebraMap (𝓞 K) K (b*c) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) :=
      (FractionalIdeal.mem_one_iff _).mpr ⟨_,rfl⟩
    obtain ⟨m,hm⟩ := ha _ hi
    change (m : ℚ) = Algebra.trace ℚ K (a * algebraMap (𝓞 K) K (b*c)) at hm
    rw [map_mul (algebraMap (𝓞 K) K), hc, ← mul_assoc] at hm
    rw [← hm, Rat.cast_intCast]
    exact padicNormE.norm_int_le_one _
  intro t ht
  have hc : Continuous (fun y : v.adicCompletionIntegers K => ‖layerTrace v (y.val * g a)‖) :=
    ((layer_trace_continuous v).comp (continuous_subtype_val.mul continuous_const)).norm
  exact (layer_integer_dense v).induction_on
    (p := fun y => ‖layerTrace v (y.val * g a)‖ ≤ 1) ⟨t,ht⟩ (isClosed_le hc continuous_const) h

/-! ### Reversing the inclusion by fractional ideal multiplication -/

/-- If global trace-dual elements are locally trace-integral, every local
different element is integral and belongs to the extended global ideal. -/
theorem layer_different_reverse (v : HeightOneSpectrum (𝓞 K))
    (hdual : ∀ a ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K),
      algebraMap K (v.adicCompletion K) a ∈ layerCodifferent v)
    (y : v.adicCompletion K) (hy : y ∈ layerDifferent v) :
    ∃ h : y ∈ v.adicCompletionIntegers K, (⟨y,h⟩ : v.adicCompletionIntegers K) ∈
      Ideal.map (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
        (differentIdeal ℤ (𝓞 K)) := by
  let g := algebraMap K (v.adicCompletion K)
  let f := algebraMap (𝓞 K) (v.adicCompletionIntegers K)
  let D := differentIdeal ℤ (𝓞 K)
  let C := FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)
  have hC : C ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  have hd : (D : FractionalIdeal (𝓞 K)⁰ K) = C⁻¹ := coeIdeal_differentIdeal ℤ ℚ K (𝓞 K)
  have h1 : (1 : K) ∈ (D : FractionalIdeal (𝓞 K)⁰ K) * C := by
    rw [hd, inv_mul_cancel₀ hC]
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨1, map_one _⟩
  have hm (x : K) (hx : x ∈ (D : FractionalIdeal (𝓞 K)⁰ K) * C) :
      ∃ z ∈ Ideal.map f D, (z : v.adicCompletion K) = y * g x := by
    refine FractionalIdeal.mul_induction_on hx ?_ ?_
    · intro d hd a ha
      obtain ⟨b,hb,rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hd
      let u : v.adicCompletionIntegers K := ⟨y * g a, hy _ (hdual a ha)⟩
      refine ⟨u * f b, Ideal.mul_mem_left _ u (Ideal.mem_map_of_mem f hb), ?_⟩
      change y * g a * g (algebraMap (𝓞 K) K b) = _
      rw [map_mul g, mul_assoc, mul_comm (g a)]
    · rintro a b ⟨s,hs,es⟩ ⟨t,ht,et⟩
      refine ⟨s + t, add_mem hs ht, ?_⟩
      change (s : v.adicCompletion K) + (t : v.adicCompletion K) = _
      rw [es, et, map_add, mul_add]
  obtain ⟨z,hz,he⟩ := hm 1 h1
  rw [map_one, mul_one] at he
  subst y
  exact ⟨z.property,hz⟩

theorem layer_different_eq (v : HeightOneSpectrum (𝓞 K))
    (hdual : ∀ a ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K),
      algebraMap K (v.adicCompletion K) a ∈ layerCodifferent v) :
    Ideal.map (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
      (differentIdeal ℤ (𝓞 K)) = layerDifferentIdeal v := by
  refine le_antisymm (layer_different_extension v) ?_
  intro y hy
  exact (layer_different_reverse v hdual y hy).choose_spec

/-- Completion comparison at one prime, as an equality of ideals. -/
theorem layer_different_completion (v : HeightOneSpectrum (𝓞 K)) :
    Ideal.map (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
      (differentIdeal ℤ (𝓞 K)) = layerDifferentIdeal v :=
  layer_different_eq v (layer_dual_local v)

/-- The entire multiplier inverse is integral. Passing to an ideal
of the local integer ring discards no elements. -/
theorem layer_different_set (v : HeightOneSpectrum (𝓞 K)) (y : v.adicCompletion K) :
    y ∈ layerDifferent v ↔ ∃ h : y ∈ v.adicCompletionIntegers K,
      (⟨y,h⟩ : v.adicCompletionIntegers K) ∈ Ideal.map
        (algebraMap (𝓞 K) (v.adicCompletionIntegers K)) (differentIdeal ℤ (𝓞 K)) := by
  refine ⟨layer_different_reverse v (layer_dual_local v) y, ?_⟩
  rintro ⟨h,hy⟩
  rw [layer_different_completion] at hy
  exact hy

end
end Manin
