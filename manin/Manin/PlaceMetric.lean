import Manin.PlaceDiskEquiv
import Manin.LocalDiskTransport

/-! Lemma 6.2. The affine disk determines the parametrization before
the measure comparison. The latter is expressed on the actual disk. -/
namespace Manin
open IsDedekindDomain IsLocalRing MvPolynomial MeasureTheory
open scoped NumberField ENNReal

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {d : ℕ} {A : Type} [CommRing A]
    [Algebra (LocalPolynomial (v.adicCompletionIntegers K) d) A]
    [Algebra.FormallyEtale (LocalPolynomial (v.adicCompletionIntegers K) d) A]
    [MeasurableSpace (v.adicCompletionIntegers K)] [BorelSpace (v.adicCompletionIntegers K)]
    {Y Z J B : Type*} [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]
    {z : Y → Z} {a : Z → J} {w : Z → B} {e : J → B} {i : J}

set_option maxHeartbeats 1200000 in
theorem place_metric_disk (g : A →+* (v.adicCompletionIntegers K) ⧸ maximalIdeal (v.adicCompletionIntegers K))
    (hg : ∀ r : v.adicCompletionIntegers K,
      g (algebraMap (LocalPolynomial (v.adicCompletionIntegers K) d) A (C r)) =
        residue (v.adicCompletionIntegers K) r)
    (h₀ : g (algebraMap (LocalPolynomial (v.adicCompletionIntegers K) d) A (X none)) = 0)
    (j : EtalePoint (Option (Fin (d - 1))) g ≃ₜ ↥{x | a (z x) = i})
    (hV : MeasurableSet {x | a (z x) = i})
    (h₂ : ∀ t, w (z (j t)) = e i ↔
      Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers K) ^ 2)
        (t.hom (algebraMap (LocalPolynomial (v.adicCompletionIntegers K) d) A (X none))) = 0) :
    ∃ (b : Fin (d - 1) → v.adicCompletionIntegers K)
      (E : ↥(localDiskDomain (residue (v.adicCompletionIntegers K)) d) ≃ₜ
        EtalePoint (Option (Fin (d - 1))) g),
      (∀ q, (E q).hom (algebraMap (LocalPolynomial (v.adicCompletionIntegers K) d) A (X none)) = q.val.2) ∧
      (∀ q k,
        (E q).hom (algebraMap (LocalPolynomial (v.adicCompletionIntegers K) d) A (X (some k))) = b k + q.val.1 k) ∧
      ∀ (σ : Measure (v.adicCompletionIntegers K)) (μ : Measure Y) (π : v.adicCompletionIntegers K) (u : A),
        RingHom.ker (residue (v.adicCompletionIntegers K)) = Ideal.span {π} → g u ≠ 0 →
        (((localDiskProduct σ d).comap
          (Subtype.val : ↥(localDiskDomain (residue (v.adicCompletionIntegers K)) d) → _)).withDensity
          (fun q => ENNReal.ofReal ‖((E q).hom u : v.adicCompletion K)‖)).map
            (fun q => (j (E q) : Y)) = μ.restrict {x | a (z x) = i} →
        LocalModelDisk σ (residue (v.adicCompletionIntegers K)) π d μ z a w e i := by
  obtain ⟨b,E,hN,hT⟩ := place_disk_equiv v g hg h₀
  refine ⟨b,E,hN,hT,?_⟩
  intro σ μ π u hk hu hlaw
  letI := placeResidueFintype v
  haveI := place_integer_compact v
  have he (x : v.adicCompletionIntegers K) : residue (v.adicCompletionIntegers K) x = 0 ↔ π ∣ x := by
    rw [← RingHom.mem_ker,hk,Ideal.mem_span_singleton]
  refine local_model_disk_of_equiv (local_fiber_isClopen residue_surjective he 0).2.measurableSet
    hV (E.trans j) ?_ ?_ hlaw
  · intro q
    rw [Homeomorph.trans_apply,h₂,hN,Ideal.Quotient.eq_zero_iff_mem]
    rw [ker_residue] at hk
    rw [← Ideal.mem_span_singleton,← Ideal.span_singleton_pow,← hk]
  · intro q
    rw [place_etale_frame v (E q) hu,ENNReal.ofReal_one]

end Manin
