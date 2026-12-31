import Manin.PadicFiber
import Manin.PadicCompact
import Manin.ModelHomeo
import Manin.LocalTopology
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-! Lemma 6.3. Over the split local field the proper fiber admits
the exact translated polynomial coordinates of the numerator lemmas. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial Set Topology

theorem padic_open_integer (p : ℕ) [Fact p.Prime] :
    IsOpenEmbedding (algebraMap ℤ_[p] ℚ_[p]) := by
  have ho : IsOpen {x : ℚ_[p] | ‖x‖ ≤ 1} := by
    simpa only [Metric.closedBall,dist_zero_right] using
      (IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) (one_ne_zero : (1 : ℝ) ≠ 0))
  exact ho.isOpenEmbedding_subtypeVal

theorem padic_model_residue (p : ℕ) [Fact p.Prime] (a : ResidueField ℤ_[p]) :
    IsOpen (algebraMap ℤ_[p] ℚ_[p] '' {x | residue ℤ_[p] x = a}) := by
  haveI : Finite (ResidueField ℤ_[p]) := Finite.of_injective _ (PadicInt.residueField (p := p)).injective
  have hk (x : ℤ_[p]) : residue ℤ_[p] x = 0 ↔ (p : ℤ_[p]) ∣ x := by
    rw [← RingHom.mem_ker,ker_residue,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]
  exact (padic_open_integer p).isOpenMap _ (local_fiber_isClopen residue_surjective hk a).2

variable {p d : ℕ} [Fact p.Prime] {A : Type} [CommRing A]
    [Algebra ℤ_[p] A] [Algebra.FiniteType ℤ_[p] A]
    [Algebra (PadicChartRing p d) A] [Algebra.FormallyEtale (PadicChartRing p d) A]
    {X : Scheme.{0}} {s : X ⟶ Spec (.of ℤ_[p])} [IsProper s]
    [TopologicalSpace (ScalarPoint s (algebraMap ℤ_[p] ℚ_[p]))]
    [T2Space (ScalarPoint s (algebraMap ℤ_[p] ℚ_[p]))]

set_option maxHeartbeats 1200000 in
theorem padic_model_fiber (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ s = Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] A)))
    (hb : algebraMap ℤ_[p] A = (algebraMap (PadicChartRing p d) A).comp C)
    (hmap : IsOpenEmbedding (affineGenericMap (K := ℚ_[p]) j hj))
    (g : A →+* ℤ_[p] ⧸ maximalIdeal ℤ_[p]) (hg : ∀ a, g (algebraMap ℤ_[p] A a) = residue ℤ_[p] a)
    (h₀ : g (algebraMap (PadicChartRing p d) A (MvPolynomial.X none)) = 0) :
    IsClopen (genericFiber ℚ_[p] s (Spec.map (CommRingCat.ofHom g) ≫ j)) ∧
    ∃ (b : Fin (d - 1) → ℤ_[p])
      (L : ↥((univ : Set (PadicTangents p d)) ×ˢ {x : ℤ_[p] | PadicInt.toZMod x = 0}) ≃ₜ
        EtalePoint (Option (Fin (d - 1))) g)
      (E : ↥((univ : Set (PadicTangents p d)) ×ˢ {x : ℤ_[p] | PadicInt.toZMod x = 0}) ≃ₜ
        ↥(genericFiber ℚ_[p] s (Spec.map (CommRingCat.ofHom g) ≫ j))),
      (∀ P : PadicChartRing p d, g (algebraMap (PadicChartRing p d) A P) =
        Ideal.Quotient.mk (maximalIdeal ℤ_[p]) (eval (fun i : Option (Fin (d - 1)) => i.elim 0 b) P)) ∧
      (∀ q P, (L q).hom (algebraMap (PadicChartRing p d) A P) = padicTranslatedEval P b q.val.1 q.val.2) ∧
      ∀ q, (E q).val.val = Spec.map (CommRingCat.ofHom
        ((algebraMap ℤ_[p] ℚ_[p]).comp (L q).hom)) ≫ j := by
  obtain ⟨b,L,hb',hL⟩ := padic_etale_fiber (d := d) g (fun r => by rw [hb] at hg; exact hg r) h₀
  haveI := padic_zero_fiber_compact p
  have hZ : IsCompact {x : ℤ_[p] | PadicInt.toZMod x = 0} := isCompact_iff_compactSpace.mpr
    (padic_zero_fiber_compact p)
  haveI : CompactSpace ↥((univ : Set (PadicTangents p d)) ×ˢ {x : ℤ_[p] | PadicInt.toZMod x = 0}) :=
    isCompact_iff_compactSpace.mp (isCompact_univ.prod hZ)
  haveI := L.compactSpace
  obtain ⟨J,hJ⟩ := generic_fiber_homeo j hj g hb (padic_open_integer p).continuous hmap.continuous
  have ho := generic_fiber_open j hj g hg (padic_model_residue p) hmap.isOpenMap
  exact ⟨⟨(isCompact_iff_compactSpace.mpr J.compactSpace).isClosed,ho⟩,
    b,L,L.trans J,hb',hL,fun q => hJ (L q)⟩

end Manin
