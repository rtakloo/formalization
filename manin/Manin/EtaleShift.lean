import Manin.ChartCenter
import Manin.DiskShift
import Manin.PlaceDiskEquiv

/-! Moving a lift of the residue coordinates of an affine chart
leaves its intrinsic product measure unchanged. -/
namespace Manin
open MeasureTheory IsLocalRing MvPolynomial
open scoped ENNReal

variable {O A k X : Type} [CommRing O] [Field k] [CommRing A] {d : ℕ}
    [Algebra (LocalPolynomial O d) A] {I : Ideal O}
    {r : O →+* k} {g : A →+* O ⧸ I}

noncomputable def etaleDiskCoordinates (t : EtalePoint (Option (Fin (d - 1))) g) :
    (Fin (d - 1) → O) × O :=
  (fun k => t.hom (algebraMap (LocalPolynomial O d) A (MvPolynomial.X (some k))),
    t.hom (algebraMap (LocalPolynomial O d) A (MvPolynomial.X none)))

variable [TopologicalSpace O]

theorem etale_disk_coordinates_eq
    (L : ↥(localDiskDomain r d) ≃ₜ EtalePoint (Option (Fin (d - 1))) g)
    (b : Option (Fin (d - 1)) → O)
    (hN : ∀ q, (L q).hom (algebraMap (LocalPolynomial O d) A (MvPolynomial.X none)) = b none + q.val.2)
    (hT : ∀ q k, (L q).hom (algebraMap (LocalPolynomial O d) A (MvPolynomial.X (some k))) =
      b (some k) + q.val.1 k) (q : ↥(localDiskDomain r d)) :
    etaleDiskCoordinates (L q) = ((fun k => b (some k)),b none) + q.val :=
  Prod.ext (funext (hT q)) (hN q)

variable [IsTopologicalRing O] [CompactSpace O] [T2Space O] [SecondCountableTopology O]
    [MeasurableSpace O] [BorelSpace O] [MeasurableSpace X]

theorem etale_chart_center (h₀ : MeasurableSet {x | r x = 0})
    (E L : ↥(localDiskDomain r d) ≃ₜ EtalePoint (Option (Fin (d - 1))) g)
    {a b : (Fin (d - 1) → O) × O}
    (he : ∀ q, etaleDiskCoordinates (E q) = a + q.val)
    (hl : ∀ q, etaleDiskCoordinates (L q) = b + q.val)
    (f : EtalePoint (Option (Fin (d - 1))) g → X)
    (hf : Measurable (fun q => f (L q)))
    {ρ τ : ↥(localDiskDomain r d) → ℝ≥0∞} (hρ : ∀ q, ρ q = 1) (hτ : ∀ q, τ q = 1) :
    ((((localDiskProduct (localIntegerHaar O) d).comap
      (Subtype.val : ↥(localDiskDomain r d) → _)).withDensity ρ).map (fun q => f (E q))) =
    ((((localDiskProduct (localIntegerHaar O) d).comap
      (Subtype.val : ↥(localDiskDomain r d) → _)).withDensity τ).map (fun q => f (L q))) :=
  chart_center_transport etaleDiskCoordinates E L he hl
    (fun T ht => local_disk_shift h₀ T.measurable T.surjective ht) f hf hρ hτ

theorem etale_chart_pushforward (h₀ : MeasurableSet {x | r x = 0})
    (E L : ↥(localDiskDomain r d) ≃ₜ EtalePoint (Option (Fin (d - 1))) g)
    {a b : (Fin (d - 1) → O) × O}
    (he : ∀ q, etaleDiskCoordinates (E q) = a + q.val)
    (hl : ∀ q, etaleDiskCoordinates (L q) = b + q.val)
    (m n : ↥(localDiskDomain r d) → X)
    (hn : Measurable n) (h : ∀ q t, E q = L t → m q = n t)
    {ρ τ : ↥(localDiskDomain r d) → ℝ≥0∞} (hρ : ∀ q, ρ q = 1) (hτ : ∀ q, τ q = 1) :
    (((localDiskProduct (localIntegerHaar O) d).comap
      (Subtype.val : ↥(localDiskDomain r d) → _)).withDensity ρ).map m =
    (((localDiskProduct (localIntegerHaar O) d).comap
      (Subtype.val : ↥(localDiskDomain r d) → _)).withDensity τ).map n := by
  let f := n ∘ L.symm
  have hE : (fun q => f (E q)) = m :=
    funext fun q => (h q (L.symm (E q)) (L.apply_symm_apply (E q)).symm).symm
  have hL : (fun q => f (L q)) = n := by funext q; simp [f]
  have hf : Measurable (fun q => f (L q)) := by rwa [hL]
  have H := etale_chart_center h₀ E L he hl f hf hρ hτ
  rwa [hE,hL] at H

end Manin
