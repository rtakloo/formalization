import HilbertResidueCover

/-! §25. Absolute orbital bound from the matrix support. The only
measure normalization required is the mass of the integral plane. -/
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
variable {K O R : Type*} [Field K] [CommRing O] [CommRing R] [Fintype R]
  [MeasurableSpace K] [MeasurableAdd (K × K)] {μ : Measure (K × K)} [μ.IsAddLeftInvariant]

omit [CommRing R] [Fintype R] in
theorem tile_mass (ι : O →+* K) (d : O) (lift : R → O)
    (hm : MeasurableSet (plane ι)) (p : R × R) :
    MeasurableSet (tile ι d lift p) ∧ μ (tile ι d lift p) = μ (plane ι) := by
  let w : K × K := (-(ι (lift p.1)/ι d), -(ι (lift p.2)/ι d))
  have h : tile ι d lift p = (fun z => w + z) ⁻¹' plane ι := by
    ext z
    simp only [tile,Set.mem_setOf_eq,Set.mem_preimage,sub_eq_add_neg,w,Prod.mk_add_mk]
    change _ ↔ (_,_) ∈ plane ι
    simp [add_comm]
  rw [h]
  have ht := measurePreserving_add_left μ w
  exact ⟨hm.preimage ht.measurable,ht.measure_preimage hm.nullMeasurableSet⟩

theorem local_ww_integral (ι : O →+* K) (hi : Function.Injective ι)
    (π : O →+* R) (lift : R → O) (hl : ∀ a, π (lift a) = a)
    (d c : O) (hd : ι d ≠ 0) (ker : ∀ a, π a = 0 ↔ d ∣ a)
    (b : K) (hc : ι c = ι d ^ 2 * b)
    (u : R) (r j q : ℕ) (hq : 1 < q) (card : Fintype.card R = q^j)
    (ord : R → ℕ) (val : ∀ x, x ∣ π c → ord x ≤ min r j)
    (gen : ∀ x, Associated x (u ^ ord x))
    (hm : MeasurableSet (plane ι)) (hv : μ (plane ι) ≤ 1)
    (f : K × K → ℂ) (hf : AEStronglyMeasurable f μ) (hb : ∀ z, ‖f z‖ ≤ 1)
    (hs : ∀ z, f z ≠ 0 → ∀ i l, ∃ a, ι a = ι d * cell z.1 z.2 b i l) :
    Integrable f μ ∧ (q:ℝ)^(-(r:ℝ)/2) * (∫ z, ‖f z‖ ∂μ) ≤
      ((r:ℝ)+1)*(q:ℝ)^((j:ℝ)-r/2) := by
  have h := tile_mass (μ := μ) ι d lift hm
  exact finite_orbital u (π c) r j q hq card ord val gen (tile ι d lift)
    (fun p => (h p).1) (fun p => (h p).2.trans_le hv) f hf hb
    (fun z hz => residue_cover ι hi π lift hl d c hd ker z.1 z.2 b hc (hs z hz))

end QuadraticTwists.Hilbert.Hecke
