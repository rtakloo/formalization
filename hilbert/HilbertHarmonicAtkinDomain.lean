import HilbertHarmonicGammaDomain
import HilbertHarmonicAtkinFinite

/-! §22, 5092. Transport of the higher level domain under a normalizer. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Set Filter Function
open scoped Pointwise Classical
attribute [local instance] harmonicGammaMeas harmonic_gamma_countable harmonic_gamma_singleton
  harmonic_gamma_action
set_option maxHeartbeats 3000000

theorem harmonic_normalizer_domain {X : Type} [MeasurableSpace X]
    (Γ : Subgroup (Equiv.Perm X)) (μ : Measure X)
    (S : Set X) (hs : IsFundamentalDomain Γ S μ)
    (W : Equiv.Perm X) (fw : Measurable W) (bw : Measurable ⇑(W⁻¹))
    (pres : μ.map W = μ) (norm : ∀ g : Equiv.Perm X, g ∈ Γ ↔ W*g*W⁻¹ ∈ Γ) :
    IsFundamentalDomain Γ (W '' S) μ ∧ (μ.restrict S).map W = μ.restrict (W '' S) := by
  let e : X ≃ᵐ X := ⟨W,fw,bw⟩
  have rev : MeasurePreserving W.symm μ μ := by
    refine ⟨bw,?_⟩
    calc
      μ.map W.symm = (μ.map W).map W.symm := by rw [pres]
      _ = μ := by rw [Measure.map_map (show Measurable W.symm from bw) fw,W.symm_comp_self,Measure.map_id]
  let conj : Γ → Γ := fun g => ⟨_,(norm g.val).mp g.property⟩
  have bij : Bijective conj := by
    constructor
    · intro g h he
      exact Subtype.ext (mul_left_cancel (mul_right_cancel
        (show W*g.val*W⁻¹ = W*h.val*W⁻¹ from congrArg Subtype.val he)))
    intro h
    have eq : W*(W⁻¹*h.val*W)*W⁻¹ = h.val := by group
    exact ⟨⟨_,(norm _).mpr (eq.symm ▸ h.property : W*(W⁻¹*h.val*W)*W⁻¹ ∈ Γ)⟩,Subtype.ext eq⟩
  let C := Equiv.ofBijective conj bij
  constructor
  · apply hs.image_of_equiv W rev.quasiMeasurePreserving C.symm
    intro g z
    obtain ⟨h,rfl⟩ := C.surjective g
    rw [C.symm_apply_apply]
    change W (h.val z) = W (h.val ((W⁻¹) (W z)))
    rw [Equiv.Perm.inv_apply_self]
  have eq := e.restrict_map μ (W '' S)
  change (μ.map W).restrict (W '' S) = (μ.restrict (W ⁻¹' (W '' S))).map W at eq
  rwa [pres,Set.preimage_image_eq _ W.injective,eq_comm] at eq

theorem harmonic_atkin_tiling (p m : ℕ) (hp : p.Prime)
    (b d : ℤ) (bez : (p:ℤ)*d-(m:ℤ)*b = 1)
    (μ : Measure ℂ) [SMulInvariantMeasure (harmonicGamma m) ℂ μ]
    (pos : ∀ᵐ z ∂μ, 0 < z.im) (s : Set ℂ)
    (hs : IsFundamentalDomain (harmonicGamma m) s μ)
    (W : Equiv.Perm ℂ) (fw : Measurable W) (bw : Measurable ⇑(W⁻¹))
    (act : ∀ z : ℂ, W z = if 0 < z.im then harmonicAtkinPoint p m b d z else z)
    (norm : ∀ g : Equiv.Perm ℂ, g ∈ harmonicGamma (p*m) ↔ W*g*W⁻¹ ∈ harmonicGamma (p*m))
    (pres : μ.map (harmonicAtkinPoint p m b d) = μ) :
    harmonicPrimeTiling (harmonicGamma (p*m)) μ p m := by
  let S := ⋃ i, harmonicGammaMap (harmonicTraceRep p m b d i) '' s
  obtain ⟨dom,low,high,sum⟩ := harmonic_gamma_domain p m hp b d bez μ pos s hs
  have agree (ν : Measure ℂ) (h : ∀ᵐ z ∂ν, 0 < z.im) :
      ν.map W = ν.map (harmonicAtkinPoint p m b d) := by
    apply Measure.map_congr
    filter_upwards [h] with z hz
    rw [act,if_pos hz]
  obtain ⟨target,transport⟩ := harmonic_normalizer_domain (harmonicGamma (p*m)) μ S dom W
    fw bw ((agree μ pos).trans pres) norm
  exact ⟨b,d,S,W '' S,μ.restrict s,bez,dom,target,low,high,sum,
    (agree _ high).symm.trans transport⟩

theorem harmonic_squarefree_tiling (N : ℕ) (hN : Squarefree N)
    (μ : Measure ℂ) [∀ m, SMulInvariantMeasure (harmonicGamma m) ℂ μ]
    (pos : ∀ᵐ z ∂μ, 0 < z.im)
    (domains : ∀ m, m ∣ N → ∃ s, IsFundamentalDomain (harmonicGamma m) s μ)
    (normal : ∀ p m : ℕ, p.Prime → p*m = N → ∀ b d : ℤ, (p:ℤ)*d-(m:ℤ)*b = 1 →
      ∃ W : Equiv.Perm ℂ, Measurable W ∧ Measurable ⇑(W⁻¹) ∧
        (∀ z : ℂ, W z = if 0 < z.im then harmonicAtkinPoint p m b d z else z) ∧
        ∀ g : Equiv.Perm ℂ, g ∈ harmonicGamma (p*m) ↔ W*g*W⁻¹ ∈ harmonicGamma (p*m))
    (pres : ∀ p m : ℕ, p.Prime → p*m = N → ∀ b d : ℤ, (p:ℤ)*d-(m:ℤ)*b = 1 →
      μ.map (harmonicAtkinPoint p m b d) = μ) :
    ∀ p : ℕ, p.Prime → p ∣ N → harmonicPrimeTiling (harmonicGamma N) μ p (N/p) := by
  intro p hp dv
  obtain ⟨b,d,bez,_⟩ := harmonic_atkin_matrix N p hN hp dv
  have eq := Nat.mul_div_cancel' dv
  obtain ⟨s,hs⟩ := domains (N/p) (Nat.div_dvd_of_dvd dv)
  obtain ⟨W,fw,bw,act,norm⟩ := normal p _ hp eq b d bez
  have tile := harmonic_atkin_tiling p (N/p) hp b d bez μ pos s hs W fw bw act norm
    (pres p _ hp eq b d bez)
  rwa [eq] at tile

end QuadraticTwists.Hilbert.Hecke
