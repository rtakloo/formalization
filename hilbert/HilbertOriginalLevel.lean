import HilbertShellInvariant
import HilbertOriginalHaar
import HilbertPlaceLevel
import HilbertLocalTestLemma

/-! §24, v1 lines 5504–5515. Transport the level of the original
exceptional test before conjugation by the different. The support
bound applies to the entire local spectral family. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
  {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
  {label : L.D.Ω → LocalLabel} {x : L.D.Ω → ℝ}
  (A : LocalFamily w L.D L.ψ L.P L.h L.H label x)

def originalLevel (R : ℕ) : Subgroup (LocalPGL (fieldAt w)) :=
  (A.levels R).comap (originalEquiv w L).toMulEquiv.toMonoidHom

theorem originalLevel_iff (R : ℕ) (g : LocalPGL (fieldAt w)) :
    g ∈ originalLevel w L A R ↔ ∃ m, levelRep w R m ∧ pglAtHomeo w (projAt w m) = g := by
  change originalEquiv w L g ∈ A.levels R ↔ _
  rw [A.member]
  constructor
  · rintro ⟨m,hm,he⟩
    have h : projAt w m = (pglAtHomeo w).symm g := L.H.e.injective he
    exact ⟨m,hm,by rw [h, Homeomorph.apply_symm_apply]⟩
  rintro ⟨m,hm,rfl⟩
  refine ⟨m,hm,?_⟩
  change L.H.e (projAt w m) = L.H.e ((pglAtHomeo w).symm (pglAtHomeo w (projAt w m)))
  rw [Homeomorph.symm_apply_apply]

theorem originalLevel_open (R : ℕ) : IsOpen (originalLevel w L A R : Set (LocalPGL (fieldAt w))) :=
  (A.opn R).preimage (originalEquiv w L).continuous

theorem originalLevel_compact (R : ℕ) : IsCompact (originalLevel w L A R : Set (LocalPGL (fieldAt w))) :=
  (originalEquiv w L).toHomeomorph.isCompact_preimage.mpr (A.compact R)

theorem originalLevel_zero : originalLevel w L A 0 = integralPGL (fieldAt w) :=
  SetLike.coe_injective (original_level w L A)

theorem original_invariant (R : ℕ) (hR : 2 ≤ R)
    (hs : ∀ σ, L.B.A σ ≠ 0 → (label σ).1 ≤ R) :
    PGLBiInvariant (originalLevel w L A R) (originalAt w L ∘ (pglAtHomeo w).symm) := by
  have hf := family_level w L.D L.ψ L.P L.h L.H label x A L.pl L.hp L.B R hR hs
  intro a ha b hb g
  change L.B.f (originalEquiv w L (a*g*b)) = L.B.f (originalEquiv w L g)
  rw [map_mul,map_mul]
  exact hf _ ha _ hb _

theorem original_level_test (twist : L.D.Ω → L.D.Ω) {r c : ℕ} {J : JointLabel → Prop} {δ : ℝ}
    (ht : localTestConclusion L.D label L.h twist r c J δ) :
    let R := max 2 (c+2*r)
    ∃ B : SpectralTest L.D L.h,
      PGLBiInvariant (originalLevel w L A R)
        (originalAt w (replaceTest w L B) ∘ (pglAtHomeo w).symm) ∧
      (∀ σ, B.A σ ≠ 0 → (label σ).1 ≤ R) ∧
      ∀ σ, 0 ≤ B.A σ ∧ B.A σ ≤ 1 ∧
        |B.A σ - (if J (twistPair label twist σ) then 1 else 0)| < δ ∧
        (B.A σ ≠ 0 → twistPair label twist σ ∈ jointLabels R) := by
  intro R
  obtain ⟨B,hB⟩ := extract_spectral_test L.D label L.h twist ht
  have hs : ∀ σ, B.A σ ≠ 0 → (label σ).1 ≤ R :=
    fun σ hn => mem_labels.mp (Finset.mem_product.mp ((hB σ).2.2.2 hn)).1
  exact ⟨B,original_invariant w (replaceTest w L B) A R (le_max_left _ _) hs,hs,hB⟩

theorem original_level_exact (hψ : BallConductor (F:=F) w L.ψ 0) (r : ℕ) (hr : 1 ≤ r) :
    ∃ B : SpectralTest L.D L.h,
      PGLBiInvariant (originalLevel w L A (max 2 r))
        (originalAt w (replaceTest w L B) ∘ (pglAtHomeo w).symm) ∧
      (∀ σ, B.A σ ≠ 0 → (label σ).1 ≤ r) ∧
      ∀ σ, B.A σ = if (label σ).1 ≤ r then 1 else 0 := by
  obtain ⟨f,hf,he⟩ := family_exact w L.D L.ψ L.P L.h L.H label x A hψ r hr
  let B : SpectralTest L.D L.h :=
    ⟨f,hf,fun σ => if (label σ).1 ≤ r then 1 else 0,by
      intro σ v
      rw [he]
      by_cases h : (label σ).1 ≤ r <;> simp [h]⟩
  have hs : ∀ σ, B.A σ ≠ 0 → (label σ).1 ≤ r := by
    intro σ hn
    exact of_not_not (fun hnle => hn (if_neg hnle))
  exact ⟨B,original_invariant w (replaceTest w L B) A _ (le_max_left _ _)
    (fun σ hn => (hs σ hn).trans (le_max_right _ _)),hs,fun _ => rfl⟩

end QuadraticTwists.Hilbert.Hecke
