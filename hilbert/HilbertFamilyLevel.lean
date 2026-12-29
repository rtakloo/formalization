import HilbertConductorMeasure

/-! §24, lines 5505–5515. The shell vector is fixed at every
level R ≥ max(2,c), independently of the multiplier. Inversion then
gives pointwise bi-invariance on the whole group. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
attribute [local instance] localMeas localBorel localProper hHaar
variable (D : TestDual) (ψ : fieldAt w → ℂ) (P : KirillovAction w D ψ)
  (h : ∀ σ, D.X σ) (H : AmbientModel w D ψ P h)
  (label : D.Ω → LocalLabel) (x : D.Ω → ℝ) (L : LocalFamily w D ψ P h H label x)
local notation "M" => ambientKirillov w D ψ P h H
local notation "R₀" => ambientRealization w D ψ P h H

def biLevel (D : TestDual) (U : Subgroup D.G) (f : D.G → ℂ) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ g, f (a*g*b) = f g

theorem family_shell_fixed (R : ℕ) (hR : 2 ≤ R) (σ : D.Ω) (hc : (label σ).1 ≤ R) :
    h σ ∈ invariantSpace D (L.levels R) σ := by
  intro g hg
  obtain ⟨m,hm,rfl⟩ := (L.member R g).mp hg
  exact table_fixed w M R₀ σ (L.table σ) hc hR m hm

variable [MeasurableSpace D.Ω] (pl : Measure D.Ω) (hp : PlancherelLaw D pl)
include hp

theorem family_level (B : SpectralTest D h) (R : ℕ) (hR : 2 ≤ R)
    (hs : ∀ σ, B.A σ ≠ 0 → (label σ).1 ≤ R) : biLevel D (L.levels R) B.f := by
  let Q := spectralModel D h pl H.unit hp B
  have hu : localUnitary Q := ambient_unitary w D ψ P h H
  apply local_level Q hu (L.levels R)
  intro σ hA
  have hn : B.A σ ≠ 0 := fun e => hA (show (B.A σ:ℂ) = 0 by rw [e,Complex.ofReal_zero])
  exact family_shell_fixed w D ψ P h H label x L R hR σ (hs σ hn)

theorem level_test (twist : D.Ω → D.Ω) {r c : ℕ} {J : JointLabel → Prop} {δ : ℝ}
    (ht : localTestConclusion D label h twist r c J δ) :
    let R := max 2 (c+2*r)
    ∃ B : SpectralTest D h, biLevel D (L.levels R) B.f ∧
      ∀ σ, 0 ≤ B.A σ ∧ B.A σ ≤ 1 ∧
        |B.A σ - (if J (twistPair label twist σ) then 1 else 0)| < δ ∧
        (B.A σ ≠ 0 → twistPair label twist σ ∈ jointLabels R) := by
  intro R
  obtain ⟨B,hB⟩ := extract_spectral_test D label h twist ht
  refine ⟨B,family_level w D ψ P h H label x L pl hp B R (le_max_left _ _) ?_,hB⟩
  intro σ hn
  exact mem_labels.mp (Finset.mem_product.mp ((hB σ).2.2.2 hn)).1

end QuadraticTwists.Hilbert.Hecke
