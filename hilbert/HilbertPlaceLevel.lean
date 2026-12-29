import HilbertFamilyLevel
import HilbertTracePlace

/-! §24. For A = a(Δ), the conjugated test is g ↦ f(A⁻¹gA).
Its subgroup is A K₀(𝔭ᴿ) A⁻¹. This subgroup contains K₀(𝔭^(R+d))
because |Δ| = qᵈ. The original test itself has level R. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
attribute [local instance] localMeas localBorel localProper hHaar
variable {τ : fieldAt w → ℂ} {d : ℕ} (T : TracePlace w τ d)
local notation "M" => ambientKirillov w T.D T.ψ T.P T.h T.H
local notation "E" => ambientRealization w T.D T.ψ T.P T.h T.H

def deltaGroup : T.D.G := torusAt w M E T.Δ (delta_ne w (placeModel w T))

def deltaTest (g : T.D.G) : ℂ := placeTest w T (T.H.e.symm g)

def deltaLevel (U : Subgroup T.D.G) : Subgroup T.D.G :=
  U.comap (MulAut.conj (deltaGroup w T)⁻¹).toMonoidHom

theorem delta_level_mem (U : Subgroup T.D.G) (g : T.D.G) :
    g ∈ deltaLevel w T U ↔ (deltaGroup w T)⁻¹ * g * deltaGroup w T ∈ U := by
  change ((deltaGroup w T)⁻¹ * g * ((deltaGroup w T)⁻¹)⁻¹ ∈ U) ↔ _
  rw [inv_inv]

theorem delta_conjugate (g : ProjectiveAt w) :
    T.H.e (conjugateAt w T.Δ (delta_ne w (placeModel w T)) g) =
      (deltaGroup w T)⁻¹ * T.H.e g * deltaGroup w T := by
  refine Quotient.inductionOn g ?_
  intro m
  rw [mul_assoc,eq_inv_mul_iff_mul_eq]
  exact (torus_intertwines w M E T.Δ (delta_ne w (placeModel w T)) m).symm

theorem delta_test (g : T.D.G) :
    deltaTest w T g = T.B.f ((deltaGroup w T)⁻¹ * g * deltaGroup w T) := by
  change T.B.f (T.H.e (conjugateAt w T.Δ (delta_ne w (placeModel w T)) (T.H.e.symm g))) = _
  rw [delta_conjugate,T.H.e.apply_symm_apply]

theorem delta_invariant (U : Subgroup T.D.G) (hf : biLevel T.D U T.B.f) :
    biLevel T.D (deltaLevel w T U) (deltaTest w T) := by
  intro a ha b hb g
  rw [delta_test,delta_test]
  rw [delta_level_mem] at ha hb
  let A := deltaGroup w T
  have e : A⁻¹ * (a*g*b) * A = (A⁻¹*a*A)*(A⁻¹*g*A)*(A⁻¹*b*A) := by group
  rw [e]
  exact hf _ ha _ hb _

variable (label : T.D.Ω → LocalLabel) (x : T.D.Ω → ℝ)
  (L : LocalFamily w T.D T.ψ T.P T.h T.H label x)

theorem delta_level_contains (R : ℕ) : L.levels (R+d) ≤ deltaLevel w T (L.levels R) := by
  intro g hg
  rw [delta_level_mem]
  rw [L.member (R+d) g] at hg
  obtain ⟨m,hm,rfl⟩ := hg
  apply (L.member R _).mpr
  refine ⟨conjugateRep w T.Δ (delta_ne w (placeModel w T)) m,
    lowered_level w le_rfl _ _ T.hd m hm,?_⟩
  exact delta_conjugate w T (projAt w m)

theorem place_level (R : ℕ) (hR : 2 ≤ R)
    (hs : ∀ σ, T.B.A σ ≠ 0 → (label σ).1 ≤ R) :
    biLevel T.D (L.levels R) T.B.f ∧
    biLevel T.D (deltaLevel w T (L.levels R)) (deltaTest w T) ∧
    biLevel T.D (L.levels (R+d)) (deltaTest w T) := by
  have hf := family_level w T.D T.ψ T.P T.h T.H label x L T.pl T.hp T.B R hR hs
  have hc := delta_invariant w T (L.levels R) hf
  have hsub := delta_level_contains w T label x L R
  exact ⟨hf,hc,fun a ha b hb => hc a (hsub ha) b (hsub hb)⟩

/-- Reuse the group, measures and models at this place. The initial
test in T places no restriction on the newly chosen common test. -/
def replaceTest (B : SpectralTest T.D T.h) : TracePlace w τ d := {T with B := B}

theorem place_level_test (twist : T.D.Ω → T.D.Ω) {r c : ℕ} {J : JointLabel → Prop} {δ : ℝ}
    (ht : localTestConclusion T.D label T.h twist r c J δ) :
    let R := max 2 (c+2*r)
    ∃ B : SpectralTest T.D T.h,
      biLevel T.D (L.levels R) B.f ∧
      biLevel T.D (deltaLevel w T (L.levels R)) (deltaTest w (replaceTest w T B)) ∧
      biLevel T.D (L.levels (R+d)) (deltaTest w (replaceTest w T B)) ∧
      ∀ σ, 0 ≤ B.A σ ∧ B.A σ ≤ 1 ∧
        |B.A σ - (if J (twistPair label twist σ) then 1 else 0)| < δ ∧
        (B.A σ ≠ 0 → twistPair label twist σ ∈ jointLabels R) := by
  intro R
  obtain ⟨B,hB⟩ := extract_spectral_test T.D label T.h twist ht
  have e := place_level w (replaceTest w T B) label x L R (le_max_left _ _)
    (fun σ hn => mem_labels.mp (Finset.mem_product.mp ((hB σ).2.2.2 hn)).1)
  exact ⟨B,e.1,e.2.1,e.2.2,hB⟩

end QuadraticTwists.Hilbert.Hecke
