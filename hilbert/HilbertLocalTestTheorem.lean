import HilbertCommonTests

/-! §23, local test lemma. Uniform approximation by one smooth
compact test across the tempered dual. The common basic operators,
twist intertwiner and its multiplier are inputs to this assembly. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Finset
open scoped Classical
variable (D : TestDual) (label : D.Ω → LocalLabel) (x : D.Ω → ℝ) (h : ∀ σ, D.X σ)
  (S : ∀ σ, ShellOperators (h σ) (label σ).1 (x σ:ℂ) (labelSign (label σ).2:ℂ))
  (twist : D.Ω → D.Ω) (V : ∀ σ, D.X σ ≃ₗᵢ[ℂ] D.X (twist σ))
  (M : FamilyOp D)

def localTestConclusion (r c : ℕ) (P : JointLabel → Prop) (δ : ℝ) : Prop :=
  ∃ f : D.G → ℂ, SmoothTest D f ∧ ∃ A : D.Ω → ℝ, ∀ σ,
    0 ≤ A σ ∧ A σ ≤ 1 ∧
    |A σ - (if P (twistPair label twist σ) then 1 else 0)| < δ ∧
    (A σ ≠ 0 → twistPair label twist σ ∈ jointLabels (max 2 (c+2*r))) ∧
    ∀ v, (∫ g, f g • D.ρ σ g v ∂D.μ) =
      (A σ:ℂ) • (inner (𝕜:=ℂ) (h σ) v • h σ)

include S V M x in
theorem local_test (H : CommonTests D label x h S)
    (χ : D.G → ℂ) (hc : IsLocallyConstant χ)
    (hv : ∀ σ g v, D.ρ (twist σ) g (V σ v) = χ g • V σ (D.ρ σ g v))
    (ha : twoSidedAverage D M)
    (hs : ∀ σ, (M σ).IsSymmetric)
    (hm : ∀ σ, M σ ((V σ).symm (h (twist σ))) = h σ)
    {q : ℝ} (hq : 1 < q) (hx : ∀ σ, |x σ| ≤ satakeRadius q)
    (hp : ∀ σ, admissibleLabel (label σ))
    {r : ℕ} (inv : Function.Involutive twist)
    (corbett : ∀ σ, ∃ s : ℕ, (label (twist σ)).1 ≤ (label σ).1 + r*(2-s))
    (c : ℕ) (P : JointLabel → Prop) (fixed : ∀ p, P p → p.1.1 = c ∨ p.2.1 = c)
    {δ : ℝ} (hd : 0 < δ) : localTestConclusion D label h twist r c P δ := by
  obtain ⟨h0,h1⟩ := satake_radius hq
  obtain ⟨m,hm0,hu⟩ := (uniform_joint_weights h0 h1 hd).exists
  let T := conductorSelection r c P
  let p := twistPair label twist
  let A := fun σ => ∑ u ∈ T, jointWeight m (x σ) (x (twist σ)) (p σ) u
  obtain ⟨f,hf,he⟩ := common_joint D label x h S twist V M H χ hc hv ha m hm0 T
  refine ⟨f,hf,A,fun σ => ?_⟩
  have hA := joint_weights m (hx σ) (hx (twist σ)) h1.le (p σ) (hp σ) (hp (twist σ)) T
  have hb := hu T (p σ) (hp σ) (hp (twist σ)) _ _ (hx σ) (hx (twist σ))
  have hiff : p σ ∈ T ↔ P (p σ) := conductor_selection label twist inv corbett c P fixed σ
  simp only [hiff] at hb
  refine ⟨hA.1,hA.2.1,hb,?_,?_⟩
  · intro hn
    by_contra hout
    exact hn (joint_cutoff m ((hx σ).trans h1.le) ((hx (twist σ)).trans h1.le)
      (p σ) _ (by omega : 1 ≤ max 2 (c+2*r)) T (filter_subset _ _) hout)
  intro v
  rw [← he]
  exact joint_transform (p:=p σ) (V σ) (M σ) (S σ) (S (twist σ)) (hs σ) (hm σ) m hm0 T v

end QuadraticTwists.Hilbert.Hecke
