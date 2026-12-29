import HilbertTwistOperators

/-! §23. Corbett, An explicit conductor formula for GL_n × GL_1,
arXiv:1706.04988v3, Corollary 2.9 (10), specialized to n=2,
is the relative upper bound. Applying it on both members of the
quadratic-twist pair gives a common finite selection. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset
open scoped Classical

variable {Ω : Type} (label : Ω → LocalLabel) (twist : Ω → Ω)

def twistPair (σ : Ω) : JointLabel := (label σ,label (twist σ))

def conductorSelection (r c : ℕ) (P : JointLabel → Prop) :=
  (jointLabels (max 2 (c+2*r))).filter P

theorem conductor_pair {r : ℕ} (inv : Function.Involutive twist)
    (corbett : ∀ σ, ∃ s : ℕ, (label (twist σ)).1 ≤ (label σ).1 + r*(2-s)) (σ : Ω) :
    (label (twist σ)).1 ≤ (label σ).1 + 2*r ∧ (label σ).1 ≤ (label (twist σ)).1 + 2*r := by
  have h (π : Ω) : (label (twist π)).1 ≤ (label π).1 + 2*r := by
    obtain ⟨s,hs⟩ := corbett π
    rw [mul_comm 2]
    exact hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left r (Nat.sub_le 2 s)) _)
  exact ⟨h σ,by simpa [inv σ] using h (twist σ)⟩

theorem conductor_selection {r : ℕ} (inv : Function.Involutive twist)
    (corbett : ∀ σ, ∃ s : ℕ, (label (twist σ)).1 ≤ (label σ).1 + r*(2-s))
    (c : ℕ) (P : JointLabel → Prop) (fixed : ∀ p, P p → p.1.1 = c ∨ p.2.1 = c) (σ : Ω) :
    twistPair label twist σ ∈ conductorSelection r c P ↔ P (twistPair label twist σ) := by
  rw [conductorSelection,mem_filter,and_iff_right_iff_imp]
  intro hp
  have hf := fixed _ hp
  have hh := conductor_pair label twist inv corbett σ
  rw [jointLabels,mem_product,mem_labels,mem_labels]
  unfold twistPair at *
  dsimp only at *
  omega

theorem unramified_twist (inv : Function.Involutive twist)
    (corbett : ∀ σ, (label (twist σ)).1 ≤ (label σ).1) (σ : Ω) :
    (label (twist σ)).1 = (label σ).1 :=
  le_antisymm (corbett σ) (by simpa [inv σ] using corbett (twist σ))

/-- Booker–Lee–Strömbergsson, arXiv:1803.06016v2, Lemma 1.4 (1.1)
with trivial central character gives c′ ≤ max(c, 2r). This stronger
bound also supplies the conductor input in the preceding form with
the witness s = 0. -/
theorem conductor_witness {r : ℕ}
    (bls : ∀ σ, (label (twist σ)).1 ≤ max (label σ).1 (2*r)) (σ : Ω) :
    ∃ s : ℕ, (label (twist σ)).1 ≤ (label σ).1 + r*(2-s) := by
  refine ⟨0,?_⟩
  have h := bls σ
  omega

theorem conductor_selection_bls {r : ℕ} (inv : Function.Involutive twist)
    (bls : ∀ σ, (label (twist σ)).1 ≤ max (label σ).1 (2*r))
    (c : ℕ) (P : JointLabel → Prop) (fixed : ∀ p, P p → p.1.1 = c ∨ p.2.1 = c) (σ : Ω) :
    twistPair label twist σ ∈ conductorSelection r c P ↔ P (twistPair label twist σ) :=
  conductor_selection label twist inv (conductor_witness label twist bls) c P fixed σ

/-- The sharper bound is symmetric for quadratic twists. In particular
the conductor is unchanged whenever c > 2r. -/
theorem conductor_pair_bls {r : ℕ} (inv : Function.Involutive twist)
    (bls : ∀ σ, (label (twist σ)).1 ≤ max (label σ).1 (2*r)) (σ : Ω) :
    max (label (twist σ)).1 (2*r) = max (label σ).1 (2*r) ∧
      (2*r < (label σ).1 → (label (twist σ)).1 = (label σ).1) := by
  have h := bls σ
  have h' := bls (twist σ)
  rw [inv σ] at h'
  omega

end QuadraticTwists.Hilbert.Hecke
