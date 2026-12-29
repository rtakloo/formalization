import HilbertPacketVector
import HilbertPacketTruncate
import HilbertRealPairing

/-! §24. Restricted tensor data as in Knightly–Li §3.3 (7)–(8).
Only the finitely many listed local vectors vary. Other factors
remain at their unit references. No integrated action or formula
for the global matrix coefficients is part of this data. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel projMeas projBorel
variable {F ι : Type} [Field F] [NumberField F]

structure GoodVector (w : FinitePlace F) (x : ℝ) (r : ℕ) where
  X : Type
  [grp : NormedAddCommGroup X]
  [ip : InnerProductSpace ℂ X]
  [cp : CompleteSpace X]
  ρ : LocalPGL (fieldAt w) → X ≃ₗᵢ[ℂ] X
  rep : ∀ g h a, ρ (g*h) a = ρ g (ρ h a)
  cont : ∀ a, Continuous (fun g => ρ g a)
  v : X
  unit : ‖v‖ = 1
  fixed : ∀ k ∈ integralPGL (fieldAt w), ρ k v = v
  kl : 0 < r → ∃ α β : ℂ, α*β=1 ∧ α+β=(x:ℂ) ∧
    (∫ g in sphericalSet w r, ρ (pglAtHomeo w g) v ∂sphericalHaar w) =
      ((↑((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^((r:ℝ)/2)):ℂ)*satakeSum α β r) • v

structure RealVector (μ : Measure RealPGL) (n : ℕ) where
  X : Type
  [grp : NormedAddCommGroup X]
  [ip : InnerProductSpace ℂ X]
  [cp : CompleteSpace X]
  ρ : RealPGL → X ≃ₗᵢ[ℂ] X
  v : X
  data : LowestInput μ n ρ v

attribute [instance] GoodVector.grp GoodVector.ip GoodVector.cp RealVector.grp RealVector.ip RealVector.cp

def GoodVector.coeff {w : FinitePlace F} {x : ℝ} {r : ℕ} (D : GoodVector w x r)
    (g : ProjectiveAt w) := ⟪D.v,D.ρ (pglAtHomeo w g) D.v⟫_ℂ

theorem GoodVector.spherical {w : FinitePlace F} {x : ℝ} {r : ℕ} (D : GoodVector w x r) :
    PacketSpherical w D.coeff x r := by
  refine PacketSpherical.of_vector w (fun g u => D.ρ (pglAtHomeo w g) u) D.v D.unit
    ((D.cont D.v).comp (pglAtHomeo w).continuous) ?_ x r D.kl
  intro m hm
  apply D.fixed
  change pglAtHomeo w (projAt w m) ∈ (integralPGL (fieldAt w) : Set _)
  rw [← pgl_zero_set,spherical_zero]
  exact ⟨_,⟨m,hm,rfl⟩,rfl⟩

variable {S : Set (Ideal (𝓞 F))} {K : ℝ}
    (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω) (l : Finset ι)

abbrev BadVectors (i : ι) := ∀ w : E, (L w.val w.property).D.X (component w.val w.property i)

structure PacketModel (r : Places S K → ℕ) (x : ι → Places S K → ℝ)
    (ν : InfinitePlace F → Measure RealPGL) (n : InfinitePlace F → ℕ)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  ρ : TraceGroup F → H ≃ₗᵢ[ℂ] H
  rep : ∀ g h a, ρ (g*h) a = ρ g (ρ h a)
  cont : ∀ a, Continuous (fun g => ρ g a)
  good : ∀ i : l, ∀ j : Places S K, GoodVector (goodPlace j) (x i.val j) (r j)
  arch : ∀ _ : l, ∀ j, RealVector (ν j) (n j)
  pure : ∀ i : l, BadVectors E τ L component i.val →
    (∀ j, (good i j).X) → (∀ j, (arch i j).X) → H
  pair : ∀ i u b c v d e, ⟪pure i u b c,pure i v d e⟫_ℂ =
    ((∏ w, ⟪u w,v w⟫_ℂ) * ∏ j, ⟪b j,d j⟫_ℂ) * ∏ j, ⟪c j,e j⟫_ℂ
  orth : ∀ i k, i ≠ k → ∀ u b c v d e, ⟪pure i u b c,pure k v d e⟫_ℂ = 0
  action : ∀ i u b c (g : TraceGroup F),
    ρ (finiteTruncate (packetPlaces E S K) g.1,g.2) (pure i u b c) =
      pure i (fun w => (L w.val w.property).D.ρ (component w.val w.property i.val)
        (originalEquiv w.val (L w.val w.property) (g.1 w.val)) (u w))
        (fun j => (good i j).ρ (g.1 (goodPlace j)) (b j))
        (fun j => (arch i j).ρ (g.2 j) (c j))
  omitted : ∀ i u b c, ∀ k ∈ omittedUnits (packetPlaces E S K),
    ρ (k,1) (pure i u b c) = pure i u b c

end QuadraticTwists.Hilbert.Hecke
