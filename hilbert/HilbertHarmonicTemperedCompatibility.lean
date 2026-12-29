import HilbertHarmonicJointIndex
import HilbertHarmonicConductorTransport
import HilbertHarmonicDeterminantCharacter

/-! §22, lines 5044–5054. Test compatibility on a Hilbert representation
before identifying its class in the local dual. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical InnerProductSpace
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 70000
variable {F : Type} [Field F] [NumberField F]

section External
variable (w : FinitePlace F) (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (A : MixedFamily w L) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- One Fricke eigenvector at the first level admitting a nonzero fixed vector. -/
def harmonicExternalType (R : InvertibleAt w → H → H) (p : LocalLabel) : Prop :=
  harmonicWitness w L A R Set.univ p.1 (labelSign p.2) ∧
    ∀ n z, z ≠ 0 → (∀ m, levelRep w n m → R m z = z) → p.1 ≤ n

theorem harmonic_external_label (R : InvertibleAt w → H → H) (p : LocalLabel)
    (hp : harmonicExternalType w L A R p)
    (i : L.D.Ω) (U : H ≃ₗᵢ[ℂ] L.D.X i)
    (act : ∀ m z, U (R m z) = L.D.ρ i (L.H.e (projAt w m)) (U z)) :
    A.label i = p := by
  have typ : harmonicLocalWitness w L A i 1 p.1 (labelSign p.2) := by
    obtain ⟨x,_,hx,hf,hs⟩ := hp.1
    refine ⟨U x,Set.mem_univ _,fun e => hx (U.injective (e.trans (map_zero U).symm)),?_,?_⟩
    · intro m hm
      simp only [Pi.one_apply,one_smul,← act,hf m hm]
    simp only [Pi.one_apply,one_smul,← act,hs,map_smul]
  obtain ⟨le,sign⟩ := harmonic_witness_bound w L A i _ _ typ
  obtain ⟨z,_,nz,fixed,_⟩ := harmonic_new_witness w L A i
  obtain ⟨x,rfl⟩ := U.surjective z
  have eq : (A.label i).1 = p.1 := le_antisymm le (hp.2 _ x
    (fun e => nz ((congrArg U e).trans (map_zero U))) (fun m hm => U.injective (by
      rw [act]
      simpa only [Pi.one_apply,one_smul] using fixed m hm)))
  refine Prod.ext eq ?_
  have es := Complex.ofReal_injective (sign eq)
  have inj : Function.Injective labelSign := by
    intro a b h
    cases a <;> cases b <;> norm_num [labelSign] at h ⊢
  exact inj es

variable (χ : (fieldAt w)ˣ →* ℂ)

/-- No class in the indexing set is supplied. The twisted action is
evaluated directly on the same Hilbert space using the determinant. -/
def harmonicTemperedPair (p q : LocalLabel) : Prop :=
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X)
    (_ : CompleteSpace X) (_ : Nontrivial X) (S : L.D.G → X ≃ₗᵢ[ℂ] X),
    (∀ g h x, S (g*h) x = S g (S h x)) ∧ (∀ x, Continuous (fun g => S g x)) ∧
    (∀ W : Submodule ℂ X, IsClosed (W : Set X) →
      (∀ g, ∀ z ∈ W, S g z ∈ W) → W ≠ ⊥ → W = ⊤) ∧
    (∀ v, harmonicRegularApprox w L (fun z => ⟪v,S z v⟫_ℂ)) ∧
    harmonicExternalType w L A (fun m z => S (L.H.e (projAt w m)) z) p ∧
    harmonicExternalType w L A
      (fun m z => χ (harmonicUnitDet (detUnit m)) • S (L.H.e (projAt w m)) z) q

theorem harmonic_tempered_pair_labels (sq : ∀ x, χ x ^ 2 = 1)
    (exh : harmonicExhaustiveTemperedDual w L)
    (t : L.D.Ω → L.D.Ω)
    (V : ∀ i, L.D.X i ≃ₗᵢ[ℂ] L.D.X (t i))
    (act : ∀ i g z, L.D.ρ (t i) (originalEquiv w L g) (V i z) =
      harmonicLocalDet χ sq g • V i (L.D.ρ i (originalEquiv w L g) z))
    (p q : LocalLabel) (pair : harmonicTemperedPair w L A χ p q) :
    ∃ i, A.label i = p ∧ A.label (t i) = q := by
  obtain ⟨X,hX,hI,hC,hN,S,mul,cont,irr,weak,orig,tw⟩ := pair
  obtain ⟨i,U,inter⟩ := exh X S mul cont irr weak
  refine ⟨i,harmonic_external_label w L A _ p orig i U (fun m z => inter (L.H.e (projAt w m)) z),
    harmonic_external_label w L A _ q tw (t i) (U.trans (V i)) ?_⟩
  intro m z
  have he : originalEquiv w L (pglAtHomeo w (projAt w m)) = L.H.e (projAt w m) := by
    change L.H.e ((pglAtHomeo w).symm (pglAtHomeo w _)) = _
    rw [Homeomorph.symm_apply_apply]
  have e := act i (pglAtHomeo w (projAt w m)) (U z)
  rw [he] at e
  simp only [LinearIsometryEquiv.trans_apply,map_smul,inter,e]
  rfl

end External

variable (E : Finset (FinitePlace F)) (Y : ∀ w : FinitePlace F, HarmonicKirillovData w)
local notation "M₀" => (fun w => harmonicKirillovPlace w (Y w))
variable (D : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y w))) (t : ∀ w, (harmonicKirillovPlace w (Y w)).D.Ω → (harmonicKirillovPlace w (Y w)).D.Ω)
    (r c : FinitePlace F → ℕ) (γ : FinitePlace F → Bool) (e : FinitePlace F → Option Bool) (d : FinitePlace F → Option ℕ)

theorem harmonic_tempered_compatible (w : FinitePlace F) (hw : w ∈ E)
    (χ : (fieldAt w)ˣ →* ℂ) (sq : ∀ x, χ x ^ 2 = 1) (hc : Continuous χ)
    (sep : ∀ i j, ∀ U : (M₀ w).D.X i ≃ₗᵢ[ℂ] (M₀ w).D.X j,
      (∀ g z, (M₀ w).D.ρ j g (U z) = U ((M₀ w).D.ρ i g z)) → i = j)
    (exh : harmonicExhaustiveTemperedDual w (M₀ w))
    (fell : ∀ i, harmonicFell (M₀ w).D i)
    (irr : ∀ i, harmonicHilbertIrred (M₀ w).D i)
    (V : ∀ i, (M₀ w).D.X i ≃ₗᵢ[ℂ] (M₀ w).D.X (t w i))
    (act : ∀ i g z, (M₀ w).D.ρ (t w i) (originalEquiv w (M₀ w) g) (V i z) =
      harmonicLocalDet χ sq g • V i ((M₀ w).D.ρ i (originalEquiv w (M₀ w) g) z))
    (bls : ∀ i, ((D w).label (t w i)).1 ≤ max ((D w).label i).1 (2*r w))
    (compat : ∃ p q, harmonicTemperedPair w (M₀ w) (D w) χ p q ∧
      p.1 = c w ∧ harmonicPrescribe γ e d w q p) :
    let S := {y | harmonicJointRule E c γ e d w (twistPair (D w).label (t w) y)}
    (∃ i, ((D w).label i).1 = c w ∧
      harmonicPrescribe γ e d w ((D w).label (t w i)) ((D w).label i)) ∧
      S.Nonempty ∧ 0 < (M₀ w).pl.real S := by
  intro S
  have data : harmonicRelativeInput w (M₀ w) (D w) (t w) (r w) := by
    refine ⟨χ,sq,sep,hc,exh,fell,irr,?_,fun i => ⟨V i,act i⟩⟩
    intro i j U hu
    rw [harmonic_twist_separated w (M₀ w) χ sq sep i j (t w i) U (V i) hu (act i)]
    exact bls i
  obtain ⟨eq,pos⟩ := harmonic_joint_compatible E Y D t r c γ e d w hw data
  obtain ⟨p,q,pair,hp,hq⟩ := compat
  obtain ⟨i,hi,ht⟩ := harmonic_tempered_pair_labels w (M₀ w) (D w) χ sq exh (t w) V act p q pair
  subst p q
  have mem := eq.mp ⟨i,hp,hq⟩
  exact ⟨⟨i,hp,hq⟩,mem,pos mem⟩

end QuadraticTwists.Hilbert.Hecke

