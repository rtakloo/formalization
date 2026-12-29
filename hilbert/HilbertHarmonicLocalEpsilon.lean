import HilbertHarmonicTemperedCompatibility
import HilbertHarmonicTotallyRealFamily

/-! §22, lines 5044–5054. Test prescribed conductors and local epsilon
factors on an external Hilbert representation and its idele twist. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical InnerProductSpace
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F]

section External
variable (w : FinitePlace F) (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (A : MixedFamily w L) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]


/-- The local epsilon factor at the center is the scalar of the Fricke
representative on the first nonzero fixed space, with trivial central character. -/
def harmonicEpsilonLaw (R : InvertibleAt w → H → H) (c : ℕ) (ε : ℂ) : Prop :=
  (∀ n, (∃ z, z ≠ 0 ∧ ∀ m, levelRep w n m → R m z = z) ↔ c ≤ n) ∧
  ∀ z, (∀ m, levelRep w c m → R m z = z) →
    R (frickeRep w A.family.a A.family.ne c) z = ε • z

theorem harmonic_epsilon_type (R : InvertibleAt w → H → H) (c : ℕ) (b : Bool)
    (law : harmonicEpsilonLaw w L A R c (labelSign b)) :
    harmonicExternalType w L A R (c,b) := by
  obtain ⟨z,hz,hf⟩ := (law.1 c).mpr le_rfl
  exact ⟨⟨z,Set.mem_univ _,hz,hf,law.2 z hf⟩,fun n y hy h => (law.1 n).mp ⟨y,hy,h⟩⟩

variable [IsTotallyReal F]
local notation "Y" => AdeleRing (𝓞 F) F

/-- The character used to form the second fixed space is specified by
evaluation on ideles supported at this place. Neither class is indexed. -/
def harmonicEpsilonPair (χ : mellinClass F →* ℂˣ) (c : ℕ) (γ : Bool)
    (e : Option Bool) (d : Option ℕ) : Prop :=
  ∀ ψ : (fieldAt w)ˣ →* ℂ, (∀ y : Yˣ, (∀ j, 0 < (mellinRealUnit j y).val) →
    (∀ j : FinitePlace F, j ≠ w → mellinFiniteUnit j y = 1) →
    ψ (mellinFiniteUnit w y) = (χ (y : mellinClass F)).val) →
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X)
    (_ : CompleteSpace X) (_ : Nontrivial X) (S : L.D.G → X ≃ₗᵢ[ℂ] X),
    (∀ g h x, S (g*h) x = S g (S h x)) ∧ (∀ x, Continuous (fun g => S g x)) ∧
    (∀ W : Submodule ℂ X, IsClosed (W : Set X) →
      (∀ g, ∀ z ∈ W, S g z ∈ W) → W ≠ ⊥ → W = ⊤) ∧
    (∀ v, harmonicRegularApprox w L (fun z => ⟪v,S z v⟫_ℂ)) ∧
    ∃ (ε : ℂ) (n : ℕ), ε^2 = 1 ∧
      (∀ b, e = some b → ε = (labelSign b : ℂ)) ∧ (∀ k, d = some k → n = k) ∧
      harmonicEpsilonLaw w L A (fun m z => S (L.H.e (projAt w m)) z) c ε ∧
      harmonicEpsilonLaw w L A
        (fun m z => harmonicExtend ψ m.val.det • S (L.H.e (projAt w m)) z) n (labelSign γ)

end External

variable [IsTotallyReal F]
local notation "P" => FinitePlace F
local notation "Y" => AdeleRing (𝓞 F) F
variable (E : Finset (FinitePlace F)) (Y₀ : ∀ w : FinitePlace F, HarmonicKirillovData w)
    (D : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y₀ w)))
local notation "L" => (fun w => harmonicKirillovPlace w (Y₀ w))

theorem harmonic_local_epsilon
    (t : ∀ w, (L w).D.Ω → (L w).D.Ω)
    (r : P → ℕ) (hr : ∀ w ∉ E, r w = 0)
    (χ : mellinClass F →* ℂˣ) (hs : ∀ u, χ u ^ 2 = 1)
    (fc : ∀ y : Yˣ, adjointRayIdele r y → χ (y : mellinClass F) = 1)
    (V : ∀ v i, (L v).D.X i ≃ₗᵢ[ℂ] (L v).D.X (t v i))
    (inter : ∀ v a (m : InvertibleAt v) (y : Yˣ),
      (∀ j, 0 < (mellinRealUnit j y).val) → (mellinFiniteUnit v y).val = m.val.det →
      (∀ j : P, j ≠ v → mellinFiniteUnit j y = 1) →
      ∀ z, (L v).D.ρ (t v a) ((L v).H.e (projAt v m)) (V v a z) =
        (χ (y : mellinClass F)).val • V v a ((L v).D.ρ a ((L v).H.e (projAt v m)) z))
    (sep : ∀ v i b, ∀ T : (L v).D.X i ≃ₗᵢ[ℂ] (L v).D.X b,
      (∀ g z, (L v).D.ρ b g (T z) = T ((L v).D.ρ i g z)) → i = b)
    (exh : ∀ w, harmonicExhaustiveTemperedDual w (L w))
    (fell : ∀ w i, harmonicFell (L w).D i)
    (irr : ∀ w i, harmonicHilbertIrred (L w).D i)
    (bls : ∀ w i, ((D w).label (t w i)).1 ≤ max ((D w).label i).1 (2*r w))
    (N : Ideal (𝓞 F)) (γ : P → Bool) (e : P → Option Bool) (d : P → Option ℕ)
    (external : ∀ w ∈ E, harmonicEpsilonPair w (L w) (D w) χ (localExponent N w) (γ w) (e w) (d w)) :
    ∀ w ∈ E, ∃ a, ((D w).label a).1 = localExponent N w ∧
      harmonicPrescribe γ e d w ((D w).label (t w a)) ((D w).label a) := by
  obtain ⟨ν,sq,cont,_,_,val⟩ := harmonic_det_components χ hs E r hr fc
  intro w hw
  have act (i g z) :
      (L w).D.ρ (t w i) (originalEquiv w (L w) g) (V w i z) =
        harmonicLocalDet (ν w) (sq w) g • V w i ((L w).D.ρ i (originalEquiv w (L w) g) z) := by
    obtain ⟨m,rfl⟩ := pglAt_surj w g
    have eq : originalEquiv w (L w) (pglAtHomeo w (projAt w m)) = (L w).H.e (projAt w m) := by
      change (L w).H.e ((pglAtHomeo w).symm (pglAtHomeo w (projAt w m))) = _
      rw [Homeomorph.symm_apply_apply]
    obtain ⟨y,hy,hv,ho⟩ := adjoint_local_idele w (harmonicUnitDet (detUnit m))
    have pos : ∀ j, 0 < (mellinRealUnit j y).val := by simp [hy]
    have he := val w y pos ho
    rw [hv] at he
    rw [eq,inter w i m y pos (congrArg Units.val hv) ho]
    exact congrArg (fun u : ℂ => u • V w i ((L w).D.ρ i ((L w).H.e (projAt w m)) z)) he.symm
  apply (harmonic_tempered_compatible E Y₀ D t r (localExponent N) γ e d w hw
    (ν w) (sq w) (cont w) (sep w) (exh w) (fell w) (irr w) (V w) act (bls w) ?_).1
  obtain ⟨X,hX,hI,hC,hN,S,mul,cts,irreducible,weak,ε,n,hε,he,hd,orig,tw⟩ :=
    external w hw (ν w) (val w)
  have existsSign : ∃ b, ε = (labelSign b : ℂ) := by
    rcases sq_eq_one_iff.mp hε with h|h
    · exact ⟨true,by norm_num [labelSign,h]⟩
    · exact ⟨false,by norm_num [labelSign,h]⟩
  obtain ⟨b,rfl⟩ := existsSign
  refine ⟨(localExponent N w,b),(n,γ w),?_,rfl,rfl,?_,hd⟩
  · refine ⟨X,hX,hI,hC,hN,S,mul,cts,irreducible,weak,
      harmonic_epsilon_type w (L w) (D w) _ _ _ orig,?_⟩
    have det (m : InvertibleAt w) :
        harmonicExtend (ν w) m.val.det = ν w (harmonicUnitDet (detUnit m)) :=
      harmonic_extend_eval (ν w) (harmonicUnitDet (detUnit m))
    simp only [det] at tw
    exact harmonic_epsilon_type w (L w) (D w) _ _ _ tw
  intro b' hb
  have eq := Complex.ofReal_injective (he b' hb)
  change b = b'
  cases b <;> cases b' <;> norm_num [labelSign] at eq ⊢

end QuadraticTwists.Hilbert.Hecke
