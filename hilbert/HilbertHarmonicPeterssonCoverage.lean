import HilbertHarmonicClassicalImage
import HilbertHarmonicPeterssonNew
import HilbertHarmonicIntrinsicQuarter

/-! §22, 5090–5091. Petersson coverage independent of the fundamental domain. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
local notation "P" => FinitePlace ℚ
local notation "R₀" => InfinitePlace ℚ
local notation "F₀" => finitePGLHaar ℚ

open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density Asymptotics
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
variable {ι : Type}

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 30000000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 500000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel
local notation "W₀" => harmonicRatPlace
attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
variable (Y₀ : ∀ w : P, HarmonicKirillovData w)
local notation "M" => (fun w => harmonicKirillovPlace w (Y₀ w))

local notation "Cχ" => mellinClass ℚ →* ℂˣ

local notation "Forms" => ({z : ℂ // 0 < Complex.im z} → ℂ)

local notation "extU" => harmonicUpperExtension

variable (A : ∀ v, MixedFamily v (harmonicKirillovPlace v (Y₀ v))) (x : ∀ v, ι → (harmonicKirillovPlace v (Y₀ v)).D.Ω)
local notation "eig" => (fun (i : ι) p =>
  (harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) i):ℂ))


variable (Γ : Type) [Group Γ] [Countable Γ] [MeasurableSpace Γ]
    [MulAction Γ ℂ] [MeasurableSMul Γ ℂ] (μ : Measure ℂ) [SMulInvariantMeasure Γ ℂ μ]

theorem harmonic_petersson_new_domain (N n : ℕ) (eff : harmonicEffectiveLevel Γ N)
    (S T : Set ℂ) (hs : IsFundamentalDomain Γ S μ) (ht : IsFundamentalDomain Γ T μ) :
    harmonicPeterssonNew N n (μ.restrict S) = harmonicPeterssonNew N n (μ.restrict T) := by
  ext f
  simp only [harmonicPeterssonNew,Submodule.mem_inf,Submodule.mem_iInf]
  apply and_congr_right
  intro hf
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  apply forall_congr'
  intro hd
  apply forall_congr'
  intro g
  have prod : p*(N/p) = N := Nat.mul_div_cancel' hd
  have level : harmonicLowerLaw (p*(N/p)) (n+1) (extU f) := by
    rw [prod]
    exact hf.2.1
  have eff' : harmonicEffectiveLevel Γ (p*(N/p)) := by rwa [prod]
  have same (u : ℂ → ℂ) (hu : u = extU g.val ∨ u = fun z => extU g.val (p*z)) :
      f ∈ harmonicPeterssonKernel n (μ.restrict S) u ↔
      f ∈ harmonicPeterssonKernel n (μ.restrict T) u := by
    obtain ⟨int,eq⟩ := harmonic_old_domains Γ μ p (N/p) (n+1) hp eff' S T hs ht
      (extU f) (extU g.val) level g.property.2.1 u hu
    exact and_congr int (iff_of_eq (congrArg (· = 0) eq))
  exact and_congr (same _ (Or.inl rfl)) (same _ (Or.inr rfl))

theorem harmonic_petersson_coverage
    (N n : ℕ) (D : ℤ) (hN : Squarefree N)
    (eff : harmonicEffectiveLevel Γ N) (S : Set ℂ) (hs : IsFundamentalDomain Γ S μ)
    (tiles : ∀ p : ℕ, p.Prime → p ∣ N → harmonicPrimeTiling Γ μ p (N/p))
    (η : InfinitePlace ℚ → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume F₀ η)))
    (s : Finset ι)
    (row : ∀ i, i ∈ s ↔ harmonicArchAdmission η (Q i) (fun _ => n+2) ∧
      ∀ w, ((A w).label (x w i)).1 = N.factorization (harmonicRatNorm w))
    (forms : Finset Forms) (e : ↥s ≃ ↥forms) (a : Forms → ℕ → ℂ)
    (J : Forms → ℂ → ℂ) (ε : Forms → ℕ → ℤˣ)
    (trace : ∀ f ∈ forms, ∃ i : s, (e i).val = f ∧
      harmonicTraceEigenform N n f (a f) (eig i.val) (ε f))
    (integrable : ∀ f ∈ forms, ∀ p : ℕ, p.Prime → p ∣ N → ∀ g : harmonicCuspSubspace (N/p) n,
        IntegrableOn (harmonicPetersson (n+1) (extU f) (extU g.val)) S μ ∧
        IntegrableOn (harmonicPetersson (n+1) (extU f) (fun z => extU g.val (p*z))) S μ)
    (entire : ∀ i : s, Differentiable ℂ (J (e i).val))
    (series : ∀ i : s, ∀ z : ℂ, ((n+1:ℕ):ℝ)+3 < z.re → HasSum
        (fun m : ℕ => (rationalKronecker D (m+1):ℂ) * a (e i).val (m+1) /
          (↑((m:ℝ)+1):ℂ)^z) (J (e i).val z))
    (adel : ∀ f b, harmonicClassicalNew N n (harmonicPeterssonNew N n (μ.restrict S)) f b →
      ∃ i, harmonicArchAdmission η (Q i) (fun _ => n+2) ∧
        (∀ w, ((A w).label (x w i)).1 = N.factorization (harmonicRatNorm w)) ∧
        ∀ᶠ p : ℕ in cofinite, p.Prime → ¬ p ∣ N →
          b p = (p:ℂ)^(n+1) * (Real.sqrt p:ℂ) * eig i p)
    (mult : ∀ f g b c, harmonicClassicalNew N n (harmonicPeterssonNew N n (μ.restrict S)) f b → harmonicClassicalNew N n (harmonicPeterssonNew N n (μ.restrict S)) g c →
      (∀ᶠ p : ℕ in cofinite, p.Prime → ¬ p ∣ N → b p = c p) → f = g) :

    ∀ T : Set ℂ, IsFundamentalDomain Γ T μ →
    let U := harmonicPeterssonNew N n (μ.restrict T)
    harmonicClassicalFamily N n D U forms a J ε ∧
    ∀ f b, harmonicClassicalNew N n U f b →
      (∃! i : s, (e i).val = f) ∧ (∀ m, 0 < m → a f m = b m) ∧
      (∀ p : ℕ, p.Prime → p ∣ N → b p = (p:ℂ)^(n+1) * (-(ε f p:ℂ))) ∧
      (∀ L, harmonicClassicalTwistRay D b L ↔ L = J f) ∧
      ∀ δ : ↥N.primeFactors → ℤˣ,
        (∃ σ, harmonicAtkinSigns N n f σ ∧ (fun p : ↥N.primeFactors => σ p.val) = δ) ↔
          δ = fun p => ε f p.val := by
  intro T ht
  rw [← harmonic_petersson_new_domain Γ μ N n eff S T hs ht]
  intro U
  obtain ⟨family,cover⟩ := harmonic_trace_family Y₀ A x N n D U η Q s row forms e a J ε
    trace (fun m => harmonicCuspSubspace m n) S μ
    (harmonic_trace_classical_new Γ μ N n eff S hs tiles) integrable entire series adel mult
  refine ⟨family,?_⟩
  intro f b new
  obtain ⟨idx,same,bad,unique⟩ := cover f b new
  have hf := (family.1 f).mpr ⟨b,new⟩
  obtain ⟨i,_,eigen⟩ := trace f hf
  have act : harmonicAtkinSigns N n f (ε f) := eigen.2.2.1
  refine ⟨idx,same,bad,?_,?_⟩
  · intro L
    refine ⟨fun h => (unique L h).symm,?_⟩
    rintro rfl
    obtain ⟨diff,C,ray⟩ := (family.2 f hf).2.1
    refine ⟨diff,C,?_⟩
    intro y hy
    convert ray y hy using 1
    funext m
    rw [same (m+1) (Nat.succ_pos _)]
  intro δ
  constructor
  · rintro ⟨σ,hσ,rfl⟩
    funext p
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp p.property
    exact harmonic_atkin_unique hN new.2.1 hσ act p.val hp hd
  intro eq
  exact ⟨ε f,act,eq.symm⟩

end QuadraticTwists.Hilbert.Hecke
