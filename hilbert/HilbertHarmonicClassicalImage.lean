import HilbertHarmonicAdelizationCoverage
import HilbertHarmonicJointTrace
import HilbertHarmonicPeterssonTrace

/-! §22, lines 5095–5097. Choice independence for the classical family. -/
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

/-- Only positive coefficients and signs at level primes enter the comparison.
The image itself is a set of upper half plane functions. -/
def harmonicClassicalFamily (N n : ℕ) (D : ℤ) (U : Submodule ℂ Forms)
    (forms : Finset Forms) (a : Forms → ℕ → ℂ)
    (J : Forms → ℂ → ℂ) (ε : Forms → ℕ → ℤˣ) : Prop :=
  (∀ f, f ∈ forms ↔ ∃ b, harmonicClassicalNew N n U f b) ∧
  ∀ f ∈ forms, harmonicClassicalNew N n U f (a f) ∧
    harmonicClassicalTwistRay D (a f) (J f) ∧
    ∀ p : ℕ, p.Prime → p ∣ N → a f p = (p:ℂ)^(n+1) * (-(ε f p:ℂ))

local notation "extU" => harmonicUpperExtension

variable (A : ∀ v, MixedFamily v (harmonicKirillovPlace v (Y₀ v))) (x : ∀ v, ι → (harmonicKirillovPlace v (Y₀ v)).D.Ω)
local notation "eig" => (fun (i : ι) p =>
  (harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) i):ℂ))

theorem harmonic_trace_family
    (N n : ℕ) (D : ℤ) (U : Submodule ℂ Forms)
    (η : InfinitePlace ℚ → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume F₀ η)))
    (s : Finset ι)
    (row : ∀ i, i ∈ s ↔ harmonicArchAdmission η (Q i) (fun _ => n+2) ∧
      ∀ w, ((A w).label (x w i)).1 = N.factorization (harmonicRatNorm w))
    (forms : Finset Forms) (e : ↥s ≃ ↥forms) (a : Forms → ℕ → ℂ)
    (J : Forms → ℂ → ℂ) (ε : Forms → ℕ → ℤˣ)
    (trace : ∀ f ∈ forms, ∃ i : s, (e i).val = f ∧
      harmonicTraceEigenform N n f (a f) (eig i.val) (ε f))
    (V : ℕ → Submodule ℂ Forms) (S : Set ℂ) (μ : Measure ℂ)
    (characterize : ∀ f b l σ, harmonicTraceEigenform N n f b l σ →
      (∀ p : ℕ, p.Prime → p ∣ N → ∀ g : V (N/p),
        IntegrableOn (harmonicPetersson (n+1) (extU f) (extU g.val)) S μ ∧
        IntegrableOn (harmonicPetersson (n+1) (extU f) (fun z => extU g.val (p*z))) S μ) →
      harmonicClassicalNew N n U f b)
    (integrable : ∀ f ∈ forms, ∀ p : ℕ, p.Prime → p ∣ N → ∀ g : V (N/p),
        IntegrableOn (harmonicPetersson (n+1) (extU f) (extU g.val)) S μ ∧
        IntegrableOn (harmonicPetersson (n+1) (extU f) (fun z => extU g.val (p*z))) S μ)
    (entire : ∀ i : s, Differentiable ℂ (J (e i).val))
    (series : ∀ i : s, ∀ z : ℂ, ((n+1:ℕ):ℝ)+3 < z.re → HasSum
        (fun m : ℕ => (rationalKronecker D (m+1):ℂ) * a (e i).val (m+1) /
          (↑((m:ℝ)+1):ℂ)^z) (J (e i).val z))
    (adel : ∀ f b, harmonicClassicalNew N n U f b →
      ∃ i, harmonicArchAdmission η (Q i) (fun _ => n+2) ∧
        (∀ w, ((A w).label (x w i)).1 = N.factorization (harmonicRatNorm w)) ∧
        ∀ᶠ p : ℕ in cofinite, p.Prime → ¬ p ∣ N →
          b p = (p:ℂ)^(n+1) * (Real.sqrt p:ℂ) * eig i p)
    (mult : ∀ f g b c, harmonicClassicalNew N n U f b → harmonicClassicalNew N n U g c →
      (∀ᶠ p : ℕ in cofinite, p.Prime → ¬ p ∣ N → b p = c p) → f = g) :
    harmonicClassicalFamily N n D U forms a J ε ∧
    ∀ f b, harmonicClassicalNew N n U f b →
      (∃! i : s, (e i).val = f) ∧ (∀ m, 0 < m → a f m = b m) ∧
      (∀ p : ℕ, p.Prime → p ∣ N → b p = (p:ℂ)^(n+1) * (-(ε f p:ℂ))) ∧
      ∀ L, harmonicClassicalTwistRay D b L → J f = L := by
  have tr (i : s) : harmonicTraceEigenform N n (e i).val (a (e i).val)
      (eig i.val) (ε (e i).val) := by
    obtain ⟨j,hj,h⟩ := trace _ (e i).property
    have eq : j = i := e.injective (Subtype.ext hj)
    exact eq ▸ h
  have new (f) (hf : f ∈ forms) : harmonicClassicalNew N n U f (a f) := by
    obtain ⟨i,_,ht⟩ := trace f hf
    exact characterize f _ _ _ ht (integrable f hf)
  have ray (i : s) : harmonicClassicalTwistRay D (a (e i).val) (J (e i).val) :=
    ⟨entire i,((n+1:ℕ):ℝ)+3,fun y hy => series i y (by simpa using hy)⟩
  obtain ⟨mem,cover⟩ := harmonic_adelization_coverage Y₀ A x N n D U η Q s row forms e a J ε
    (fun f hf => (new f hf).2.1) (fun f hf => (new f hf).1) (fun i => (tr i).2.1)
    ray adel mult
  refine ⟨⟨mem,?_⟩,cover⟩
  intro f hf
  obtain ⟨i,hi⟩ := e.surjective ⟨f,hf⟩
  refine ⟨new f hf,?_,(cover f _ (new f hf)).2.2.1⟩
  simpa only [hi] using ray i

theorem harmonic_classical_independent {N n : ℕ} {D : ℤ} {U : Submodule ℂ Forms}
    {s t : Finset Forms} {a b : Forms → ℕ → ℂ}
    {J L : Forms → ℂ → ℂ} {ε δ : Forms → ℕ → ℤˣ}
    (h : harmonicClassicalFamily N n D U s a J ε)
    (k : harmonicClassicalFamily N n D U t b L δ) :
    s = t ∧
    (∀ f ∈ s, (∀ m, 0 < m → a f m = b f m) ∧ J f = L f ∧
      ∀ p : ℕ, p.Prime → p ∣ N → ε f p = δ f p) ∧
    ∀ (B : ({p : ℕ // p.Prime ∧ p ∣ N} → ℤˣ) → (ℂ → ℂ) → Prop),
      (s.filter fun f => B (fun p => ε f p.val) (J f)) =
      (t.filter fun f => B (fun p => δ f p.val) (L f)) := by
  have st : s = t := Finset.ext fun f => (h.1 f).trans (k.1 f).symm
  subst t
  have eq (f) (hf : f ∈ s) :
      (∀ m, 0 < m → a f m = b f m) ∧ J f = L f ∧
      ∀ p : ℕ, p.Prime → p ∣ N → ε f p = δ f p := by
    obtain ⟨na,ja,ea⟩ := h.2 f hf
    obtain ⟨nb,jb,eb⟩ := k.2 f hf
    obtain ⟨same,tw⟩ := harmonic_classical_ray_unique na.2.1 nb.2.1 ja jb
    refine ⟨same,tw,?_⟩
    intro p hp hd
    have z := (ea p hp hd).symm.trans ((same p hp.pos).trans (eb p hp hd))
    have nz : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have sign := neg_injective (mul_left_cancel₀ (pow_ne_zero (n+1) nz) z)
    apply Units.ext
    exact_mod_cast sign
  refine ⟨rfl,eq,?_⟩
  intro B
  apply Finset.filter_congr
  intro f hf
  have signs : (fun p : {p : ℕ // p.Prime ∧ p ∣ N} => ε f p.val) =
      (fun p => δ f p.val) := funext fun p => (eq f hf).2.2 _ p.property.1 p.property.2
  rw [signs,(eq f hf).2.1]

end QuadraticTwists.Hilbert.Hecke
