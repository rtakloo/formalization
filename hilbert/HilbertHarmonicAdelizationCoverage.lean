import HilbertHarmonicNormalizedCuspImage
/-! §22, lines 5095–5097. Classical coverage from adelization at exact level. -/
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

/-- A normalized good-prime eigenform in the specified new subspace. -/
def harmonicClassicalNew (N n : ℕ) (U : Submodule ℂ Forms)
    (f : Forms) (a : ℕ → ℂ) : Prop :=
  f ∈ U ∧ harmonicNormalizedCusp N (2*(n+2)) f a ∧
    ∀ p : ℕ, p.Prime → ¬ p ∣ N → harmonicClassicalT (2*(n+1)+1) p a (a p)

def harmonicClassicalTwistRay (D : ℤ) (a : ℕ → ℂ) (J : ℂ → ℂ) : Prop :=
  Differentiable ℂ J ∧ ∃ C : ℝ, ∀ y : ℝ, C < y → HasSum
    (fun m : ℕ => (rationalKronecker D (m+1):ℂ) * a (m+1) /
      (↑((m:ℝ)+1):ℂ)^(y:ℂ)) (J y)

theorem harmonic_classical_ray_unique {N k : ℕ} {D : ℤ} {f : Forms}
    {a b : ℕ → ℂ} {J L : ℂ → ℂ}
    (ha : harmonicNormalizedCusp N k f a) (hb : harmonicNormalizedCusp N k f b)
    (hj : harmonicClassicalTwistRay D a J) (hl : harmonicClassicalTwistRay D b L) :
    (∀ m, 0 < m → a m = b m) ∧ J = L := by
  have same := harmonic_packet_unique a b f ha.2.2.1 hb.2.2.1
  obtain ⟨dj,A,fa⟩ := hj
  obtain ⟨dl,B,fb⟩ := hl
  refine ⟨same,?_⟩
  funext z
  refine (dj.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq
    (dl.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ _)
    (mixed_real_ray_freq (max A B) ?_) (Set.mem_univ z)
  intro x hx
  obtain ⟨ha',hb'⟩ := max_lt_iff.mp hx
  apply (fa x ha').unique
  convert fb x hb' using 1
  funext m
  rw [same _ (Nat.succ_pos _)]

theorem harmonic_new_of_euler {N n : ℕ} {U : Submodule ℂ Forms} {f : Forms}
    {a l s : ℕ → ℂ} (newmem : f ∈ U)
    (cusp : harmonicNormalizedCusp N (2*(n+2)) f a)
    (row : harmonicEulerRow a (harmonicPrimeClassical N (n+1) l s)
      (harmonicSecondClassical N (n+1))) : harmonicClassicalNew N n U f a := by
  refine ⟨newmem,cusp,?_⟩
  intro p hp hd m hm
  have recu := eq_sub_iff_add_eq.mp (row.2 p hp m hm)
  rw [← ((harmonic_row_factors row).2.2 p hp).1] at recu
  simpa only [harmonicSecondClassical,if_neg hd,mul_ite,mul_zero] using recu

variable (A : ∀ v, MixedFamily v (harmonicKirillovPlace v (Y₀ v))) (x : ∀ v, ι → (harmonicKirillovPlace v (Y₀ v)).D.Ω)
local notation "eig" => (fun (i : ι) p =>
  (harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) i):ℂ))

theorem harmonic_adelization_coverage
    (N n : ℕ) (D : ℤ) (U : Submodule ℂ Forms)
    (η : InfinitePlace ℚ → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume F₀ η)))
    (s : Finset ι)
    (row : ∀ i, i ∈ s ↔ harmonicArchAdmission η (Q i) (fun _ => n+2) ∧
      ∀ w, ((A w).label (x w i)).1 = N.factorization (harmonicRatNorm w))
    (forms : Finset Forms) (e : ↥s ≃ ↥forms) (a : Forms → ℕ → ℂ)
    (J : Forms → ℂ → ℂ) (ε : Forms → ℕ → ℤˣ)
    (cusp : ∀ f ∈ forms, harmonicNormalizedCusp N (2*(n+2)) f (a f))
    (newmem : ∀ f ∈ forms, f ∈ U)
    (euler : ∀ i : s, harmonicEulerRow (a (e i).val)
      (harmonicPrimeClassical N (n+1) (eig i.val) (fun p => (ε (e i).val p:ℂ)))
      (harmonicSecondClassical N (n+1)))
    (ray : ∀ i : s, harmonicClassicalTwistRay D (a (e i).val) (J (e i).val))
    (adel : ∀ f b, harmonicClassicalNew N n U f b →
      ∃ i, harmonicArchAdmission η (Q i) (fun _ => n+2) ∧
        (∀ w, ((A w).label (x w i)).1 = N.factorization (harmonicRatNorm w)) ∧
        ∀ᶠ p : ℕ in cofinite, p.Prime → ¬ p ∣ N →
          b p = (p:ℂ)^(n+1) * (Real.sqrt p:ℂ) * eig i p)
    (mult : ∀ f g b c, harmonicClassicalNew N n U f b → harmonicClassicalNew N n U g c →
      (∀ᶠ p : ℕ in cofinite, p.Prime → ¬ p ∣ N → b p = c p) → f = g) :
    (∀ f, f ∈ forms ↔ ∃ b, harmonicClassicalNew N n U f b) ∧
    ∀ f b, harmonicClassicalNew N n U f b →
      (∃! i : s, (e i).val = f) ∧ (∀ m, 0 < m → a f m = b m) ∧
      (∀ p : ℕ, p.Prime → p ∣ N → b p = (p:ℂ)^(n+1) * (-(ε f p:ℂ))) ∧
      ∀ L, harmonicClassicalTwistRay D b L → J f = L := by
  have prime (i : s) (p : ℕ) (hp : p.Prime) :=
    ((harmonic_row_factors (euler i)).2.2 p hp).1
  have forward (i : s) : harmonicClassicalNew N n U (e i).val (a (e i).val) := by
    exact harmonic_new_of_euler (newmem _ (e i).property) (cusp _ (e i).property) (euler i)
  have reverse (f b) (hf : harmonicClassicalNew N n U f b) : ∃ i : s, (e i).val = f := by
    obtain ⟨i,arch,level,matchp⟩ := adel f b hf
    let j : s := ⟨i,(row i).mpr ⟨arch,level⟩⟩
    refine ⟨j,(mult _ _ _ _ hf (forward j) ?_).symm⟩
    filter_upwards [matchp] with p h
    intro hp hd
    rw [prime j p hp,harmonicPrimeClassical,if_neg hd]
    exact h hp hd
  constructor
  · intro f
    constructor
    · intro hf
      obtain ⟨i,hi⟩ := e.surjective ⟨f,hf⟩
      exact ⟨a f,by simpa only [hi] using forward i⟩
    · rintro ⟨b,hb⟩
      obtain ⟨i,rfl⟩ := reverse f b hb
      exact (e i).property
  intro f b hf
  obtain ⟨i,rfl⟩ := reverse f b hf
  have same := harmonic_packet_unique _ _ _ (forward i).2.1.2.2.1 hf.2.1.2.2.1
  refine ⟨⟨i,rfl,fun j h => e.injective (Subtype.ext h)⟩,same,?_,?_⟩
  · intro p hp hd
    rw [← same p hp.pos,prime i p hp,harmonicPrimeClassical,if_pos hd]
  intro L hL
  exact (harmonic_classical_ray_unique (forward i).2.1 hf.2.1 (ray i) hL).2

end QuadraticTwists.Hilbert.Hecke
