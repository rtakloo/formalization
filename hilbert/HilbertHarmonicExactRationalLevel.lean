import HilbertHarmonicArchAdmission

/-! §24, lines 5504–5515. Construct the rational exact-conductor row
from the spectrum and finite realizations, allowing the good-place
cutoff to vary with the weight. Keep the given local trace places. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right
  trace_product_haar adelicMeas adelicBorel localMeas localBorel localProper hHaar mixedUnitBorel
  projMeas projBorel localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => FinitePlace ℚ
local notation "V" => InfinitePlace ℚ
local notation "m" => finitePGLHaar ℚ
local notation "Y" => AdeleRing (𝓞 ℚ) ℚ
variable {ι : Type} (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume m ν)
variable (N : ℕ) (D : ℤ) (hN : Squarefree N) (hD : rationalFundamental D)
local notation "E" => harmonicRatSupport N D
local notation "S" => mixedPrimeSet E
local notation "R" => (fun _ : ↥E => (2 : ℕ))
variable (M : ∀ v : P, TracePlace v (mixedTraceChar v)
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (J : ∀ v, MixedFamily v (M v)) (x : ∀ v, ι → (M v).D.Ω)
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν))) (ξ : Measure Y) (C : Set Y)
    (spec : HarmonicSpectrum (traceRight m ν) (harmonicCuspSpace m ν ξ C) Q)
    (h : ℕ → V → ℕ) (K : ℕ → ℝ) (sat : ∀ n, ι → Places (mixedPrimeSet (harmonicRatSupport N D)) (K n) → ℝ)
set_option quotPrecheck false
local notation "k" => (fun (n : ℕ) (j : V) => 2*h n j-1)
local notation "adm" => (fun n i => harmonicArchAdmission ν (Q i) (h n))
local notation "lab" => (fun v i => (J v).label (x v i))
local notation "lev" => (fun n => KLFixed ν (harmonicArchSpace ν (k n)) (wwLevelIdeal E R))

include hN hD spec in
theorem harmonic_exact_rational_level
    (slice : ∀ n i, adm n i → ∀ v, harmonicHasSlice v (M v) m ν (Q i) (x v i))
    (dim : ∀ n, FiniteDimensional ℂ (lev n)) (model : ∀ n j, harmonicDiskModel (ν j) (k n j))
    (realize : ∀ n (p : Finset ι),
      (∀ i ∈ p, (adm n i ∧ ∀ v ∉ E, (lab v i).1 = 0) ∧ ∀ v : ↥E, (lab v.val i).1 ≤ 2) →
      ∃ B : PacketModel E mixedTraceChar (fun v _ => M v) (fun v _ => x v)
          p (fun _ => 0) (sat n) ν (k n) H,
        B.ρ = traceRight m ν ∧ ∀ i u, B.vector i u ∈ Q i.val) :
    ∃ s p : ℕ → Finset ι,
      (∀ n i, i ∈ s n ↔ adm n i ∧ ∀ v, (lab v i).1 = N.factorization (harmonicRatNorm v)) ∧
      (∀ n i, i ∈ p n ↔ ∃ y ∈ Q i, y ∈ lev n ∧ y ≠ 0) ∧
      (∀ n i, i ∈ p n ↔ (adm n i ∧ ∀ v ∉ E, (lab v i).1 = 0) ∧
        ∀ v : ↥E, (lab v.val i).1 ≤ 2) ∧
      (∀ n, s n ⊆ p n ∧ (s n).card ≤ (p n).card ∧ (p n).card ≤ Module.finrank ℂ (lev n)) ∧
      (∀ i j, i ≠ j → ∀ y ∈ Q i, ∀ z ∈ Q j, ⟪y,z⟫_ℂ = 0) ∧
      ∀ n, ∃ B : PacketModel E mixedTraceChar (fun v _ => M v) (fun v _ => x v)
          (s n) (fun _ => 0) (sat n) ν (k n) H,
        B.ρ = traceRight m ν ∧ (∀ i u, B.vector i u ∈ Q i.val) ∧
        ∃ u : ∀ i : s n, BadVectors E mixedTraceChar (fun v _ => M v) (fun v _ => x v) i.val,
          Orthonormal ℂ (fun i => B.vector i (u i)) ∧ ∀ i, B.vector i (u i) ∈ lev n := by
  have bad : ∀ v ∈ E, v.maximalIdeal.asIdeal ∈ S := fun v => (mixed_prime_mem E v).mpr
  choose p card crit hit using fun n => harmonic_fixed_index E M J R (fun _ => le_rfl)
    ν (k n) bad (sat n) x (adm n) Q (fun i _ => ⟨spec.closed i,spec.inv i⟩)
    (fun i _ Z hZ hn hr => spec.irr i Z hZ hn hr.1 hr.2)
    (slice n) (dim n) (model n) (realize n)
  obtain ⟨s,sub,original⟩ := harmonic_bounded_squarefree N D hN hD adm lab
    (fun _ => R) (fun _ _ => le_rfl) p crit
  refine ⟨s,p,original,?_,crit,fun n => ⟨sub n,card_le_card (sub n),card n⟩,spec.orth,?_⟩
  · intro n i
    rw [hit]
    refine ⟨And.right,fun hv => ⟨?_,hv⟩⟩
    obtain ⟨y,hy,hv,hn⟩ := hv
    exact harmonic_arch_level_admission ν (Q i) (h n) _ ⟨y,hv,hy,hn⟩
  intro n
  have hp := fun i hi => (crit n i).mp (sub n hi)
  obtain ⟨B,he,mem⟩ := realize n (s n) hp
  let A : TraceLevels E mixedTraceChar (fun v _ => M v) (fun v _ => x v) (s n) :=
    ⟨fun v => (J v.val).label,fun v => (J v.val).x,fun v => (J v.val).family,R,
      fun _ => le_rfl,fun i hi => (hp i hi).2⟩
  have low := (harmonic_packet_low ν (k n) B A he (model n) bad).2
  rw [harmonic_level_sum_eq ν (k n) _ (wwLevelIdeal_ne E A.R)] at low
  let u := fun (i : s n) (v : ↥E) => (M v.val).h (x v.val i.val)
  refine ⟨B,he,mem,u,⟨?_,?_⟩,?_⟩
  · intro i
    have hu : ⟪B.vector i (u i),B.vector i (u i)⟫_ℂ = 1 := by
      rw [B.vector_pair]
      exact prod_eq_one fun v _ => by
        rw [inner_self_eq_norm_sq_to_K,show ‖u i v‖ = 1 from (M v.val).H.unit _]
        simp
    rw [inner_self_eq_norm_sq_to_K] at hu
    have hsq : ‖B.vector i (u i)‖^2 = (1:ℝ) := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_pow,Complex.ofReal_one] using hu
    nlinarith [norm_nonneg (B.vector i (u i))]
  · exact fun i j hij => B.vector_orth i j hij _ _
  · intro i
    exact low (Submodule.subset_span ⟨i,fun v => ⟨_,A.shell_mem i.val i.property v⟩,rfl⟩)

end QuadraticTwists.Hilbert.Hecke
