import HilbertHarmonicProductDisk
import HilbertHarmonicBlockSlice
import HilbertHarmonicSignedQuarter

/-! §22, lines 5040–5051. Exact original level and optional joint prescriptions
over totally real fields. Local compatibility is expressed before twisting. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset
open scoped ContDiff
attribute [local instance] localMeas localBorel localProper hHaar
  projMeas projBorel localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] trace_product_haar trace_product_right
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
variable (E : Finset (FinitePlace F))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    {ι : Type}
local notation "S₀" => mixedPrimeSet E
local notation "m" => finitePGLHaar F
local notation "Ω" => traceVolume m η
local notation "C" => continuousClasses Ω
local notation "H₀" => Lp ℂ 2 Ω
variable (Y : ∀ w : FinitePlace F, HarmonicKirillovData w)
    (x : ∀ w, ι → (harmonicKirillovPlace w (Y w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (D₀ : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y w)))
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
local notation "M₀" => (fun w => harmonicKirillovPlace w (Y w))

attribute [local instance] adelicMeas adelicBorel mixedUnitBorel
local notation "n₀" => (fun k j => 2*H k j-1)
local notation "adm" => (fun k i => harmonicArchAdmission η (Q i) (H k))
local notation "L" => (fun w i => MixedFamily.label (D₀ w) (x w i))

variable (t : ∀ w, (harmonicKirillovPlace w (Y w)).D.Ω → (harmonicKirillovPlace w (Y w)).D.Ω)
    (r c : FinitePlace F → ℕ) (γ : FinitePlace F → Bool)
    (e : FinitePlace F → Option Bool) (d : FinitePlace F → Option ℕ)
local notation "T₀" => (fun w i => MixedFamily.label (D₀ w) (t w (x w i)))

omit [Countable F] [IsTotallyReal F] in
theorem harmonic_joint_compatible (w : P) (hw : w ∈ E)
    (data : harmonicRelativeInput w (M₀ w) (D₀ w) (t w) (r w)) :
    let S := {y | harmonicJointRule E c γ e d w (twistPair (D₀ w).label (t w) y)}
    ((∃ a, ((D₀ w).label a).1 = c w ∧ harmonicPrescribe γ e d w
      ((D₀ w).label (t w a)) ((D₀ w).label a)) ↔ S.Nonempty) ∧
    (S.Nonempty → 0 < (M₀ w).pl.real S) := by
  intro S
  have fix (p) (h : harmonicJointRule E c γ e d w p) : p.1.1 = c w ∨ p.2.1 = c w := by
    rw [harmonicJointRule,if_pos hw] at h
    exact Or.inr h.1
  obtain ⟨_,_,pos,_⟩ := harmonic_relative_sequence w (M₀ w) (D₀ w) (t w) (r w)
    (c w) (harmonicJointRule E c γ e d w) data fix
  obtain ⟨χ,sq,sep,hc,exh,fell,irr,bls,act⟩ := data
  obtain ⟨u,_,inv,_,uniq,_⟩ :=
    harmonic_relative_tests w (M₀ w) (D₀ w) χ sq sep hc exh fell irr (r w) bls
  have same : u = t w := by
    funext a
    obtain ⟨U,h⟩ := act a
    exact uniq a _ U h
  rw [same] at inv
  refine ⟨⟨?_,?_⟩,pos⟩
  · rintro ⟨a,ha⟩
    exact ⟨t w a,by simpa only [S,Set.mem_setOf_eq,harmonicJointRule,if_pos hw,twistPair,inv a] using ha⟩
  rintro ⟨y,hy⟩
  refine ⟨t w y,?_⟩
  simpa only [S,Set.mem_setOf_eq,harmonicJointRule,if_pos hw,twistPair,inv y] using hy

theorem harmonic_joint_index
    (ξ : Measure (AdeleRing (𝓞 F) F)) (s : Set (AdeleRing (𝓞 F) F))
    (spec : HarmonicSpectrum (traceRight m η) (harmonicCuspSpace m η ξ s) Q)
    (ram : ∀ k i, adm k i → {w | (L w i).1 ≠ 0}.Finite)
    (prod : ∀ U : Finset P, E ⊆ U → ∀ k i, adm k i →
      (∀ w ∉ U, (L w i).1 = 0) → harmonicProductDisk U η Y x H D₀ Q k i)
    (model : ∀ k j, harmonicDiskModel (η j) (n₀ k j))
    (dim : ∀ k, ∀ J : Ideal (𝓞 F), J ≠ 0 → FiniteDimensional ℂ
      (KLFixed η (harmonicArchSpace η (n₀ k)) J))
    (out : ∀ w ∉ E, c w = 0)
    (data : ∀ w ∈ E, harmonicRelativeInput w (M₀ w) (D₀ w) (t w) (r w))
    (compat : ∀ w ∈ E, ∃ a, ((D₀ w).label a).1 = c w ∧
      harmonicPrescribe γ e d w ((D₀ w).label (t w a)) ((D₀ w).label a)) :
    let R := fun w : ↥E => max 2 (c w.val)
    let K := fun k => ∏ j, 2 * (H k j:ℝ)
    let b := fun k i (q : Places S₀ (K k)) =>
      2 * (harmonicClassAlpha (goodPlace q) (M₀ (goodPlace q)) (D₀ (goodPlace q))
        (x (goodPlace q) i) : ℂ).re
    (∀ w i k, adm k i → harmonicHasSlice w (M₀ w) m η (Q i) (x w i)) ∧
    (∀ w ∉ E, (M₀ w).D.μ ((D₀ w).family.levels 0) = 1) ∧
    (∀ w ∈ E, ∃ y, harmonicJointRule E c γ e d w (twistPair (D₀ w).label (t w) y)) ∧
    0 < (∏ w ∈ E, (M₀ w).pl.real {y | harmonicJointRule E c γ e d w
      (twistPair (D₀ w).label (t w) y)}) ∧
    ∃ s₀ ρ : ℕ → Finset ι,
      (∀ k i, i ∈ s₀ k ↔ adm k i ∧ ∀ w, (L w i).1 = c w) ∧
      (∀ k i, i ∈ ρ k ↔ harmonicOriginal E c γ e d adm L T₀ k i) ∧
      (∀ k, ρ k ⊆ s₀ k ∧ (s₀ k).card ≤ Module.finrank ℂ
        (KLFixed η (harmonicArchSpace η (n₀ k)) (wwLevelIdeal E R))) ∧
      ∀ k, ∃ M : PacketModel E mixedTraceChar (fun w _ => M₀ w) (fun w _ => x w)
        (s₀ k) (fun _ => 0) (b k) η (n₀ k) H₀,
        M.ρ = traceRight m η ∧ M.AllPowers ∧ ∀ i u, M.vector i u ∈ Q i.val := by
  intro R K b
  have tensor (U : Finset P) (sub : E ⊆ U) (k i) (hi : adm k i)
      (h : ∀ w ∉ U, (L w i).1 = 0) :=
    harmonic_product_disk U η Y x H D₀ Q k i (prod U sub k i hi h)
  have slices := (harmonic_block_slices E η Y x H D₀ Q ram tensor).1
  have bad (w) (hw : w ∈ E) : w.maximalIdeal.asIdeal ∈ S₀ := ⟨w,hw,rfl⟩
  have build (k) (p : Finset ι) (hp : ∀ i ∈ p, adm k i ∧ ∀ w ∉ E, (L w i).1 = 0) :=
    harmonic_block_disk_packet E η Y x H D₀ Q k spec.orth p (fun i hi => (hp i hi).2)
      (fun i hi => tensor E (Subset.refl _) k i (hp i hi).1 (hp i hi).2)
  have large (w) : 2 ≤ R w := le_max_left _ _
  choose p card mem _ using fun k => harmonic_fixed_index E M₀ D₀ R large η (n₀ k) bad (b k)
    x (adm k) Q (fun i _ => ⟨spec.closed i,spec.inv i⟩)
    (fun i _ U sub ne red => spec.irr i U sub ne red.1 red.2)
    (fun i hi w => slices w i k hi) (dim k _ (wwLevelIdeal_ne E R)) (model k) (by
      intro p hp
      obtain ⟨M,hM,_,inc,_⟩ := build k p (fun i hi => (hp i hi).1)
      exact ⟨M,hM,inc⟩)
  let s₀ := fun k => (p k).filter fun i => ∀ w, (L w i).1 = c w
  let ρ := fun k => (s₀ k).filter fun i => ∀ w ∈ E, harmonicPrescribe γ e d w (T₀ w i) (L w i)
  have exactLevel (k i) : i ∈ s₀ k ↔ adm k i ∧ ∀ w, (L w i).1 = c w := by
    simp only [s₀,mem_filter,mem]
    refine ⟨fun h => ⟨h.1.1.1,h.2⟩,?_⟩
    rintro ⟨hi,eq⟩
    exact ⟨⟨⟨hi,fun w hw => (eq w).trans (out w hw)⟩,
      fun w => (eq w.val).le.trans (le_max_right _ _)⟩,eq⟩
  have localData (w) (hw : w ∈ E) := harmonic_joint_compatible E Y D₀ t r c γ e d w hw (data w hw)
  have hit (w) (hw : w ∈ E) := (localData w hw).1.mp (compat w hw)
  refine ⟨slices,fun w _ => harmonic_kirillov_mass w (Y w) (D₀ w),hit,
    prod_pos fun w hw => (localData w hw).2 (hit w hw),s₀,ρ,exactLevel,?_,?_,?_⟩
  · intro k i
    simp only [ρ,mem_filter,exactLevel,harmonicOriginal,and_assoc]
  · exact fun k => ⟨filter_subset _ _,(card_le_card (filter_subset _ _)).trans (card k)⟩
  intro k
  obtain ⟨M,hM,powers,inc,_⟩ := build k (s₀ k) (fun i hi =>
    ((mem k i).mp (filter_subset _ _ hi)).1)
  exact ⟨M,hM,powers,inc⟩

end QuadraticTwists.Hilbert.Hecke
