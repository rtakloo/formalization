import HilbertLevelNorm
import HilbertHarmonicCapRealization

/-!
# §23, v1 lines 5215–5229. Smooth fixed vectors in a Hilbert representation

For the local hypothesis of harmonic_cap_models, average the translates
of an open-fixed vector over a compact open subgroup. Each such average
is a finite linear combination, even inside a nonclosed invariant space.
Only the intersection with the finite-dimensional fixed space is closed.
-/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset
open scoped Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
section Local
variable (D : TestDual) (σ : D.Ω)
local notation "V" => D.X σ

def harmonicHilbertIrred : Prop :=
  ∀ W : Submodule ℂ V, W ≠ ⊥ → IsClosed (W : Set V) →
    (∀ g, ∀ z ∈ W, D.ρ σ g z ∈ W) → W = ⊤

theorem harmonic_open_translate (U : Subgroup D.G) (ho : IsOpen (U : Set D.G))
    {v : V} (hv : v ∈ invariantSpace D U σ) (g : D.G) :
    IsLocallyConstant (fun x => D.ρ σ x (D.ρ σ g v)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have ht : Tendsto (fun y => (x*g)⁻¹ * (y*g)) (𝓝 x) (𝓝 1) := by
    simpa only [id_eq,inv_mul_cancel] using ((continuous_const (y:=(x*g)⁻¹)).mul
      (continuous_id.mul (continuous_const (y:=g)))).tendsto x
  filter_upwards [ht.eventually (ho.mem_nhds U.one_mem)] with y hy
  have e := congrArg (D.ρ σ (x*g)) (hv _ hy)
  rw [← D.rep,mul_inv_cancel_left,D.rep,D.rep] at e
  exact e

/-- The integral lies in the algebraic span of the finite orbit on K. -/
theorem harmonic_finite_average (K : Subgroup D.G) (hk : IsCompact (K : Set D.G))
    (v : V) (hl : IsLocallyConstant (fun x => D.ρ σ x v)) :
    levelAverage D K hk σ v ∈
      Submodule.span ℂ (Set.range (fun x : K => D.ρ σ x.val v)) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let f := fun x => D.ρ σ x v
  let t := (hl.comp_continuous (continuous_subtype_val (p:=fun x => x ∈ K))).range_finite
  let S := t.toFinset
  let B := fun z => {x | f x = z}
  have hm (z) : MeasurableSet (B z) := (hl.isOpen_fiber z).measurableSet
  have eq (x : D.G) (hx : x ∈ (K : Set D.G)) :
      f x = ∑ z ∈ S, (B z).indicator (fun _ => z) x := by
    have ha : f x ∈ S := t.mem_toFinset.mpr ⟨⟨x,hx⟩,rfl⟩
    rw [sum_eq_single_of_mem (f x) ha,Set.indicator_of_mem (show x ∈ B (f x) from rfl)]
    intro z _ hz
    exact Set.indicator_of_not_mem (show x ∉ B z from Ne.symm hz) _
  have hfin : IsFiniteMeasure (D.μ.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hk.measure_lt_top⟩
  change (D.μ.real K)⁻¹ • (∫ x in K, f x ∂D.μ) ∈ _
  rw [← Complex.coe_smul,setIntegral_congr_fun hk.measurableSet eq,
    integral_finset_sum S (fun z _ => (integrable_const z).indicator (hm z))]
  apply Submodule.smul_mem
  refine Submodule.sum_mem _ fun z hz => ?_
  rw [integral_indicator_const _ (hm z),← Complex.coe_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (t.mem_toFinset.mp hz))

theorem harmonic_local_cyclic (irr : harmonicHilbertIrred D σ)
    (v : V) (hv : v ≠ 0) :
    (Submodule.span ℂ (Set.range (fun g => D.ρ σ g v))).topologicalClosure = ⊤ := by
  let M := Submodule.span ℂ (Set.range (fun g => D.ρ σ g v))
  apply irr
  · intro h
    have hm : D.ρ σ 1 v ∈ M.topologicalClosure :=
      M.le_topologicalClosure (Submodule.subset_span ⟨1,rfl⟩)
    change M.topologicalClosure = ⊥ at h
    rw [h,Submodule.mem_bot] at hm
    exact hv ((D.ρ σ 1).injective (hm.trans (map_zero _).symm))
  · exact M.isClosed_topologicalClosure
  intro g z hz
  let W := M.topologicalClosure.comap (D.ρ σ g).toLinearEquiv.toLinearMap
  have hW : IsClosed (W : Set V) := M.isClosed_topologicalClosure.preimage (D.ρ σ g).continuous
  have hs : M ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact M.le_topologicalClosure (Submodule.subset_span ⟨g*x,D.rep σ g x v⟩)
  exact M.topologicalClosure_minimal hs hW hz

theorem harmonic_cyclic_fixed [D.μ.IsOpenPosMeasure]
    (irr : harmonicHilbertIrred D σ)
    (U : Subgroup D.G) (ho : IsOpen (U : Set D.G))
    (Q : Submodule ℂ V) (stable : ∀ g, ∀ y ∈ Q, D.ρ σ g y ∈ Q)
    (wit : ∃ y ∈ invariantSpace D U σ, y ≠ 0 ∧ y ∈ Q)
    (K : Subgroup D.G) (hk : IsCompact (K : Set D.G)) (hop : IsOpen (K : Set D.G))
    (fin : FiniteDimensional ℂ (invariantSpace D K σ)) :
    invariantSpace D K σ ≤ Q := by
  obtain ⟨v,hv,hn,hq⟩ := wit
  let M := Submodule.span ℂ (Set.range (fun g => D.ρ σ g v))
  let T := Q ⊓ invariantSpace D K σ
  letI : FiniteDimensional ℂ T :=
    Submodule.finiteDimensional_of_le (show T ≤ invariantSpace D K σ from inf_le_right)
  let P := levelAverage D K hk σ
  have cont : Continuous P := (P.mkContinuous 1 (fun x => by
    rw [one_mul]
    exact level_contraction D K hk hop σ x)).continuous
  have closed : IsClosed ((T.comap P) : Set V) := T.closed_of_finiteDimensional.preimage cont
  have sub : M ≤ T.comap P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    refine ⟨?_,level_mem D K hk σ _⟩
    have hav := harmonic_finite_average D σ K hk _ (harmonic_open_translate D σ U ho hv g)
    refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ
      (Set.range (fun x : K => D.ρ σ x.val (D.ρ σ g v))) ≤ Q) hav
    rintro _ ⟨x,rfl⟩
    exact stable _ _ (stable g _ hq)
  have full := M.topologicalClosure_minimal sub closed
  rw [show M.topologicalClosure = ⊤ from harmonic_local_cyclic D σ irr v hn] at full
  intro x hx
  have ht : levelAverage D K hk σ x ∈ T := full Submodule.mem_top
  rw [level_id D K hk (level_volume D K hk hop) σ x hx] at ht
  exact ht.1

/-- Admissibility in the compact open fixed-space formulation. -/
def harmonicAdmissible : Prop :=
  ∀ K : Subgroup D.G, IsOpen (K : Set D.G) → IsCompact (K : Set D.G) →
    FiniteDimensional ℂ (invariantSpace D K σ)

/-- Shrink the target open subgroup. It need not be compact, and the
original nonzero vector need not be fixed by the target subgroup. -/
theorem harmonic_smooth_irreducible (irr : harmonicHilbertIrred D σ)
    (adm : harmonicAdmissible D σ)
    (K : Subgroup D.G) (hk : IsCompact (K : Set D.G)) (hop : IsOpen (K : Set D.G))
    (hp : 0 < D.μ.real K)
    (U : Subgroup D.G) (ho : IsOpen (U : Set D.G))
    (Q : Submodule ℂ V) (stable : ∀ g, ∀ y ∈ Q, D.ρ σ g y ∈ Q)
    (wit : ∃ y ∈ invariantSpace D U σ, y ≠ 0 ∧ y ∈ Q)
    (G : Subgroup D.G) (hg : IsOpen (G : Set D.G)) :
    invariantSpace D G σ ≤ Q := by
  have hne : D.μ K ≠ 0 := by
    intro he
    simp [Measure.real,he] at hp
  letI : D.μ.IsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_compact K hk hne
  have hi : IsCompact ((K ⊓ G : Subgroup D.G) : Set D.G) :=
    hk.inter_right (G.isClosed_of_isOpen hg)
  have ho' : IsOpen ((K ⊓ G : Subgroup D.G) : Set D.G) := hop.inter hg
  apply le_trans _ (harmonic_cyclic_fixed D σ irr U ho Q stable wit (K ⊓ G) hi ho'
    (adm _ ho' hi))
  exact fun _ hx g h => hx g h.2

end Local

section Packet
attribute [local instance] localMeas localBorel localProper hHaar
variable {F ι : Type} [Field F] [NumberField F] {E : Finset (FinitePlace F)}
    {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {p : Finset ι}
    (A : TraceLevels E τ L component p)

/-- At the actual packet levels the given local dimension theorem
suffices, even without admissibility for other compact open subgroups. -/
theorem harmonic_level_cyclic (w : E) (i : ι)
    (irr : harmonicHilbertIrred (L w.val w.property).D (component w.val w.property i))
    (r : ℕ) :
    let D := (L w.val w.property).D
    let σ := component w.val w.property i
    ∀ U : Subgroup D.G, IsOpen (U : Set D.G) →
    ∀ Q : Submodule ℂ (D.X σ), (∀ g, ∀ y ∈ Q, D.ρ σ g y ∈ Q) →
    (∃ y ∈ invariantSpace D U σ, y ≠ 0 ∧ y ∈ Q) →
      invariantSpace D ((A.family w).levels r) σ ≤ Q := by
  intro D σ U ho Q stable wit
  let B := A.family w
  have hn : D.μ (B.levels r) ≠ 0 := by
    intro he
    have hp : 0 < D.μ.real (B.levels r) := B.positive r
    simp [Measure.real,he] at hp
  letI : D.μ.IsOpenPosMeasure :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact _ (B.compact r) hn
  exact harmonic_cyclic_fixed D σ irr U ho Q stable wit _ (B.compact r)
    (B.opn r) (B.finite r σ)

include A in
/-- The full open-subgroup premise of harmonic_cap_models. -/
theorem harmonic_cap_smooth_irred
    (irr : ∀ i ∈ p, ∀ w : E,
      harmonicHilbertIrred (L w.val w.property).D (component w.val w.property i))
    (adm : ∀ i ∈ p, ∀ w : E,
      harmonicAdmissible (L w.val w.property).D (component w.val w.property i)) :
    ∀ i ∈ p, ∀ w : E, let D := (L w.val w.property).D
      let σ := component w.val w.property i
      ∀ (G : Subgroup D.G), IsOpen (G : Set D.G) →
      ∀ Q : Submodule ℂ (D.X σ), (∀ g, ∀ y ∈ Q, D.ρ σ g y ∈ Q) →
        (∃ y ∈ invariantSpace D G σ, y ≠ 0 ∧ y ∈ Q) → invariantSpace D G σ ≤ Q := by
  intro i hi w D σ G hg Q stable wit
  let B := A.family w
  exact harmonic_smooth_irreducible D σ (irr i hi w) (adm i hi w)
    _ (B.compact 0) (B.opn 0) (B.positive 0) G hg Q stable wit G hg

/-- Bernstein, All reductive p-adic groups are tame, Theorem 1,
on the actual local group. The bound can depend on the compact
open subgroup but is independent of the Hilbert representation. -/
def harmonicBernsteinBound (w : FinitePlace F) : Prop :=
  ∀ K : Subgroup (LocalPGL (fieldAt w)),
    IsOpen (K : Set (LocalPGL (fieldAt w))) →
    IsCompact (K : Set (LocalPGL (fieldAt w))) →
    ∃ n : ℕ, ∀ (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y],
      ∀ r : LocalPGL (fieldAt w) → Y ≃L[ℂ] Y,
      (∀ v, r 1 v = v) → (∀ g h v, r (g*h) v = r g (r h v)) →
      (∀ g v, ‖r g v‖ = ‖v‖) → (∀ v, Continuous (fun g => r g v)) →
      (∃ v : Y, v ≠ 0) →
      (∀ W : Submodule ℂ Y, W ≠ ⊥ → IsClosed (W : Set Y) →
        (∀ g, ∀ z ∈ W, r g z ∈ W) → W = ⊤) →
      let S := Submodule.span ℂ {v | ∀ g ∈ K, r g v = v}
      FiniteDimensional ℂ S ∧ Module.finrank ℂ S ≤ n

/-- Transport the group and the entire action along the original
homeomorphism; the conjugated test coordinates are not used. -/
theorem harmonic_bernstein_transport (w : FinitePlace F)
    {ψ : fieldAt w → ℂ} {d : ℕ} (T : TracePlace w ψ d)
    (bern : harmonicBernsteinBound w)
    (σ : T.D.Ω) (irr : harmonicHilbertIrred T.D σ) :
    harmonicAdmissible T.D σ := by
  intro K ho hk
  let e := originalEquiv w T
  let U := K.comap e.toMulEquiv.toMonoidHom
  have hu : IsOpen (U : Set (LocalPGL (fieldAt w))) := ho.preimage e.continuous
  have hc : IsCompact (U : Set (LocalPGL (fieldAt w))) :=
    e.toHomeomorph.isCompact_preimage.mpr hk
  obtain ⟨n,hn⟩ := bern U hu hc
  let r := fun g => T.D.ρ σ (e g)
  have one (v) : r 1 v = v := by
    apply (r 1).injective
    simp only [r,← T.D.rep,map_one,mul_one]
  have mul (g h) (v) : r (g*h) v = r g (r h v) := by
    simp only [r,map_mul,T.D.rep]
  have ne : T.h σ ≠ 0 := norm_ne_zero_iff.mp ((T.H.unit σ).trans_ne one_ne_zero)
  have hi : ∀ W : Submodule ℂ (T.D.X σ), W ≠ ⊥ → IsClosed (W : Set (T.D.X σ)) →
      (∀ g, ∀ z ∈ W, r g z ∈ W) → W = ⊤ := by
    intro W nz cl stable
    apply irr W nz cl
    intro g z hz
    obtain ⟨u,rfl⟩ := e.surjective g
    exact stable u z hz
  have eq : {v | ∀ g ∈ U, r g v = v} =
      (invariantSpace T.D K σ : Set (T.D.X σ)) := by
    ext v
    constructor
    · intro h g hg
      obtain ⟨x,rfl⟩ := e.surjective g
      exact h x hg
    · intro h g hg
      exact h (e g) hg
  have h := (hn _ r one mul (fun g => T.D.norm σ (e g))
    (fun v => (T.D.cont σ v).comp e.continuous) ⟨_,ne⟩ hi).1
  rwa [eq,Submodule.span_eq] at h

include A in
/-- The F592 premise from Hilbert irreducibility on the actual packet
and the ordinary uniform admissibility input for the local groups. -/
theorem harmonic_cap_bernstein
    (bern : ∀ w ∈ E, harmonicBernsteinBound w)
    (irr : ∀ i ∈ p, ∀ w : E,
      harmonicHilbertIrred (L w.val w.property).D (component w.val w.property i)) :
    ∀ i ∈ p, ∀ w : E, let D := (L w.val w.property).D
      let σ := component w.val w.property i
      ∀ (G : Subgroup D.G), IsOpen (G : Set D.G) →
      ∀ Q : Submodule ℂ (D.X σ), (∀ g, ∀ y ∈ Q, D.ρ σ g y ∈ Q) →
        (∃ y ∈ invariantSpace D G σ, y ≠ 0 ∧ y ∈ Q) → invariantSpace D G σ ≤ Q :=
  harmonic_cap_smooth_irred A irr fun i hi w =>
    harmonic_bernstein_transport w.val (L w.val w.property)
      (bern w.val w.property) _ (irr i hi w)

end Packet
end QuadraticTwists.Hilbert.Hecke
