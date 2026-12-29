import HilbertHarmonicTwistEuler
import HilbertHarmonicOrdinaryQuarter

/-! §§22 and 29, TeX lines 5057–5071 and 6978–6986.
Index the two families by their own local conditions. First isolate
the finite original level, before choosing any signs. A single
determinant involution then works for every prescription, every
weight in a sequence, and every strict threshold. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Filter QuadraticTwists.Moments
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable trace_product_haar trace_product_right
  localMeas localBorel localProper hHaar adelicMeas adelicBorel
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 850000

/-- Finiteness need only be supplied for the classical vector space,
not for either set of representations. -/
theorem harmonic_level_indices {X ι : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (Q : ι → Submodule ℂ X)
    (orth : ∀ i j, i ≠ j → ∀ z ∈ Q i, ∀ y ∈ Q j, ⟪z,y⟫_ℂ = 0)
    (B : Submodule ℂ X) [FiniteDimensional ℂ B] (p : ι → Prop)
    (hit : ∀ i, p i → ∃ z ∈ Q i, z ∈ B ∧ z ≠ 0) :
    ∃ s : Finset ι, (∀ i, i ∈ s ↔ p i) ∧ s.card ≤ Module.finrank ℂ B := by
  choose u hq hb hn using fun i : {i // p i} => hit i i.property
  let v := fun i => (⟨u i,hb i⟩ : B)
  have hi : LinearIndependent ℂ v := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · exact fun i h => hn i (congrArg Subtype.val h)
    intro i j h
    exact orth i j (fun e => h (Subtype.ext e)) _ (hq i) _ (hq j)
  letI := hi.finite
  letI := Fintype.ofFinite {i // p i}
  refine ⟨(univ : Finset {i // p i}).image Subtype.val,?_,?_⟩
  · intro i
    simp
  rw [card_image_of_injective _ Subtype.val_injective,card_univ]
  exact hi.fintype_card_le_finrank

section Labels
variable {P ι : Type} (E : Finset P) (l : P → ℕ)
    (η : P → Bool) (ε : P → Option Bool) (d : P → Option ℕ)

/-- The ordered pair is (π,ρ). A missing prescription puts no
condition on that coordinate, including at conductor zero. -/
def harmonicPrescribe (v : P) (π ρ : LocalLabel) : Prop :=
  π.2 = η v ∧ (∀ b, ε v = some b → ρ.2 = b) ∧ (∀ r, d v = some r → π.1 = r)

def harmonicJointRule (v : P) (p : JointLabel) : Prop :=
  if v ∈ E then p.2.1 = l v ∧ harmonicPrescribe η ε d v p.1 p.2 else p.1.1 = 0

theorem harmonic_joint_fixed (hl : ∀ v ∉ E, l v = 0) (v : P) (p : JointLabel)
    (h : harmonicJointRule E l η ε d v p) : p.1.1 = l v ∨ p.2.1 = l v := by
  unfold harmonicJointRule at h
  split at h
  · exact Or.inr h.1
  · rename_i hv
    exact Or.inl (h.trans (hl v hv).symm)

variable (adm : ℕ → ι → Prop) (L T : P → ι → LocalLabel)

def harmonicOriginal (k : ℕ) (i : ι) :=
  adm k i ∧ (∀ v, (L v i).1 = l v) ∧
    ∀ v ∈ E, harmonicPrescribe η ε d v (T v i) (L v i)

def harmonicSelected (k : ℕ) (i : ι) :=
  adm k i ∧ ∀ v, harmonicJointRule E l η ε d v (L v i,T v i)

/-- Local labels of the reverse twist follow from the involution
on global summands. No involution on the chosen local models is needed. -/
theorem harmonic_index_change (hl : ∀ v ∉ E, l v = 0)
    (tw : ι → ι) (ht : Function.Involutive tw)
    (hw : ∀ k i, adm k i ↔ adm k (tw i))
    (hp : ∀ k i, adm k i → ∀ v, L v (tw i) = T v i)
    (hu : ∀ k i, adm k i → ∀ v ∉ E, (L v (tw i)).1 = (L v i).1) (k : ℕ) (i : ι) :
    harmonicOriginal E l η ε d adm L T k i ↔ harmonicSelected E l η ε d adm L T k (tw i) := by
  have rev (h : adm k (tw i)) (v) : T v (tw i) = L v i := by
    rw [← hp k _ h,ht]
  constructor
  · rintro ⟨h,hc,hs⟩
    refine ⟨(hw k i).mp h,fun v => ?_⟩
    by_cases hv : v ∈ E
    · rw [harmonicJointRule,if_pos hv,rev ((hw k i).mp h),hp k _ h]
      exact ⟨hc v,hs v hv⟩
    rw [harmonicJointRule,if_neg hv]
    exact (hu k i h v hv).trans ((hc v).trans (hl v hv))
  rintro ⟨h,hs⟩
  have h' := (hw k i).mpr h
  refine ⟨h',fun v => ?_,fun v hv => ?_⟩
  · by_cases hv : v ∈ E
    · have e := hs v
      rw [harmonicJointRule,if_pos hv,rev h] at e
      exact e.1
    have e := hs v
    rw [harmonicJointRule,if_neg hv] at e
    exact (hu k i h' v hv).symm.trans (e.trans (hl v hv).symm)
  have e := hs v
  rw [harmonicJointRule,if_pos hv,rev h,hp k _ h'] at e
  exact e.2

/-- A cap need cover only the possible image conductors. The
ambient sets are allowed to grow and may impose no sign conditions. -/
theorem harmonic_index_cap (Ω : ℕ → Finset ι)
    (packet : ∀ k i, i ∈ Ω k ↔ harmonicSelected E l η ε d adm L T k i)
    (r : P → ℕ)
    (bound : ∀ k i, adm k i → ∀ v ∈ E, (L v i).1 ≤ (T v i).1 + 2*r v)
    (R : ℕ → ℕ) (hr : Tendsto R atTop atTop) (s : ℕ → Finset ι)
    (spec : ∀ᶠ k in atTop, ∀ i, i ∈ s k ↔
      (adm k i ∧ ∀ v ∉ E, (L v i).1 = 0) ∧ ∀ v ∈ E, (L v i).1 ≤ R k) :
    ∀ᶠ k in atTop, (s k).filter (fun i => ∀ v ∈ E,
      harmonicJointRule E l η ε d v (L v i,T v i)) = Ω k := by
  filter_upwards [spec,hr.eventually (eventually_ge_atTop (E.sup fun v => l v + 2*r v))] with k hk hR
  ext i
  rw [mem_filter,hk,packet]
  constructor
  · rintro ⟨⟨⟨h,ho⟩,_⟩,hi⟩
    refine ⟨h,fun v => ?_⟩
    by_cases hv : v ∈ E
    · exact hi v hv
    rw [harmonicJointRule,if_neg hv]
    exact ho v hv
  rintro ⟨h,hi⟩
  refine ⟨⟨⟨h,fun v hv => ?_⟩,fun v hv => ?_⟩,fun v _ => hi v⟩
  · simpa only [harmonicJointRule,if_neg hv] using hi v
  have hc := hi v
  rw [harmonicJointRule,if_pos hv] at hc
  have e := bound k i h v hv
  rw [show (T v i).1 = l v from hc.1] at e
  exact e.trans ((Finset.le_sup (f:=fun v => l v + 2*r v) hv).trans hR)

end Labels

section Construction
variable {P ι : Type} (E : Finset P) (l : P → ℕ)
    (η : P → Bool) (ε : P → Option Bool) (d : P → Option ℕ)
    (adm : ℕ → ι → Prop) (L T : P → ι → LocalLabel)
    (A Z : ι → ℂ → ℂ) (tw : ι → ι)
    (s : ℕ → Finset ι)

/-- Exact packet inputs for the ordinary-count and threshold arguments.
The carrier s is independent of every sign and twisted-level choice. -/
def harmonicIndexedPacket (ρ Ω : ℕ → Finset ι) : Prop :=
  (∀ k i, i ∈ ρ k ↔ harmonicOriginal E l η ε d adm L T k i) ∧
  (∀ k i, i ∈ Ω k ↔ harmonicSelected E l η ε d adm L T k i) ∧
  (∀ k i, i ∈ ρ k ↔ tw i ∈ Ω k) ∧
  (∀ k, ∀ i ∈ ρ k, Z (tw i) (1/2) = A i (1/2)) ∧
  (∀ k, ρ k ⊆ s k ∧ (ρ k).card = (Ω k).card) ∧
  (∀ k (t : ℝ), ((ρ k).filter fun i => t < ‖A i (1/2)‖).card =
    ((Ω k).filter fun i => t < ‖Z i (1/2)‖).card) ∧
  (∀ k, ((ρ k).filter fun i => A i (1/2) ≠ 0).card =
    ((Ω k).filter fun i => Z i (1/2) ≠ 0).card) ∧
  ∀ K h k, (harmonicFullEvent K h ρ (fun _ i => A i (1/2)) k).card =
    (harmonicFullEvent K h Ω (fun _ i => Z i (1/2)) k).card

theorem harmonic_index_sets
    (hl : ∀ v ∉ E, l v = 0)
    (base : ∀ k i, i ∈ s k ↔ adm k i ∧ ∀ v, (L v i).1 = l v)
    (ht : Function.Involutive tw)
    (hw : ∀ k i, adm k i ↔ adm k (tw i))
    (hp : ∀ k i, adm k i → ∀ v, L v (tw i) = T v i)
    (hu : ∀ k i, adm k i → ∀ v ∉ E, (L v (tw i)).1 = (L v i).1)
    (val : ∀ k i, adm k i → A i = Z (tw i)) :
    ∃ ρ Ω, harmonicIndexedPacket E l η ε d adm L T A Z tw s ρ Ω := by
  let ρ := fun k => (s k).filter (fun i => ∀ v ∈ E, harmonicPrescribe η ε d v (T v i) (L v i))
  let Ω := fun k => ((s k).image tw).filter (harmonicSelected E l η ε d adm L T k)
  have src (k i) : i ∈ ρ k ↔ harmonicOriginal E l η ε d adm L T k i := by
    unfold harmonicOriginal
    simp only [ρ,mem_filter,base,and_assoc]
  have ch := harmonic_index_change E l η ε d adm L T hl tw ht hw hp hu
  have dst (k i) : i ∈ Ω k ↔ harmonicSelected E l η ε d adm L T k i := by
    simp only [Ω,mem_filter,and_iff_right_iff_imp]
    intro hi
    have h := (ch k (tw i)).mpr (by rwa [ht])
    exact mem_image.mpr ⟨tw i,(base k _).mpr ⟨h.1,h.2.1⟩,ht i⟩
  have packet (k i) := (src k i).trans ((ch k i).trans (dst k (tw i)).symm)
  have central (k) (i) (hi : i ∈ ρ k) : Z (tw i) (1/2) = A i (1/2) :=
    congrFun (val k i ((src k i).mp hi).1).symm _
  have cards (k) := harmonic_twist_cards (Ω k) (ρ k) tw ht (packet k)
    (fun i => Z i (1/2)) (fun i => A i (1/2)) (central k)
  refine ⟨ρ,Ω,src,dst,packet,central,fun k => ⟨filter_subset _ _,(cards k 0).1⟩,
    fun k t => (cards k t).2,?_,fun K h k => (cards k (centralThreshold (K k) (h k))).2⟩
  intro k
  simpa only [norm_pos_iff] using (cards k 0).2

end Construction

variable {F : Type} [Field F] [NumberField F]
local notation "P₀" => FinitePlace F
local notation "A₀" => AdeleRing (𝓞 F) F

/-- Use either nonzero root away from E as a unit Satake parameter.
Outside the spherical range the parameter is a dummy, even if both
roots are zero. -/
def harmonicIndexUnit (z : ℂ) : ℂˣ :=
  if h : z = 0 then 1 else Units.mk0 z h

theorem harmonic_index_unit (v : P₀) {τ : fieldAt v → ℂ} {r : ℕ}
    (M : TracePlace v τ r) (N : MixedFamily v M) (σ : M.D.Ω)
    {a b : ℂ} (roots : harmonicNewRoots v M N σ a b) (hs : (N.label σ).1 = 0) :
    ‖(harmonicIndexUnit a : ℂ)‖ = 1 ∧
      a+b = (harmonicIndexUnit a : ℂ) + (harmonicIndexUnit a : ℂ)⁻¹ ∧ a*b = 1 := by
  have hp := roots.2
  rw [if_pos hs] at hp
  have hn := left_ne_zero_of_mul_eq_one hp
  have hu : (harmonicIndexUnit a : ℂ) = a := by rw [harmonicIndexUnit,dif_neg hn]; rfl
  rw [hu]
  refine ⟨?_,congrArg (a + ·) (inv_eq_of_mul_eq_one_right hp).symm,hp⟩
  obtain ⟨ha,hb⟩ := harmonic_new_bounds v M N σ roots
  apply le_antisymm ha
  have eq := congrArg norm hp
  rw [norm_mul,norm_one] at eq
  nlinarith [norm_nonneg a]
variable [Countable F] [IsTotallyReal F]
    (μ : Measure (FinitePGL F)) (ν : InfinitePlace F → Measure RealPGL)
    [μ.IsHaarMeasure] [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume μ ν)
local notation "R" => traceRight μ ν

/-- Joint indexing on the actual determinant orbit. The finite level
space B can contain oldforms. The auxiliary conductor bound is required
only for recovering the selected packet from growing caps. -/
theorem harmonic_indexed_twist {ι : Type} (Q : ι → Submodule ℂ H) (ξ : Measure A₀) (S : Set A₀)
    (D₀ : HarmonicSpectrum R (harmonicCuspSpace μ ν ξ S) Q)
    (χ : mellinClass F →* ℂˣ) (hs : ∀ x, χ x ^ 2 = 1)
    (E : Finset P₀) (n : P₀ → ℕ) (hn : ∀ v ∉ E, n v = 0)
    (fc : ∀ y : A₀ˣ, adjointRayIdele n y → χ (y : mellinClass F) = 1)
    {τ₀ : ∀ v : P₀, fieldAt v → ℂ} {d₀ : P₀ → ℕ}
    (hc₀ : ∀ v, BallConductor (F:=F) v (τ₀ v) (d₀ v))
    (M : ∀ v, TracePlace v (τ₀ v) (d₀ v)) (N : ∀ v, MixedFamily v (M v))
    (σ : ∀ v, ι → (M v).D.Ω)
    (slices : ∀ v i k, harmonicWeight μ ν (Q i) k → harmonicHasSlice v (M v) μ ν (Q i) (σ v i))
    (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (V : ∀ v a, (M v).D.X a ≃ₗᵢ[ℂ] (M v).D.X (t v a))
    (inter : ∀ v a (m : InvertibleAt v) (y : A₀ˣ),
      (∀ j, 0 < (mellinRealUnit j y).val) → (mellinFiniteUnit v y).val = m.val.det →
      (∀ j : P₀, j ≠ v → mellinFiniteUnit j y = 1) →
      ∀ z, (M v).D.ρ (t v a) ((M v).H.e (projAt v m)) (V v a z) =
        (χ (y : mellinClass F)).val • V v a ((M v).D.ρ a ((M v).H.e (projAt v m)) z))
    (a b c e : ι → P₀ → ℂ) (A Z : ι → ℂ → ℂ)
    (twisted : ∀ i k, harmonicWeight μ ν (Q i) k →
      Differentiable ℂ (A i) ∧ harmonicFullRay (a i) (b i) (A i) ∧
      ∀ v, harmonicNewRoots v (M v) (N v) (t v (σ v i)) (a i v) (b i v))
    (standard : ∀ i k, harmonicWeight μ ν (Q i) k →
      Differentiable ℂ (Z i) ∧ harmonicFullRay (c i) (e i) (Z i) ∧
      ∀ v, harmonicNewRoots v (M v) (N v) (σ v i) (c i v) (e i v))
    (k : ℕ → InfinitePlace F → ℕ)
    (l : P₀ → ℕ) (hl : ∀ v ∉ E, l v = 0)
    (B : ℕ → Submodule ℂ H) [∀ m, FiniteDimensional ℂ (B m)]
    (hit : ∀ m i, harmonicWeight μ ν (Q i) (fun j => k m j - 1) →
      (∀ v, ((N v).label (σ v i)).1 = l v) →
      ∃ z ∈ Q i, z ∈ B m ∧ z ≠ 0) :
    let L := fun v i => (N v).label (σ v i)
    let T := fun v i => (N v).label (t v (σ v i))
    let adm := fun m i => harmonicWeight μ ν (Q i) (fun j => k m j - 1)
    ∃ (tw : ι → ι) (s : ℕ → Finset ι),
      Function.Involutive tw ∧
      (∀ m i, i ∈ s m ↔ adm m i ∧ ∀ v, (L v i).1 = l v) ∧
      (∀ m, (s m).card ≤ Module.finrank ℂ (B m)) ∧
      ∀ (η : P₀ → Bool) (ε : P₀ → Option Bool) (d : P₀ → Option ℕ),
      ∃ ρ Ω, harmonicIndexedPacket E l η ε d adm L T A Z tw s ρ Ω ∧
        (∀ m i, i ∈ Ω m ↔ adm m i ∧ ∀ v,
          harmonicJointRule E l η ε d v (twistPair (N v).label (t v) (σ v i))) ∧
        (∀ m, ∀ i ∈ Ω m,
          Differentiable ℂ (Z i) ∧ harmonicFullRay (c i) (e i) (Z i) ∧
          (∀ v ∉ E, ‖(harmonicIndexUnit (c i v) : ℂ)‖ = 1 ∧
            c i v + e i v = (harmonicIndexUnit (c i v) : ℂ) +
              (harmonicIndexUnit (c i v) : ℂ)⁻¹ ∧ c i v * e i v = 1) ∧
          (∀ v ∈ E, ‖c i v‖ ≤ 1 ∧ ‖e i v‖ ≤ 1)) ∧
        ∀ r : P₀ → ℕ,
          (∀ v ∈ E, ∀ x, ∃ u : ℕ,
            ((N v).label (t v x)).1 ≤ ((N v).label x).1 + r v * (2-u)) →
          (∀ m, ∀ i ∈ Ω m, (adm m i ∧ ∀ v ∉ E, (L v i).1 = 0) ∧
            ∀ v ∈ E, (L v i).1 ≤ l v + 2*r v) ∧
          ∀ (R₀ : ℕ → ℕ), Tendsto R₀ atTop atTop → ∀ ambient : ℕ → Finset ι,
            (∀ᶠ m in atTop, ∀ i, i ∈ ambient m ↔
              (adm m i ∧ ∀ v ∉ E, (L v i).1 = 0) ∧ ∀ v ∈ E, (L v i).1 ≤ R₀ m) →
            ∀ᶠ m in atTop, (ambient m).filter (fun i => ∀ v ∈ E,
              harmonicJointRule E l η ε d v (L v i,T v i)) = Ω m := by
  intro L T adm
  obtain ⟨tw,_,_,ht,_,_,_,_,hw,hp⟩ :=
    harmonic_determinant_ray μ ν Q ξ S D₀ χ hs E n hn fc hc₀ M N σ slices t V inter
      a b c e A Z twisted standard
  have weight (m i) : adm m i ↔ adm m (tw i) := hw _ _
  have label (m i) (hi : adm m i) (v) : L v (tw i) = T v i := (hp _ i hi).2.1 v
  choose s base dim using fun m => harmonic_level_indices Q D₀.orth (B m)
    (fun i => adm m i ∧ ∀ v, (L v i).1 = l v) (fun i hi => hit m i hi.1 hi.2)
  refine ⟨tw,s,ht,base,dim,?_⟩
  intro η ε d
  obtain ⟨ρ,Ω,pkt⟩ := harmonic_index_sets E l η ε d adm L T A Z tw s hl base ht weight label
    (fun _ i hi => (hp _ i hi).2.2.1) (fun _ i hi => (hp _ i hi).1)
  have sel := pkt.2.1
  have away (m i) (hi : i ∈ Ω m) (v) (hv : v ∉ E) : (L v i).1 = 0 := by
    simpa only [harmonicJointRule,if_neg hv] using ((sel m i).mp hi).2 v
  refine ⟨ρ,Ω,pkt,sel,?_,?_⟩
  · intro m i hi
    obtain ⟨hz,hr,roots⟩ := standard i _ ((sel m i).mp hi).1
    exact ⟨hz,hr,fun v hv => harmonic_index_unit v (M v) (N v) _ (roots v) (away m i hi v hv),
      fun v _ => harmonic_new_bounds v (M v) (N v) _ (roots v)⟩
  intro r corbett
  have bound (m i) (hi : adm m i) (v) (hv : v ∈ E) :
      (L v i).1 ≤ (T v i).1 + 2*r v := by
    obtain ⟨u,hu⟩ := corbett v hv (σ v (tw i))
    change (T v (tw i)).1 ≤ (L v (tw i)).1 + r v * (2-u) at hu
    rw [← label m _ ((weight m i).mp hi),ht,label m i hi] at hu
    exact hu.trans (Nat.add_le_add_left
      ((Nat.mul_le_mul_left _ (Nat.sub_le 2 u)).trans_eq (Nat.mul_comm _ _)) _)
  refine ⟨?_,harmonic_index_cap E l η ε d adm L T Ω sel r bound⟩
  intro m i hi
  obtain ⟨h,hc⟩ := (sel m i).mp hi
  refine ⟨⟨h,away m i hi⟩,fun v hv => ?_⟩
  have h₀ := hc v
  rw [harmonicJointRule,if_pos hv] at h₀
  simpa only [show (T v i).1 = l v from h₀.1] using bound m i h v hv

end QuadraticTwists.Hilbert.Hecke
