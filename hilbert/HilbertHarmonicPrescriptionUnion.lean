import HilbertHarmonicOrdinaryCap

/-! §22, lines 5078–5088. Partition overlapping local prescriptions
on one fixed level. Each atom specifies both signs and the twisted
conductor inside its finite ramification bound. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 200000
open Finset
variable {ι : Type}

section Partition
variable {P : Type} (E : Finset P) (l r : P → ℕ)

abbrev HarmonicAtom := ∀ w : E, Bool × Bool × Fin (l w + 2*r w + 1)

def harmonicAtomPair (t : HarmonicAtom E l r) (w : P) : JointLabel :=
  if hw : w ∈ E then
    let z := t ⟨w,hw⟩
    ((z.2.2.val,z.1),(l w,z.2.1))
  else ((0,false),(0,false))

def harmonicAtomRule (t : HarmonicAtom E l r) :=
  let z := harmonicAtomPair E l r t
  harmonicJointRule E l (fun w => (z w).1.2) (fun w => some (z w).2.2)
    (fun w => some (z w).1.1)

/-- The input list is free to overlap. Both signs and the twisted
level may be left unspecified independently at each place. -/
def harmonicRegion (U : Finset (P → Option Bool × Option Bool × Option ℕ)) :
    Set (E → JointLabel) :=
  {p | ∃ u ∈ U, ∀ w : E, (∀ b, (u w).1 = some b → (p w).1.2 = b) ∧
    (∀ b, (u w).2.1 = some b → (p w).2.2 = b) ∧
    (∀ n, (u w).2.2 = some n → (p w).1.1 = n)}

theorem harmonic_atom_injective :
    Function.Injective (fun t : HarmonicAtom E l r => fun w : E => harmonicAtomPair E l r t w) := by
  intro t u eq
  funext w
  have he := congrFun eq w
  simp only [harmonicAtomPair,dif_pos w.property,Prod.mk.injEq] at he
  exact Prod.ext he.1.2 (Prod.ext he.2.2 (Fin.ext he.1.1))

def harmonicAtomSubset (ok : HarmonicAtom E l r → Prop) (U : Set (E → JointLabel)) :=
  univ.filter fun t => ok t ∧ (fun w : E => harmonicAtomPair E l r t w) ∈ U

theorem harmonic_atom_mem {ok : HarmonicAtom E l r → Prop} {U : Set (E → JointLabel)}
    {t : HarmonicAtom E l r} (ht : t ∈ harmonicAtomSubset E l r ok U) :
    ok t ∧ (fun w : E => harmonicAtomPair E l r t w) ∈ U :=
  (mem_filter.mp ht).2

theorem harmonic_atom_partition
    (s : Finset ι) (p : ι → E → JointLabel)
    (bound : ∀ i ∈ s, ∀ w : E, (p i w).2.1 = l w ∧
      ∃ z : ℕ, (p i w).1.1 ≤ (p i w).2.1 + r w * (2-z))
    (Y : HarmonicAtom E l r → Finset ι)
    (spec : ∀ t i, i ∈ Y t ↔ i ∈ s ∧ p i = fun w : E => harmonicAtomPair E l r t w)
    (ok : HarmonicAtom E l r → Prop) (valid : ∀ t, (Y t).Nonempty → ok t) :
    (∀ t u, t ≠ u → Disjoint (Y t) (Y u)) ∧
    ∀ U : Set (E → JointLabel),
      s.filter (fun i => p i ∈ U) =
        (harmonicAtomSubset E l r ok U).biUnion Y := by
  constructor
  · intro t u h
    exact disjoint_left.mpr fun i hi hj => h (harmonic_atom_injective E l r
      (((spec t i).mp hi).2.symm.trans ((spec u i).mp hj).2))
  intro U
  ext i
  simp only [harmonicAtomSubset,mem_filter,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨hi,hu⟩
    have b (w : E) : (p i w).1.1 < l w + 2*r w + 1 := by
      obtain ⟨hw,z,hz⟩ := bound i hi w
      rw [hw] at hz
      rw [mul_comm 2]
      exact Nat.lt_succ_of_le (hz.trans (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _))
    let t : HarmonicAtom E l r := fun w => ((p i w).1.2,(p i w).2.2,⟨_,b w⟩)
    have eq : p i = fun w : E => harmonicAtomPair E l r t w := by
      funext w
      simp only [harmonicAtomPair,dif_pos w.property,t]
      exact Prod.ext rfl (Prod.ext (bound i hi w).1 rfl)
    have ht := (spec t i).mpr ⟨hi,eq⟩
    exact ⟨t,⟨valid t ⟨i,ht⟩,eq ▸ hu⟩,ht⟩
  · rintro ⟨t,⟨_,hu⟩,ht⟩
    obtain ⟨hi,eq⟩ := (spec t i).mp ht
    exact ⟨hi,eq.symm ▸ hu⟩
end Partition

variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F

/-- One weighted row on the twisted ambient level works unchanged
on every atom, even before taking any limits. -/
theorem harmonic_atom_row {E : Finset P} {c C D R K f : ℝ} {q : V → ℝ}
    {n : V → ℕ} {Ω Y : Finset ι} {a : ι → Finset P → ℂ}
    (row : adjointWeightedNormRow E c q C D R K f n Ω a) (sub : Y ⊆ Ω) :
    adjointWeightedNormRow E c q C D R K f n Y a := by
  obtain ⟨he,hk,τ,d,L,σ,A,g,B,J,hn,sv,err⟩ := row
  refine ⟨he,hk,τ,d,L,σ,A,g,B,J,fun T h ht i hi => hn T h ht i (sub hi),?_,?_⟩
  · refine ⟨fun i hi => sv.1 i (sub hi),
      (sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => sv.1 i hi)).trans sv.2.1,
      fun i hi => sv.2.2.1 i (sub hi),?_,fun X hX => sv.2.2.2.2 X (hX.trans sub)⟩
    intro U hu y
    exact (sum_le_sum_of_subset_of_nonneg sub (fun i hi _ =>
      mul_nonneg (sv.1 i hi) (sq_nonneg _))).trans (sv.2.2.2.1 U hu y)
  · exact (sum_le_sum_of_subset_of_nonneg sub (fun i hi _ =>
      mul_nonneg (sv.1 i hi) (norm_nonneg _))).trans err

/-- The active subsets may vary without converging. The ordinary
count follows their sum of masses with an additive error tending to
zero, and nonemptiness is eventually detected by local data. -/
theorem harmonic_atom_totals {J : Type} [Fintype J]
    (Y : J → ℕ → Finset ι) (ok : J → Prop) (b : J → ℝ) (a : ℕ → ℝ)
    (pos : ∀ t, ok t → 0 < b t)
    (count : ∀ t, ok t → Tendsto (fun k => a k * (Y t k).card) atTop (𝓝 (b t)))
    (disj : ∀ k t u, t ≠ u → Disjoint (Y t k) (Y u k))
    (S : ℕ → Finset J) (hs : ∀ k, ∀ t ∈ S k, ok t)
    (Φ : ℕ → Finset ι) (part : ∀ k, Φ k = (S k).biUnion fun t => Y t k) :
    Tendsto (fun k => a k * (Φ k).card - ∑ t ∈ S k, b t) atTop (𝓝 0) ∧
    (∀ᶠ k in atTop, (Φ k).Nonempty ↔ (S k).Nonempty) := by
  constructor
  · have all (T : Finset J) (valid : ∀ t ∈ T, ok t) :
        Tendsto (fun k => a k * ((T.biUnion fun t => Y t k).card:ℝ) - ∑ t ∈ T, b t)
          atTop (𝓝 0) := by
      have eq (k : ℕ) : (T.biUnion fun t => Y t k).card = ∑ t ∈ T, (Y t k).card :=
        card_biUnion (fun t _ u _ ne => disj k t u ne)
      simp_rw [eq,Nat.cast_sum,mul_sum]
      have lim := tendsto_finset_sum T fun t ht => count t (valid t ht)
      simpa only [sub_self] using lim.sub_const (∑ t ∈ T, b t)
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have unif (T : Finset J) : ∀ᶠ k in atTop, (∀ t ∈ T, ok t) →
        dist (a k * ((T.biUnion fun t => Y t k).card:ℝ) - ∑ t ∈ T, b t) 0 < ε := by
      by_cases hv : ∀ t ∈ T, ok t
      · exact (Metric.tendsto_nhds.mp (all T hv) ε he).mono fun _ h _ => h
      exact Eventually.of_forall fun _ h => (hv h).elim
    filter_upwards [eventually_all.mpr unif] with k hk
    rw [part]
    exact hk (S k) (hs k)
  have each (t : J) : ∀ᶠ k in atTop, ok t → (Y t k).Nonempty := by
    by_cases hv : ok t
    · filter_upwards [(count t hv).eventually_const_lt (pos t hv)] with k hk _
      by_contra hn
      simp [not_nonempty_iff_eq_empty.mp hn] at hk
    exact Eventually.of_forall fun _ h => (hv h).elim
  filter_upwards [eventually_all.mpr each] with k hk
  rw [part]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨t,ht,_⟩ := mem_biUnion.mp hi
    exact ⟨t,ht⟩
  rintro ⟨t,ht⟩
  obtain ⟨i,hi⟩ := hk t (hs k t ht)
  exact ⟨i,mem_biUnion.mpr ⟨t,ht,hi⟩⟩

theorem harmonic_atom_signed {J : Type} [Fintype J] (K H : ℕ → ℝ) (W : ι → ℂ)
    (Y : J → ℕ → Finset ι) (S : ℕ → Finset J)
    (disj : ∀ k t u, t ≠ u → Disjoint (Y t k) (Y u k))
    (Φ : ℕ → Finset ι) (part : ∀ k, Φ k = (S k).biUnion fun t => Y t k)
    (nonempty : ∀ᶠ k in atTop, (Φ k).Nonempty ↔ (S k).Nonempty)
    (hit : ∀ t, ∀ φ : ℕ → ℕ, StrictMono φ → (∀ k, t ∈ S (φ k)) →
      1/4 ≤ liminf (fun k => ((harmonicFullEvent K H (Y t) (fun _ => W) (φ k)).card:ℝ) /
        (Y t (φ k)).card) atTop) :
    ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → (∀ᶠ k in atTop, (S (φ k)).Nonempty) →
      1/4 ≤ liminf (fun k => ((harmonicFullEvent K H Φ (fun _ => W) (φ k)).card:ℝ) /
        (Φ (φ k)).card) atTop := by
  have low := (harmonic_union_quarter K H (fun _ => W) S Y
    (fun k t _ u _ => disj k t u) hit).1
  rw [← show Φ = fun k => (S k).biUnion fun t => Y t k from funext part] at low
  refine harmonic_cap_signed_limit Φ (harmonicFullEvent K H Φ (fun _ => W)) (fun _ => filter_subset _ _) (fun k => (S k).Nonempty) ?_
  intro p hp
  obtain ⟨q,hpq,hq⟩ := exists_between hp
  filter_upwards [low q hq,nonempty] with k hk he
  intro h
  have hpos : (0:ℝ) < (Φ k).card := by exact_mod_cast card_pos.mpr (he.mpr h)
  exact (lt_div_iff₀ hpos).mpr ((mul_lt_mul_of_pos_right hpq hpos).trans_le hk)


theorem harmonic_atom_iff {ι₀ : Type} (E : Finset ι₀) (l r : ι₀ → ℕ)
    (adm : ℕ → ι → Prop) (L T : ι₀ → ι → LocalLabel) (s : ℕ → Finset ι)
    (base : ∀ k i, i ∈ s k ↔ adm k i ∧ ∀ w, (L w i).1 = l w)
    (t : HarmonicAtom E l r) (k : ℕ) (i : ι) :
    let z := harmonicAtomPair E l r t
    harmonicOriginal E l (fun w => (z w).1.2) (fun w => some (z w).2.2)
      (fun w => some (z w).1.1) adm L T k i ↔
      i ∈ s k ∧ (fun w : E => (T w i,L w i)) = fun w : E => z w := by
  intro z
  rw [base]
  have orig (w : ι₀) (hw : w ∈ E) : (z w).2.1 = l w := by
    simp [z,harmonicAtomPair,hw]
  constructor
  · rintro ⟨ha,hL,ht⟩
    refine ⟨⟨ha,hL⟩,?_⟩
    funext w
    obtain ⟨h₁,h₂,h₃⟩ := ht w w.property
    exact Prod.ext (Prod.ext (h₃ _ rfl) h₁)
      (Prod.ext ((hL w).trans (orig w w.property).symm) (h₂ _ rfl))
  rintro ⟨⟨ha,hL⟩,ht⟩
  refine ⟨ha,hL,fun w hw => ?_⟩
  have eq : (T w i,L w i) = z w := congrFun ht ⟨w,hw⟩
  dsimp only [harmonicPrescribe]
  rw [← eq]
  exact ⟨rfl,fun _ h => Option.some.inj h,fun _ h => Option.some.inj h⟩

variable [IsTotallyReal F] [Countable F]
variable (E : Finset (FinitePlace F))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (v : InfinitePlace F)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
local notation "I" => Ideal (𝓞 F)
local notation "S₀" => mixedPrimeSet E
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst axisMeas axisInv hHaar
variable (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
attribute [local instance] trace_product_haar
variable (N : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
    (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (D : ∀ w, MixedFamily w (N w))
    (h : ℕ → InfinitePlace F → ℕ) (hh : ∀ k j, 2 ≤ h k j)
    (α : ℕ → ι → FinitePlace F → ℂˣ)
    (adm : ℕ → ι → Prop)
/- Count on the common untwisted level. Incompatible cells do not
need tests, and a single enlarged norm row on its twist suffices. -/
set_option maxHeartbeats 1600000
include v cover axis ha in
theorem harmonic_prescription_union
    (l r : P → ℕ) (twist : ∀ w, (N w).D.Ω → (N w).D.Ω)
    (x : ∀ w, ι → (N w).D.Ω)
    (A Z : ι → ℂ → ℂ) (tw : ι → ι) (inv : Function.Involutive tw)
    (s₀ : ℕ → Finset ι)
    (base : ∀ k i, i ∈ s₀ k ↔ adm k i ∧ ∀ w, ((D w).label (x w i)).1 = l w)
    (ram : ∀ w ∈ E, ∀ y, ∃ z : ℕ,
      ((D w).label (twist w y)).1 ≤ ((D w).label y).1 + r w * (2-z))
    (regular : ∀ k i, adm k i → ∀ w ∈ E, harmonicWeakRegular (N w).D (x w i))
    (Y Ω : HarmonicAtom E l r → ℕ → Finset ι)
    (packet : ∀ t, let z := harmonicAtomPair E l r t
      harmonicIndexedPacket E l (fun w => (z w).1.2) (fun w => some (z w).2.2)
        (fun w => some (z w).1.1) adm
        (fun w i => (D w).label (x w i)) (fun w i => (D w).label (twist w (x w i)))
        A Z tw s₀ (Y t) (Ω t))
    (c₀ : P → ℕ) (δ : ℕ → ℝ) (he : ∀ n, 0 ≤ δ n) (ht : Tendsto δ atTop (𝓝 0))
    (norm : ∀ w ∉ E, (N w).D.μ ((D w).family.levels 0) = 1)
    (a : ℕ → ι → Finset P → ℂ)
    (L : ℝ → ℕ → ι → ℂ → ℂ)
    (models : ∀ᶠ R in atTop, ∀ B : ∀ w ∈ adjointCutoff E R, SpectralTest (N w).D (N w).h,
      let T := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop, harmonicCapShell (adjointCutoff E R) T η ξ s (h k) (hh k)
        (fun w _ => x w) (α k) (L R k) (fun i U => ‖a k i U‖^2)
        (fun i => adm k i ∧ ∀ w ∉ adjointCutoff E R, ((D w).label (x w i)).1 = 0))
    (hK : Tendsto (fun k => ∏ j, 2 * (h k j:ℝ)) atTop atTop)
    (c : ℝ) (q : V → ℝ) (hc : 0 < c) (hq : ∀ j, 0 < q j)
    (C G : ℝ) (f : ℝ → ℝ) (hf : Tendsto f atTop (𝓝 0))
    (rows : ∀ᶠ R in atTop, ∀ᶠ k in atTop,
      let K := ∏ j, 2 * (h k j:ℝ)
      adjointWeightedNormRow E c q C G R K (f K) (fun j => 2*h k j-1) ((s₀ k).image tw) (a k)) :
    let ok := fun t => ∀ w ∈ E, ∃ y, harmonicWeakRegular (N w).D y ∧
      harmonicAtomRule E l r t w (twistPair (D w).label (twist w) y)
    let b := fun t => ∏ w ∈ E, (N w).pl.real {y | harmonicAtomRule E l r t w
      (twistPair (D w).label (twist w) y)}
    let p := fun i (w : E) => ((D w).label (twist w (x w i)),(D w).label (x w i))
    let S := harmonicAtomSubset E l r ok
    let Φ := fun (U : ℕ → Set (E → JointLabel)) k => (s₀ k).filter fun i => p i ∈ U k
    let K := fun k => ∏ j, 2 * (h k j:ℝ)
    let arch := fun k => ∏ j, (-1:ℝ)^(h k j)
    let scale := fun k => adjointFieldConstant c q / (∏ j, (2*(h k j:ℝ)-1))
    (∀ t, ok t → ∀ w n, localTestConclusion (N w).D (D w).label (N w).h
      (twist w) (r w) (c₀ w) (harmonicAtomRule E l r t w) (δ n)) →
    (∀ t, ok t → 0 < b t) ∧
    (∀ U : ℕ → Set (E → JointLabel),
      Tendsto (fun k => scale k * (Φ U k).card - ∑ t ∈ S (U k), b t) atTop (𝓝 0) ∧
      (∀ᶠ k in atTop, (Φ U k).Nonempty ↔ (S (U k)).Nonempty)) ∧
    ∀ (ν : ∀ w : P, Measure (fieldAt w)ˣ) (ρ : Measure ℝˣ)
      [∀ w, (ν w).IsHaarMeasure] [ρ.IsHaarMeasure]
      (μ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ.IsHaarMeasure],
    (∀ w, ν w (Units.val ⁻¹' unitShell w) = 1) →
    μ (mixedIdeleStd F) = (∏ _v : V, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)) →
    ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2) →
    ∀ u : Set (AdeleRing (𝓞 F) F)ˣ, IsAddFundamentalDomain (Additive Fˣ) u μ →
    (∀ t, ok t → ∀ᶠ k in atTop, arch k * (∏ w ∈ E, labelSign (harmonicAtomPair E l r t w).1.2) = 1 → ∀ i ∈ Ω t k, Differentiable ℂ (Z i) ∧
      ∃ a₁ a₂ : P → ℂ, harmonicFullRay a₁ a₂ (Z i) ∧
      (∀ w ∉ E, ‖(α k i w:ℂ)‖ = 1 ∧ a₁ w + a₂ w = (α k i w:ℂ)+(α k i w:ℂ)⁻¹ ∧ a₁ w * a₂ w = 1) ∧
      (∀ w ∈ E, ‖a₁ w‖ ≤ 1 ∧ ‖a₂ w‖ ≤ 1)) →
    ∀ H : ℕ → ℝ, Tendsto H atTop atTop →
    ∀ U : ℕ → Finset (P → Option Bool × Option Bool × Option ℕ),
    let active := fun k => {z : E → JointLabel | z ∈ harmonicRegion E (U k) ∧
      arch k * (∏ w : E, labelSign (z w).1.2) = 1}
    let T := harmonicFullEvent K H (Φ active) (fun _ i => A i (1/2))
    ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → (∀ᶠ k in atTop, (S (active (φ k))).Nonempty) →
      1/4 ≤ liminf (fun k => ((T (φ k)).card:ℝ) / (Φ active (φ k)).card) atTop := by
  intro ok b p S Φ K arch scale tests
  have sub (t) (k) : Ω t k ⊆ (s₀ k).image tw := by
    intro i hi
    have eq := inv i
    have hj := ((packet t).2.2.1 k (tw i)).mpr (by rw [eq]; exact hi)
    exact mem_image.mpr ⟨tw i,((packet t).2.2.2.2.1 k).1 hj,eq⟩
  have valid (k t) (hy : (Y t k).Nonempty) : ok t := by
    obtain ⟨i,hi⟩ := hy
    have hh' := ((packet t).2.1 k (tw i)).mp (((packet t).2.2.1 k i).mp hi)
    exact fun w hw => ⟨x w (tw i),regular k _ hh'.1 w hw,hh'.2 w⟩
  have part (k) := harmonic_atom_partition E l r (s₀ k) p
    (fun i hi w => ⟨((base k i).mp hi).2 w,ram w w.property (x w i)⟩) (fun t => Y t k)
    (fun t i => ((packet t).1 k i).trans (harmonic_atom_iff E l r adm
      (fun w i => (D w).label (x w i)) (fun w i => (D w).label (twist w (x w i)))
      s₀ base t k i)) ok (valid k)
  have atom (t) (ht' : ok t) :=
    harmonic_ordinary_cap E η v cover ξ s axis ha N D h hh α adm l
      (fun w => (harmonicAtomPair E l r t w).1.2)
      (fun w => some (harmonicAtomPair E l r t w).2.2)
      (fun w => some (harmonicAtomPair E l r t w).1.1)
      twist r c₀ δ he ht (tests t ht') norm ht' x A Z tw s₀ (Y t) (Ω t) (packet t)
      a L models hK c q hc hq C G f hf
      (rows.mono fun _ r' => r'.mono fun k hrow => harmonic_atom_row hrow (sub t k))
  have pos (t) (ht' : ok t) : 0 < b t := (atom t ht').1
  have total (U : ℕ → Set (E → JointLabel)) :=
    harmonic_atom_totals Y ok b scale pos (fun t h => (atom t h).2.1)
      (fun k => (part k).1) (fun k => S (U k))
      (fun _ _ ht' => (harmonic_atom_mem E l r ht').1) (Φ U) (fun k => (part k).2 (U k))
  refine ⟨pos,total,?_⟩
  intro ν ρ _ _ μ _ mass hm hρ u hu full H hH U active T
  refine harmonic_atom_signed K H (fun i => A i (1/2)) Y (fun k => S (active k))
    (fun k => (part k).1) (Φ active) (fun k => (part k).2 (active k)) (total active).2 ?_
  intro t φ hφ hact
  have hok : ok t := (harmonic_atom_mem E l r (hact 0)).1
  have hit := (atom t hok).2.2.2 ν ρ μ mass hm hρ u hu (full t hok) H hH
  refine hit.2 φ hφ.tendsto_atTop (Eventually.of_forall fun k => ?_)
  rw [← prod_coe_sort E]
  exact (harmonic_atom_mem E l r (hact k)).2.2

end QuadraticTwists.Hilbert.Hecke
