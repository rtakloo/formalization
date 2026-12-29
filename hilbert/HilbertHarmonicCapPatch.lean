import HilbertHarmonicCoefficientChoice

/-! §28, lines 6687–6694. Transfer the common coefficient system
to a prescribed carrier. At the harmonic end compare one actual
active occurrence at the endpoint. At the adjoint end retain the
whole comparison function on the selected indices, including
the base and every intermediate deletion. -/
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
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] trace_product_haar trace_product_right
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
variable (E : Finset (FinitePlace F))
  (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (v : InfinitePlace F)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    {ι : Type}

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
local notation "S₀" => mixedPrimeSet E
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst axisMeas axisInv hHaar
variable (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)

def harmonicCapPatch (Y : ℕ → Finset ι) (a b : ℕ → ι → Finset P → ℂ)
    (k : ℕ) (i : ι) := if i ∈ Y k then b k i else a k i

omit [ξ.IsAddHaarMeasure] [ξ.Regular] in
/-- Equality is needed only on admissible indices with nonvanishing
test product, and only at this deletion set. Keep every witness
of the shell, including its exact occurrence criterion. -/
theorem harmonic_shell_replace (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    (component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω)
    (α : ι → P → ℂˣ) (Lfin : ι → ℂ → ℂ) (adm : ι → Prop)
    (a b : ι → Finset P → ℝ)
    (shell : harmonicCapShell E L η ξ s h hh component α Lfin a adm)
    (eq : ∀ i, adm i → (∀ w : E, (L w.val w.property).B.A
        (component w.val w.property i) ≠ 0) → b i E = a i E) :
    harmonicCapShell E L η ξ s h hh component α Lfin b adm := by
  obtain ⟨p,A,vol,support,mem,irr,cusp,inc,M,pow,reg,law,low,exh,data,coeff⟩ := shell
  refine ⟨p,A,vol,support,mem,irr,cusp,inc,M,pow,reg,law,low,exh,data,?_⟩
  intro reps ev φ ρ i hi hn
  refine (eq i ((mem i).mp hi).1 ?_).trans (coeff reps i hi hn)
  intro w
  have hw := Finset.prod_ne_zero_iff.mp hn w.val w.property
  rwa [dif_pos w.property] at hw

omit [Countable F] [IsTotallyReal F] in
theorem harmonic_patch_joint {Λ : Type} {level : P → ℝ} {cuspidal : Λ → Prop}
    {central : Λ → ℝ → ℂ} {conduct : Λ → ℝ} {full : Λ → ℂ → ℂ}
    {c H J B W R : ℝ} {q : V → ℝ} {h : V → ℕ} {Y : Finset ι}
    {a b : ι → Finset P → ℂ}
    (row : adjointJointInput E level cuspidal central conduct full c q H J B W R h Y a)
    (eq : ∀ i ∈ Y, b i = a i) :
    adjointJointInput E level cuspidal central conduct full c q H J B W R h Y b := by
  obtain ⟨τ,d,T,σ,g,Z,p,m,Χ,U,X,lift,tw,β,norms,sub,major,ww,hu,hx,fib,data⟩ := row
  refine ⟨τ,d,T,σ,g,Z,p,m,Χ,U,X,lift,tw,β,?_,sub,?_,ww,hu,hx,fib,data⟩
  · intro i hi
    rw [eq i hi]
    exact norms i hi
  intro i hi
  have h₀ := major i hi
  by_cases hy : i ∈ Y
  · simp only [if_pos hy,adjointWeightedMass,eq i hy] at h₀ ⊢
    exact h₀
  simpa only [if_neg hy] using h₀

omit [Countable F] [IsTotallyReal F] in
theorem harmonic_patch_sieve {K C D : ℝ} {Y : Finset ι}
    {a b : ι → ℝ} {α : ι → P → ℂˣ}
    (sv : adjointCommonBounds E K C D Y a α)
    (eq : ∀ i ∈ Y, b i = a i) :
    adjointCommonBounds E K C D Y b α := by
  obtain ⟨pos,total,bound,sieve,small⟩ := sv
  have prodEq (U : Finset ι) (hu : U ⊆ Y) (f : ι → ℝ) :
      ∑ i ∈ U, b i * f i = ∑ i ∈ U, a i * f i :=
    Finset.sum_congr rfl fun i hi => by rw [eq i (hu hi)]
  refine ⟨fun i hi => (pos i hi).trans_eq (eq i hi).symm,
    (Finset.sum_congr rfl eq).trans_le total,
    fun i hi => (eq i hi).trans_le (bound i hi),?_,?_⟩
  · intro U hu y
    exact (prodEq Y (Finset.Subset.refl _) _).trans_le (sieve U hu y)
  intro X hx H card M
  obtain ⟨mass,norm⟩ := small X hx H card
  refine ⟨(Finset.sum_congr rfl (fun i hi => eq i (hx hi))).trans_le mass,?_⟩
  intro U hu y
  rw [prodEq X hx]
  exact norm U hu y

omit [Countable F] [IsTotallyReal F] in
theorem harmonic_patch_weighted {c C D R K f : ℝ} {q : V → ℝ} {n : V → ℕ}
    {Y : Finset ι} {a b : ι → Finset P → ℂ}
    (row : adjointWeightedNormRow E c q C D R K f n Y a)
    (eq : ∀ i ∈ Y, b i = a i) :
    adjointWeightedNormRow E c q C D R K f n Y b := by
  obtain ⟨he,hk,τ,d,T,σ,A,g,B,J,hn,sv,short⟩ := row
  have hm (i) (hi : i ∈ Y) :
      adjointWeightedMass n b E i = adjointWeightedMass n a E i := by
    rw [adjointWeightedMass,adjointWeightedMass,eq i hi]
  refine ⟨he,hk,τ,d,T,σ,A,g,B,J,?_,harmonic_patch_sieve E sv hm,?_⟩
  · intro U hu ht i hi
    rw [eq i hi]
    exact hn U hu ht i hi
  exact (Finset.sum_congr rfl (fun i hi => by rw [hm i hi])).trans_le short

attribute [local instance] projMeas projBorel

variable (N : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
    (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (x : ∀ w, ι → (N w).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (α₀ : ℕ → ι → FinitePlace F → ℂˣ)
    (W : ℕ → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (block : ℕ → ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
variable (D : ∀ w, MixedFamily w (N w)) (hh : ∀ k j, 2 ≤ H k j)
  (adm : ℕ → ι → Prop) (L₀ : ℕ → ι → ℂ → ℂ)

/- Only the actual endpoint E is used in this theorem. The left
side compares one witness when a line occurs. The right side gives
existence and agreement with every witness, uniformly at each
fixed conductor bound. -/
include v cover axis ha in
theorem harmonic_patch_endpoint
    (a b : ℕ → ι → Finset P → ℂ) (Y : ℕ → Finset ι)
    (models : ∀ B : ∀ w ∈ E, SpectralTest (N w).D (N w).h,
      let T := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop, harmonicCapShell E T η ξ s (H k) (hh k)
        (fun w _ => x w) (α₀ k) (L₀ k) (fun i U => ‖a k i U‖^2) (adm k))
    (zero : ∀ k i, (¬ ∃ z, harmonicCoefficientAt η ξ s N x H α₀ W block k i E z) → a k i E = 0)
    (eq : ∀ k i z, harmonicCoefficientAt η ξ s N x H α₀ W block k i E z →
        ‖a k i E‖^2 = ‖z‖^2) :
    let occ := fun k i => harmonicCoefficientAt η ξ s N x H α₀ W block k i E
    (∀ B : ∀ w ∈ E, SpectralTest (N w).D (N w).h,
      ∀ᶠ k in atTop, ∀ i ∈ Y k, adm k i →
        (∀ w : E, (B w.val w.property).A (x w i) ≠ 0) →
        (∃ z, occ k i z) → ∃ z, occ k i z ∧ ‖b k i E‖^2 = ‖z‖^2) ↔
    (∀ r : ℕ, ∀ᶠ k in atTop, ∀ i ∈ Y k, adm k i →
      (∀ w : E, ((D w).label (x w i)).1 ≤ r) →
      (∃ z, occ k i z) ∧ 0 < ‖b k i E‖^2 ∧
        ∀ z, occ k i z → ‖b k i E‖^2 = ‖z‖^2) := by
  intro occ
  constructor
  · intro endpoint r
    choose U hu using fun w : P => harmonic_packet_cutoff w (N w) (D w)
      (mixed_trace_exact w) 0 r
    let T := fun w (_ : w ∈ E) => { N w with B := U w }
    let DT : ∀ w hw, MixedFamily w (T w hw) := fun w _ =>
      ⟨(D w).label,(D w).x,(D w).family,(D w).unram⟩
    filter_upwards [models (fun w _ => U w),endpoint (fun w _ => U w)] with k hk cmp
    intro i hi had bound
    have active (w : E) : (U w).A (x w i) ≠ 0 := by
      rw [hu,if_pos]
      · exact one_ne_zero
      simpa only [mul_zero,add_zero] using (bound w).trans (le_max_right 2 r)
    obtain ⟨_,p,_,hp⟩ := harmonic_cap_shell E T η v cover ξ s axis ha DT (H k) (hh k)
      (fun w _ => x w) (α₀ k) (L₀ k) (fun i U => ‖a k i U‖^2) (adm k) hk
    have pos : 0 < ‖a k i E‖^2 := ((hp i active).2 ((hp i active).1.mpr had)).1
    have ex : ∃ z, occ k i z := by
      by_contra hn
      simp [zero k i hn] at pos
    obtain ⟨z,hz,he⟩ := cmp i hi had active ex
    have ba := he.trans (eq k i z hz).symm
    exact ⟨ex,pos.trans_eq ba.symm,fun y hy => ba.trans (eq k i y hy)⟩
  intro bounded B
  let D' : ∀ w hw, MixedFamily w ({ N w with B := B w hw }) := fun w _ =>
    ⟨(D w).label,(D w).x,(D w).family,(D w).unram⟩
  obtain ⟨k,hk⟩ := (models B).exists
  obtain ⟨r,hr⟩ := (harmonic_cap_shell E (fun w hw => { N w with B := B w hw }) η
    v cover ξ s axis ha D' (H k) (hh k) (fun w _ => x w) (α₀ k) (L₀ k)
    (fun i U => ‖a k i U‖^2) (adm k) hk).1
  filter_upwards [bounded (Finset.univ.sup r)] with j h
  intro i hi had active ex
  obtain ⟨z,hz⟩ := ex
  exact ⟨z,hz,(h i hi had (fun w => (hr w _ (active w)).trans
    (Finset.le_sup (f:=r) (Finset.mem_univ w)))).2.2 z hz⟩


/- The input 'chosen' is the conclusion of harmonic_chosen_models.
Select a single background coefficient before choosing the carrier
and its replacement. The comparison can depend on the test through
the active indices and the onset in weight, but the replacement
itself cannot depend on the test or cutoff. -/
set_option maxHeartbeats 1300000 in
include v cover axis ha in
theorem harmonic_patch_models (L₁ : ℝ → ℕ → ι → ℂ → ℂ)
    (chosen :
    let occ := harmonicCoefficientAt η ξ s N x H α₀ W block
    ∃ a : ℕ → ι → Finset P → ℂ,
    (∀ k i U, (∃ z, occ k i U z) → occ k i U (a k i U)) ∧
    (∀ k i U, (¬ ∃ z, occ k i U z) → a k i U = 0) ∧
    (∀ k i U z, occ k i U z → ‖a k i U‖^2 = ‖z‖^2) ∧
    ∀ᶠ R in atTop, ∀ B : ∀ w ∈ adjointCutoff E R, SpectralTest (N w).D (N w).h,
      let T := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop, harmonicCapShell (adjointCutoff E R) T η ξ s (H k) (hh k)
        (fun w _ => x w) (α₀ k) (L₁ R k) (fun i U => ‖a k i U‖^2)
        (fun i => adm k i ∧ ∀ w ∉ adjointCutoff E R, ((D w).label (x w i)).1 = 0)) :
    let occ := harmonicCoefficientAt η ξ s N x H α₀ W block
    ∃ a : ℕ → ι → Finset P → ℂ,
    (∀ k i U, (∃ z, occ k i U z) → occ k i U (a k i U)) ∧
    (∀ k i U, (¬ ∃ z, occ k i U z) → a k i U = 0) ∧
    (∀ k i U z, occ k i U z → ‖a k i U‖^2 = ‖z‖^2) ∧
    ∀ (Y : ℕ → Finset ι) (b : ℕ → ι → Finset P → ℂ),
    let d := harmonicCapPatch Y a b
    (∀ᶠ R in atTop, ∀ B : ∀ w ∈ adjointCutoff E R, SpectralTest (N w).D (N w).h,
      let U := adjointCutoff E R
      ∀ᶠ k in atTop, ∀ i ∈ Y k, adm k i → (∀ w ∉ U, ((D w).label (x w i)).1 = 0) →
        (∀ w : U, (B w.val w.property).A (x w i) ≠ 0) →
        (∃ z, occ k i U z) → ∃ z, occ k i U z ∧ ‖b k i U‖^2 = ‖z‖^2) →
    (∀ k i, i ∉ Y k → d k i = a k i) ∧
    (∀ k i, i ∈ Y k → d k i = b k i) ∧
    (∀ᶠ R in atTop, ∀ B : ∀ w ∈ adjointCutoff E R, SpectralTest (N w).D (N w).h,
      let T := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop, harmonicCapShell (adjointCutoff E R) T η ξ s (H k) (hh k)
        (fun w _ => x w) (α₀ k) (L₁ R k) (fun i U => ‖d k i U‖^2)
        (fun i => adm k i ∧ ∀ w ∉ adjointCutoff E R, ((D w).label (x w i)).1 = 0)) ∧
    (∀ᶠ R in atTop, let U := adjointCutoff E R
      ∀ r : ℕ, ∀ᶠ k in atTop, ∀ i ∈ Y k, adm k i →
        (∀ w ∉ U, ((D w).label (x w i)).1 = 0) →
        (∀ w : U, ((D w).label (x w i)).1 ≤ r) →
        occ k i U (a k i U) ∧ 0 < ‖d k i U‖^2 ∧
          ∀ z, occ k i U z → ‖d k i U‖^2 = ‖z‖^2) ∧
    ∀ (Z : ℕ → Finset ι), (∀ᶠ k in atTop, Z k ⊆ Y k) →
    ∀ (c : ℝ) (q : V → ℝ) (C G : ℝ) (f : ℝ → ℝ),
    (∀ᶠ R in atTop, ∀ᶠ k in atTop, let K := ∏ j, 2*(H k j:ℝ)
      adjointWeightedNormRow E c q C G R K (f K) (fun j => 2*H k j-1) (Z k) (b k)) →
    ∀ᶠ R in atTop, ∀ᶠ k in atTop, let K := ∏ j, 2*(H k j:ℝ)
      adjointWeightedNormRow E c q C G R K (f K) (fun j => 2*H k j-1) (Z k) (d k) := by
  intro occ
  obtain ⟨a,sel,zero,eq,models⟩ := chosen
  refine ⟨a,sel,zero,eq,?_⟩
  intro Y b d endpoint
  have out (k i) (hi : i ∉ Y k) : d k i = a k i := if_neg hi
  have onY (k i) (hi : i ∈ Y k) : d k i = b k i := if_pos hi
  have hcover (R : ℝ) (w : P) (hw : w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F)) :
      w ∈ adjointCutoff E R := Finset.mem_union_left _ (cover w hw)
  let active := fun (R : ℝ) k i => adm k i ∧
    ∀ w ∉ adjointCutoff E R, ((D w).label (x w i)).1 = 0
  have bounded : ∀ᶠ R in atTop, let U := adjointCutoff E R
      ∀ r : ℕ, ∀ᶠ k in atTop, ∀ i ∈ Y k, active R k i →
        (∀ w : U, ((D w).label (x w i)).1 ≤ r) →
        occ k i U (a k i U) ∧ 0 < ‖d k i U‖^2 ∧
          ∀ z, occ k i U z → ‖d k i U‖^2 = ‖z‖^2 := by
    filter_upwards [models,endpoint] with R model matchAt
    intro U r
    have h := (harmonic_patch_endpoint U η v (hcover R) ξ s axis ha N x H α₀ W block
      D hh (active R) (L₁ R) a b Y model (fun k i => zero k i U)
      (fun k i => eq k i U)).mp (fun B =>
        (matchAt B).mono fun k cmp i hi hi' => cmp i hi hi'.1 hi'.2)
    filter_upwards [h r] with k hk
    intro i hi hi' hr
    obtain ⟨ex,hp,hz⟩ := hk i hi hi' hr
    rw [onY k i hi]
    exact ⟨sel k i U ex,hp,hz⟩
  refine ⟨out,onY,?_,?_,?_⟩
  · filter_upwards [models,bounded] with R model hb
    intro B T
    let U := adjointCutoff E R
    let DT : ∀ w hw, MixedFamily w (T w hw) := fun w _ =>
      ⟨(D w).label,(D w).x,(D w).family,(D w).unram⟩
    obtain ⟨j,hj⟩ := (model B).exists
    obtain ⟨r,hr⟩ := (harmonic_cap_shell U T η v (hcover R) ξ s axis ha DT (H j) (hh j)
      (fun w _ => x w) (α₀ j) (L₁ R j) (fun i U => ‖a j i U‖^2) (active R j) hj).1
    filter_upwards [model B,hb (Finset.univ.sup r)] with k hk h
    refine harmonic_shell_replace U T η ξ s (H k) (hh k) (fun w _ => x w) (α₀ k)
      (L₁ R k) (active R k) (fun i U => ‖a k i U‖^2) _ hk ?_
    intro i had hn
    by_cases hi : i ∈ Y k
    · have h' := h i hi had (fun w => (hr w _ (hn w)).trans
        (Finset.le_sup (f:=r) (Finset.mem_univ w)))
      exact h'.2.2 _ h'.1
    rw [out k i hi]
  · filter_upwards [bounded] with R h
    intro U r
    exact (h r).mono fun _ hk i hi had hsp => hk i hi ⟨had,hsp⟩
  intro Z sub c q C G f rows
  filter_upwards [rows] with R hr
  filter_upwards [hr,sub] with k row hsub
  exact harmonic_patch_weighted E row (fun i hi => onY k i (hsub hi))

end QuadraticTwists.Hilbert.Hecke
