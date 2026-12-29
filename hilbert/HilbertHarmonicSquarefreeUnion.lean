import HilbertHarmonicPrescriptionUnion
import HilbertAdjointPatternCounts

/-! §30, lines 7047–7060. Match original squarefree patterns to
twisted packets with a single common ambient norm row. The only
determinant change required for equal mass is local at one coordinate.
The archimedean sign may vary with every index. -/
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
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 45000
open Finset
variable {ι : Type}

def squarefreeUnit (b : Bool) : ℤˣ := if b then 1 else -1
def squarefreeBool (u : ℤˣ) : Bool := decide (u = 1)

theorem squarefree_unit_bool (e : ℤˣ) : squarefreeUnit (squarefreeBool e) = e := by
  rcases Int.units_eq_one_or e with h|h <;> rw [h] <;> decide

theorem squarefree_label (b : Bool) (e : ℤˣ) :
    labelSign b = ((e:ℤ):ℝ) ↔ b = squarefreeBool e := by
  rcases Int.units_eq_one_or e with h|h <;> rw [h] <;> cases b <;>
    norm_num [labelSign,squarefreeBool]

section Index
variable {P S : Type} [Fintype S] (E : Finset P) (w : S → P)
    (inj : Function.Injective w) (inside : ∀ p, w p ∈ E) (σ : P → ℤˣ)

/-- σ gives the fixed twisted label off the pattern primes, and
the twisting character on the pattern primes. -/
def squarefreeSigns (e : S → ℤˣ) (v : P) :=
  squarefreeBool (σ v * Function.extend w e (fun _ => 1) v)

include inj inside in
theorem squarefree_phase {V : Type} [Fintype V] (h : V → ℕ) (e : S → ℤˣ)
    (he : ((∏ j, (-1:ℤˣ)^(h j)) * ∏ v ∈ E, σ v) * ∏ p, e p = 1) :
    (∏ j, (-1:ℝ)^(h j)) * (∏ v ∈ E, labelSign (squarefreeSigns w σ e v)) = 1 := by
  let f := Function.extend w e (fun _ => 1)
  have eq : ∏ v ∈ E, f v = ∏ p, e p := by
    have sub : univ.image w ⊆ E := by
      intro v hv
      obtain ⟨p,_,rfl⟩ := mem_image.mp hv
      exact inside p
    rw [← prod_subset sub (f:=f) (fun v _ hv =>
      Function.extend_apply' _ _ _ (fun ⟨p,hp⟩ => hv (mem_image.mpr ⟨p,mem_univ _,hp⟩))),
      prod_image inj.injOn]
    exact prod_congr rfl fun p _ => inj.extend_apply _ _ _
  have h1 : (∏ j, (-1:ℤˣ)^(h j)) * (∏ v ∈ E, σ v * f v) = 1 := by
    rw [prod_mul_distrib,eq,← mul_assoc]
    exact he
  let m := (Int.castRingHom ℝ).toMonoidHom.comp (Units.coeHom ℤ)
  have hm (v) : labelSign (squarefreeSigns w σ e v) = m (σ v * f v) :=
    (squarefree_label _ _).mpr rfl
  simp_rw [hm]
  rw [← map_prod]
  have hm' : m (-1) = -1 := by simp [m]
  simpa only [map_mul,map_prod,map_pow,map_one,hm'] using congrArg m h1

include inj inside in
theorem squarefree_pattern_iff (L : P → Bool) (e : S → ℤˣ)
    (away : ∀ v ∈ E, v ∉ Set.range w → L v = squarefreeBool (σ v))
    (lab : S → ℤˣ) (atp : ∀ p, L (w p) = squarefreeBool (σ (w p) * lab p)) :
    (∀ v ∈ E, L v = squarefreeSigns w σ e v) ↔ lab = e := by
  constructor
  · intro h
    funext p
    have eq := (atp p).symm.trans (h _ (inside p))
    rw [squarefreeSigns,inj.extend_apply] at eq
    exact mul_left_cancel (by simpa only [squarefree_unit_bool] using congrArg squarefreeUnit eq :
      σ (w p) * lab p = σ (w p) * e p)
  rintro rfl v hv
  by_cases h : v ∈ Set.range w
  · obtain ⟨p,rfl⟩ := h
    rw [squarefreeSigns,inj.extend_apply,atp]
  rw [away v hv h,squarefreeSigns,Function.extend_apply' _ _ _ h,mul_one]

end Index

variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F

section Steinberg
attribute [local instance] localMeas localBorel localProper
variable (v : FinitePlace F) {τ : fieldAt v → ℂ} {d : ℕ} (L : TracePlace v τ d)
    (D : MixedFamily v L) (act : ℤˣ → L.D.Ω → L.D.Ω) (St : L.D.Ω)
    (one : ∀ x, act 1 x = x)
    (mul : ∀ a b x, act a (act b x) = act (a*b) x)
    (stein : ∀ e x, twistSignLabel e (D.label x) ↔ x = act (-e) St)

include one mul stein in
theorem squarefree_local_sign (a : ℤˣ) (x) (level : (D.label x).1 = 1) :
    (D.label (act a x)).2 = squarefreeBool (a * squarefreeUnit (D.label x).2) := by
  let e := squarefreeUnit (D.label x).2
  have hx : x ∈ twistSignSet v L D act a (a*e) := by
    rw [twist_sign_set_eq v L D act St one mul stein,← mul_assoc,Int.units_mul_self,one_mul]
    refine ⟨level,?_⟩
    unfold e
    cases (D.label x).2 <;> norm_num [squarefreeUnit,labelSign]
  exact (squarefree_label _ _).mp hx.2

include one mul stein in
theorem squarefree_local_set (E : Finset (FinitePlace F)) (hv : v ∈ E) (l : FinitePlace F → ℕ) (hl : l v = 1)
    (a e : ℤˣ) (sg : FinitePlace F → Bool) (hs : sg v = squarefreeBool (a * e)) :
    {x | harmonicJointRule E l sg (fun _ => none) (fun _ => none) v
      (twistPair D.label (act a) x)} = twistSignSet v L D act a e := by
  ext x
  simp only [Set.mem_setOf_eq,harmonicJointRule,if_pos hv,twistPair,harmonicPrescribe,
    hl,hs,reduceCtorEq,false_implies,implies_true,and_true]
  constructor
  · rintro ⟨hx,h⟩
    rw [twist_sign_set_eq v L D act St one mul stein]
    have hy : x ∈ twistSignSet v L D act a (squarefreeUnit (D.label (act a x)).2) := by
      refine ⟨hx,?_⟩
      cases (D.label (act a x)).2 <;> norm_num [squarefreeUnit,labelSign]
    rw [twist_sign_set_eq v L D act St one mul stein] at hy
    exact ⟨hy.1,(squarefree_label _ _).mpr h⟩
  intro h
  refine ⟨h.1,?_⟩
  rw [twist_sign_set_eq v L D act St one mul stein] at h
  exact (squarefree_label _ _).mp h.2

end Steinberg

/-- At the selected coordinate, identify the actual joint-label
set, undoing the fixed local character before using inversion. -/
theorem squarefree_product_flip {S : Type} (E : Finset P) (l : P → ℕ)
    (w : S → P) (inj : Function.Injective w) (σ : P → ℤˣ)
    (N : ∀ u : P, TracePlace u (mixedTraceChar u) (localExponent (differentIdeal ℤ (𝓞 F)) u))
    (D : ∀ u, MixedFamily u (N u)) (twist : ∀ u, (N u).D.Ω → (N u).D.Ω)
    (p : S) (hw : w p ∈ E) (hl : l (w p) = 1)
    (act : ℤˣ → (N (w p)).D.Ω → (N (w p)).D.Ω) (St : (N (w p)).D.Ω)
    (one : ∀ z, act 1 z = z) (mul : ∀ a b z, act a (act b z) = act (a*b) z)
    (stein : ∀ e z, twistSignLabel e ((D (w p)).label z) ↔ z = act (-e) St)
    (unram : twist (w p) = act (σ (w p)))
    (unused : ∀ z, ((D (w p)).label z).1 ≠ 0 → (D (w p)).x z = 0)
    (U : ∀ z, (N (w p)).D.X z ≃ₗᵢ[ℂ] (N (w p)).D.X (act (-1) z))
    (inter : ∀ z (m : InvertibleAt (w p)) y,
      (N (w p)).D.ρ (act (-1) z) ((N (w p)).H.e (projAt (w p) m)) (U z y) =
        twistUnramified (w p) m.val.det • U z ((N (w p)).D.ρ z ((N (w p)).H.e (projAt (w p) m)) y)) :
    let b := fun e => ∏ u ∈ E, (N u).pl.real {z |
      harmonicJointRule E l (squarefreeSigns w σ e) (fun _ => none) (fun _ => none) u
        (twistPair (D u).label (twist u) z)}
    ∀ e, b (Function.update e p (-e p)) = b e := by
  intro b e
  refine prod_congr rfl fun u hu => ?_
  by_cases h : u = w p
  · subst u
    have eq (t : S → ℤˣ) : squarefreeSigns w σ t (w p) = squarefreeBool (σ (w p)*t p) := by
      rw [squarefreeSigns,inj.extend_apply]
    have sets (t : S → ℤˣ) := squarefree_local_set (w p) (N (w p)) (D (w p)) act St
      one mul stein E hw l hl (σ (w p)) (t p) _ (eq t)
    rw [unram,sets,sets,Function.update_self]
    exact twist_steinberg_mass (w p) (N (w p)) (D (w p)) (mixed_trace_exact _)
      unused act St one mul stein _ _ U inter
  have eq : squarefreeSigns w σ (Function.update e p (-e p)) u = squarefreeSigns w σ e u := by
    unfold squarefreeSigns
    by_cases h' : u ∈ Set.range w
    · obtain ⟨j,rfl⟩ := h'
      rw [inj.extend_apply,inj.extend_apply,Function.update_of_ne (fun he => h (congrArg w he))]
    rw [Function.extend_apply' _ _ _ h',Function.extend_apply' _ _ _ h']
  simp only [harmonicJointRule,if_pos hu,harmonicPrescribe,eq]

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
variable {M : ℕ} {d₀ : ℤ}
local notation "S" => patternPrimes M d₀

set_option maxHeartbeats 2400000
include v cover axis ha in
theorem harmonic_squarefree_union
    (hN : 1 < ∏ p ∈ patternPrimes M d₀, p)
    (l : P → ℕ) (w : S → P) (inj : Function.Injective w)
    (inside : ∀ p, w p ∈ E) (level : ∀ p, l (w p) = 1)
    (σ : P → ℤˣ) (twist : ∀ u, (N u).D.Ω → (N u).D.Ω)
    (act : ∀ p : S, ℤˣ → (N (w p)).D.Ω → (N (w p)).D.Ω)
    (St : ∀ p : S, (N (w p)).D.Ω)
    (one : ∀ p z, act p 1 z = z) (mul : ∀ p a b z, act p a (act p b z) = act p (a*b) z)
    (stein : ∀ p e z, twistSignLabel e ((D (w p)).label z) ↔ z = act p (-e) (St p))
    (unram : ∀ p, twist (w p) = act p (σ (w p)))
    (unused : ∀ p z, ((D (w p)).label z).1 ≠ 0 → (D (w p)).x z = 0)
    (U : ∀ p z, (N (w p)).D.X z ≃ₗᵢ[ℂ] (N (w p)).D.X (act p (-1) z))
    (inter : ∀ p z (m : InvertibleAt (w p)) y,
      (N (w p)).D.ρ (act p (-1) z) ((N (w p)).H.e (projAt (w p) m)) (U p z y) =
        twistUnramified (w p) m.val.det • U p z ((N (w p)).D.ρ z ((N (w p)).H.e (projAt (w p) m)) y))
    (r c₀ : P → ℕ) (δ : ℕ → ℝ) (he : ∀ n, 0 ≤ δ n) (ht : Tendsto δ atTop (𝓝 0))
    (tests : ∀ e u n, localTestConclusion (N u).D (D u).label (N u).h
      (twist u) (r u) (c₀ u)
      (harmonicJointRule E l (squarefreeSigns w σ e) (fun _ => none) (fun _ => none) u) (δ n))
    (norm : ∀ u ∉ E, (N u).D.μ ((D u).family.levels 0) = 1)
    (compat : ∀ e, ∀ u ∈ E, ∃ x, harmonicWeakRegular (N u).D x ∧
      harmonicJointRule E l (squarefreeSigns w σ e) (fun _ => none) (fun _ => none) u
        (twistPair (D u).label (twist u) x))
    (x : ∀ w, ι → (N w).D.Ω)
    (A Z : ι → ℂ → ℂ) (tw : ι → ι) (inv : Function.Involutive tw)
    (s₀ : ℕ → Finset ι) (Y Ω : (S → ℤˣ) → ℕ → Finset ι)
    (base : ∀ k i, i ∈ s₀ k ↔ adm k i ∧ ∀ u, ((D u).label (x u i)).1 = l u)
    (away : ∀ k, ∀ i ∈ s₀ k, ∀ u ∈ E, u ∉ Set.range w →
      ((D u).label (twist u (x u i))).2 = squarefreeBool (σ u))
    (packet : ∀ e, harmonicIndexedPacket E l (squarefreeSigns w σ e)
      (fun _ => none) (fun _ => none) adm
      (fun u i => (D u).label (x u i)) (fun u i => (D u).label (twist u (x u i)))
      A Z tw s₀ (Y e) (Ω e))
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
    let K := fun k => ∏ j, 2 * (h k j:ℝ)
    let lab := fun (_ : ℕ) i p => squarefreeUnit ((D (w p)).label (x (w p) i)).2
    let root := fun k => (∏ j, (-1:ℤˣ)^(h k j)) * ∏ u ∈ E, σ u
    let scale := fun k => adjointFieldConstant c q / ∏ j, (2*(h k j:ℝ)-1)
    let b := fun e => ∏ u ∈ E, (N u).pl.real {z |
      harmonicJointRule E l (squarefreeSigns w σ e) (fun _ => none) (fun _ => none) u
        (twistPair (D u).label (twist u) z)}
    (∀ e, 0 < b e ∧ Tendsto (fun k => scale k * (patternRow s₀ lab e k).card) atTop (𝓝 (b e))) ∧
    Tendsto (fun k => (((s₀ k).filter fun i => root k * ∏ p, lab k i p = 1).card:ℝ) /
      (s₀ k).card) atTop (𝓝 (1/2)) ∧
    ∀ (ν : ∀ w : P, Measure (fieldAt w)ˣ) (ρ : Measure ℝˣ)
      [∀ w, (ν w).IsHaarMeasure] [ρ.IsHaarMeasure]
      (μ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ.IsHaarMeasure],
    (∀ w, ν w (Units.val ⁻¹' unitShell w) = 1) →
    μ (mixedIdeleStd F) = (∏ _v : V, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)) →
    ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2) →
    ∀ u : Set (AdeleRing (𝓞 F) F)ˣ, IsAddFundamentalDomain (Additive Fˣ) u μ →
    (∀ e, ∀ᶠ k in atTop, ((∏ j, (-1:ℝ)^(h k j)) * ∏ u ∈ E, labelSign (squarefreeSigns w σ e u)) = 1 → ∀ i ∈ Ω e k, Differentiable ℂ (Z i) ∧
      ∃ a₁ a₂ : P → ℂ, harmonicFullRay a₁ a₂ (Z i) ∧
      (∀ w ∉ E, ‖(α k i w:ℂ)‖ = 1 ∧ a₁ w + a₂ w = (α k i w:ℂ)+(α k i w:ℂ)⁻¹ ∧ a₁ w * a₂ w = 1) ∧
      (∀ w ∈ E, ‖a₁ w‖ ≤ 1 ∧ ‖a₂ w‖ ≤ 1)) →
    ∀ H : ℕ → ℝ, Tendsto H atTop atTop →
    1/8 ≤ liminf (fun k =>
      ((harmonicFullEvent K H s₀ (fun _ i => A i (1/2)) k).card:ℝ) / (s₀ k).card) atTop := by
  intro K lab root scale b
  have sub (e) (k) : Ω e k ⊆ (s₀ k).image tw := by
    intro i hi
    have hj := ((packet e).2.2.1 k (tw i)).mpr (by rw [inv i]; exact hi)
    exact mem_image.mpr ⟨tw i,((packet e).2.2.2.2.1 k).1 hj,inv i⟩
  have eq (e) : Y e = patternRow s₀ lab e := by
    funext k
    ext i
    rw [(packet e).1,patternRow,mem_filter,base]
    simp only [harmonicOriginal,harmonicPrescribe,reduceCtorEq,false_implies,
      implies_true,and_true,and_assoc]
    by_cases hi : i ∈ s₀ k
    · have hp := (base k i).mp hi
      have atp (p) : ((D (w p)).label (twist (w p) (x (w p) i))).2 =
          squarefreeBool (σ (w p) * lab k i p) := by
        rw [unram]
        exact squarefree_local_sign _ _ _ (act p) (St p) (one p) (mul p) (stein p) _ _
          ((hp.2 (w p)).trans (level p))
      exact and_congr_right fun _ => and_congr_right fun _ =>
        squarefree_pattern_iff E w inj inside σ _ e (away k i hi) _ atp
    exact iff_of_false (fun z => hi ((base k i).mpr ⟨z.1,z.2.1⟩))
      (fun z => hi ((base k i).mpr ⟨z.1,z.2.1⟩))
  have cap (e) := harmonic_ordinary_cap E η v cover ξ s axis ha N D h hh α adm l
    (squarefreeSigns w σ e) (fun _ => none) (fun _ => none) twist r c₀ δ he ht
    (tests e) norm (compat e) x A Z tw s₀ (Y e) (Ω e) (packet e) a L models hK
    c q hc hq C G f hf (rows.mono fun _ hr => hr.mono fun k hrow =>
      harmonic_atom_row hrow (sub e k))
  have pos (e) : 0 < b e := (cap e).1
  have count (e) : Tendsto (fun k => scale k * (patternRow s₀ lab e k).card) atTop (𝓝 (b e)) := by
    rw [← eq e]
    exact (cap e).2.1
  obtain ⟨p,_,_,_⟩ := pattern_coordinate hN
  have flip := squarefree_product_flip E l w inj σ N D twist p (inside p) (level p)
    (act p) (St p) (one p) (mul p) (stein p) (unram p) (unused p) (U p) (inter p)
  have hs (k) : 0 < scale k := by
    refine div_pos (adjoint_field_constant_pos c q hc hq) (prod_pos fun j _ => ?_)
    have hj : (2:ℝ) ≤ h k j := by exact_mod_cast hh k j
    linarith
  refine ⟨fun e => ⟨pos e,count e⟩,pattern_positive_half s₀ lab root scale hs b pos count p flip,?_⟩
  intro ν ρ _ _ μ _ mass hm hρ u hu full H hH
  apply pattern_family_eighth s₀ lab K H (fun _ i => A i (1/2)) root scale hs b pos count p flip
  intro e φ hφ hsign
  rw [← eq e]
  have hit := (cap e).2.2.2 ν ρ μ mass hm hρ u hu (full e) H hH
  exact hit.2 φ hφ.tendsto_atTop (Eventually.of_forall fun k =>
    squarefree_phase E w inj inside σ (h (φ k)) e (hsign k))

end QuadraticTwists.Hilbert.Hecke
