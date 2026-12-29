import HilbertHarmonicFixedExhaustion
import HilbertHarmonicConductorTransport
import HilbertTTRealSmoothDisk

/-! §24, lines 5495–5503. Density before imposing the finite level.
A single vector in each summand is enough. Test orthogonality to its
finite translates, remove the real coordinates one at a time using
the simple lowest rotation character, then use global cyclicity. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset ContinuousLinearMap
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right
  trace_product_haar
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000

local notation "rot" => fun θ => realClass (klRotation θ)
local notation "phase" => fun (a : ℕ) (θ : ℝ) => Complex.exp (θ * Complex.I)^(a+1)

section Disk
variable {Y X : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {μ : Measure RealPGL} {n : ℕ} {ρ : RealPGL → X ≃ₗᵢ[ℂ] X} {u : X}

/-- Project a test vector onto a local slice by the adjoint. The
slice may already include arbitrary translates at the other places. -/
theorem harmonic_disk_annihilator (L : LowestInput μ n ρ u)
    (B : HilbertBasis (Bool × ℕ) ℂ X)
    (hb : ∀ b j θ, ttDiskOrbit ρ (B (b,j)) θ =
      Complex.exp (θ*ttDiskRate n b j) • B (b,j))
    (T : X →L[ℂ] Y) (R : RealPGL → Y ≃ₗᵢ[ℂ] Y)
    (inter : ∀ g x, T (ρ g x) = R g (T x))
    (z : Y) (hz : ∀ θ : ℝ, R (rot θ) z = phase n θ • z)
    (orth : ⟪z,T u⟫_ℂ = 0) (x : X) : ⟪z,T x⟫_ℂ = 0 := by
  have eig (θ : ℝ) : ρ (rot θ) (adjoint T z) = phase n θ • adjoint T z := by
    apply ext_inner_left ℂ
    intro y
    obtain ⟨v,rfl⟩ := (ρ (rot θ)).surjective y
    rw [(ρ _).inner_map_map,← map_smul,← hz,adjoint_inner_right,adjoint_inner_right,inter,
      (R _).inner_map_map]
  obtain ⟨c,hc⟩ := tt_disk_lowest B hb L _ eig
  have h : adjoint T z = 0 := by
    apply (inner_self_eq_zero (𝕜:=ℂ)).mp
    rw [adjoint_inner_left,hc,map_smul,inner_smul_right,orth,mul_zero]
  rw [← adjoint_inner_left,h,inner_zero_left]

end Disk

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
    (n : InfinitePlace F → ℕ)
local notation "m" => finitePGLHaar F
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "U" => traceRight (finitePGLHaar F) ν
local notation "G" => TraceGroup F

/-- One real model at a time around the same global vector. The
vector need not generate the whole space under any single place. -/
def harmonicDiskSlice (v : H) (j : InfinitePlace F) : Prop :=
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X) (_ : CompleteSpace X)
    (ρ : RealPGL → X ≃ₗᵢ[ℂ] X) (u : X) (B : HilbertBasis (Bool × ℕ) ℂ X)
    (T : X →L[ℂ] H),
    LowestInput (ν j) (n j) ρ u ∧
    (∀ b r θ, ttDiskOrbit ρ (B (b,r)) θ = Complex.exp (θ*ttDiskRate (n j) b r) • B (b,r)) ∧
    T u = v ∧ ∀ g x, T (ρ g x) = U (harmonicArch j g) (T x)

def harmonicRotation (v : H) : Prop :=
  ∀ j (θ : ℝ), U (harmonicArch j (rot θ)) v = phase (n j) θ • v

omit [IsTotallyReal F] [Countable F] in
theorem harmonic_arch_commute (g : G) (j : InfinitePlace F) (hg : g.2 j = 1) (a : RealPGL) :
    g * harmonicArch j a = harmonicArch j a * g := by
  apply Prod.ext
  · change g.1 * 1 = 1 * g.1
    rw [mul_one,one_mul]
  funext k
  change g.2 k * Pi.mulSingle (f:=fun _ : InfinitePlace F => RealPGL) j a k = Pi.mulSingle (f:=fun _ : InfinitePlace F => RealPGL) j a k * g.2 k
  by_cases h : k = j
  · subst k
    rw [hg,one_mul,mul_one]
  rw [Pi.mulSingle_eq_of_ne h,mul_one,one_mul]

theorem harmonic_disk_translate (v : H) (slice : ∀ j, harmonicDiskSlice ν n v j)
    (g : FinitePGL F) : harmonicRotation ν n (U (g,1) v) := by
  intro j θ
  obtain ⟨X,ng,ip,cp,ρ,u,B,T,L,_,e,h⟩ := slice j
  rw [← traceRight_mul,← harmonic_arch_commute (g,1) j rfl,traceRight_mul,← e,← h,
    lowest_rotation_vector L,map_smul,map_smul]

/-- Orthogonality on the finite adelic orbit already detects every
adelic translate against a vector of the prescribed rotation type. -/
theorem harmonic_disk_orbit (v : H) (slice : ∀ j, harmonicDiskSlice ν n v j)
    (z : H) (hz : harmonicRotation ν n z)
    (orth : ∀ g : FinitePGL F, ⟪z,U (g,1) v⟫_ℂ = 0) :
    ∀ g : G, ⟪z,U g v⟫_ℂ = 0 := by
  suffices h : ∀ s : Finset (InfinitePlace F), ∀ g : G,
      (∀ j ∉ s, g.2 j = 1) → ⟪z,U g v⟫_ℂ = 0 from
    fun g => h univ g (fun j hj => (hj (mem_univ _)).elim)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rintro ⟨g,a⟩ h
    have e : a = 1 := funext fun j => h j (by simp)
    subst a
    exact orth g
  | @insert j s hj ih =>
    intro g hg
    let y := g * (harmonicArch j (g.2 j))⁻¹
    have hy : y.2 j = 1 := by
      change g.2 j * (Pi.mulSingle (f:=fun _ : InfinitePlace F => RealPGL) j (g.2 j) j)⁻¹ = 1
      rw [Pi.mulSingle_eq_same,mul_inv_cancel]
    have hys (k) (hk : k ∉ s) : y.2 k = 1 := by
      by_cases e : k = j
      · exact e.symm ▸ hy
      change g.2 k * (Pi.mulSingle (f:=fun _ : InfinitePlace F => RealPGL) j (g.2 j) k)⁻¹ = 1
      rw [Pi.mulSingle_eq_of_ne e,hg k (by simp [e,hk]),inv_one,mul_one]
    obtain ⟨X,ng,ip,cp,ρ,u,B,T,L,hB,e,h⟩ := slice j
    let A := (U y).toContinuousLinearEquiv.toContinuousLinearMap.comp T
    have hA (a x) : A (ρ a x) = U (harmonicArch j a) (A x) := by
      change U y (T (ρ a x)) = U _ (U y (T x))
      rw [h,← traceRight_mul,← traceRight_mul,harmonic_arch_commute y j hy]
    have hu : ⟪z,A u⟫_ℂ = 0 := by
      change ⟪z,U y (T u)⟫_ℂ = 0
      rw [e]
      exact ih y hys
    have hh := harmonic_disk_annihilator L B hB A (fun a => U (harmonicArch j a))
      hA z (hz j) hu (ρ (g.2 j) u)
    change ⟪z,U y (T (ρ (g.2 j) u))⟫_ℂ = 0 at hh
    rw [h,e,← traceRight_mul,show y * harmonicArch j (g.2 j) = g from inv_mul_cancel_right _ _] at hh
    exact hh

/-- Keep just the summands of the required discrete-series types
before any finite projection. Their full Hilbert sum is C and W
may be any subspace of its simultaneous lowest weight. -/
theorem harmonic_finite_orbit_total {I : Type} (C W : Submodule ℂ H)
    (hc : IsClosed (C : Set H)) (hw : W ≤ C) (rotW : ∀ z ∈ W, harmonicRotation ν n z)
    (Q : I → Submodule ℂ H) (D : HarmonicSpectrum U C Q)
    (v : I → H) (hv : ∀ i, v i ∈ Q i) (hn : ∀ i, v i ≠ 0)
    (slice : ∀ i j, harmonicDiskSlice ν n (v i) j) :
    W ≤ (Submodule.span ℂ {x | ∃ (i : I) (g : FinitePGL F), U (g,1) (v i) = x}).topologicalClosure := by
  let M := Submodule.span ℂ {x | ∃ (i : I) (g : FinitePGL F), U (g,1) (v i) = x}
  have sub : M.topologicalClosure ≤ C := by
    apply M.topologicalClosure_minimal _ hc
    apply Submodule.span_le.mpr
    rintro _ ⟨i,g,rfl⟩
    exact D.mem i (D.inv i _ _ (hv i))
  have eig (x) (hx : x ∈ M.topologicalClosure) : harmonicRotation ν n x := by
    intro j θ
    let B := (U (harmonicArch j (rot θ))).toContinuousLinearEquiv.toContinuousLinearMap -
      phase (n j) θ • ContinuousLinearMap.id ℂ H
    have le : M.topologicalClosure ≤ LinearMap.ker B.toLinearMap := by
      apply M.topologicalClosure_minimal _ (ContinuousLinearMap.isClosed_ker B)
      apply Submodule.span_le.mpr
      rintro _ ⟨i,g,rfl⟩
      exact sub_eq_zero.mpr (harmonic_disk_translate ν n (v i) (slice i) g j θ)
    exact sub_eq_zero.mp (le hx)
  letI : CompleteSpace M.topologicalClosure := M.isClosed_topologicalClosure.completeSpace_coe
  intro x hx
  let p := M.topologicalClosure.orthogonalProjection x
  let z := x - p.val
  have hz : z ∈ C := C.sub_mem (hw hx) (sub p.property)
  have hr : harmonicRotation ν n z := by
    intro j θ
    unfold z
    rw [map_sub,rotW x hx j θ,eig _ p.property j θ,smul_sub]
  have orth (i) (g : FinitePGL F) : ⟪z,U (g,1) (v i)⟫_ℂ = 0 :=
    Submodule.orthogonalProjection_inner_eq_zero x _
      (M.le_topologicalClosure (Submodule.subset_span ⟨i,g,rfl⟩))
  have zero : z = 0 := by
    apply D.total z hz
    intro i
    have le : Q i ≤ LinearMap.ker (innerSL ℂ z).toLinearMap := by
      rw [← harmonic_cyclic m ν (Q i) (D.closed i) (D.inv i) (D.irr i) (v i) (hv i) (hn i)]
      apply Submodule.topologicalClosure_minimal _ _ (isClosed_ker (innerSL ℂ z))
      apply Submodule.span_le.mpr
      rintro _ ⟨g,rfl⟩
      exact harmonic_disk_orbit ν n (v i) (slice i) z hr (orth i) g
    exact fun _ hy => le hy
  exact (show x = p.val from sub_eq_zero.mp zero).symm ▸ p.property

local notation "insertF" => fun w g => (ttFiniteInsert (F:=F) w g, (1 : InfinitePlace F → RealPGL))

omit [IsTotallyReal F] [Countable F] in
theorem harmonic_finite_commute (g : FinitePGL F) (w : FinitePlace F) (hg : g w = 1)
    (a : LocalPGL (fieldAt w)) : (g,1) * insertF w a = insertF w a * (g,1) := by
  refine Prod.ext (Subtype.ext (funext fun j => ?_)) rfl
  change g j * ttFiniteInsert w a j = ttFiniteInsert w a j * g j
  by_cases e : j = w
  · subst j
    rw [hg,mul_one,one_mul]
  rw [tt_finsert_other _ _ e,mul_one,one_mul]

/-- Absorb finitely many nonintegral coordinates by updating the
corresponding tensor entries, leaving a commuting complement. -/
theorem harmonic_finite_absorb (J : Finset (FinitePlace F))
    (X : J → Type) (R : ∀ j : J, LocalPGL (fieldAt j.val) → X j → X j)
    (T : (∀ j, X j) → H)
    (act : ∀ u j a b, T (Function.update u j (R j a b)) =
      U (insertF j.val a) (T (Function.update u j b)))
    (g : FinitePGL F) (v : ∀ j, X j) :
    ∃ (h : FinitePGL F) (u : ∀ j, X j), (∀ j ∈ J, h j = 1) ∧
      (∀ j ∉ J, h j = g j) ∧ U (g,1) (T v) = U (h,1) (T u) := by
  suffices aux : ∀ s : Finset (FinitePlace F), s ⊆ J → ∀ (a : FinitePGL F) (x : ∀ j, X j),
      ∃ (h : FinitePGL F) (u : ∀ j, X j), (∀ j ∈ s, h j = 1) ∧
      (∀ j ∉ s, h j = a j) ∧ U (a,1) (T x) = U (h,1) (T u) from aux J Subset.rfl g v
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ a x => ⟨a,x,by simp,fun _ _ => rfl,rfl⟩
  | @insert w s hw ih =>
    intro sub a x
    let j : J := ⟨w,sub (mem_insert_self _ _)⟩
    let b := a * (ttFiniteInsert w (a w))⁻¹
    have bw : b w = 1 := by
      change a w * (ttFiniteInsert w (a w) w)⁻¹ = 1
      rw [tt_finsert_same,mul_inv_cancel]
    have bo (k) (hk : k ≠ w) : b k = a k := by
      change a k * (ttFiniteInsert w (a w) k)⁻¹ = a k
      rw [tt_finsert_other _ _ hk,inv_one,mul_one]
    obtain ⟨h,u,h₁,h₂,h₃⟩ := ih (fun _ hk => sub (mem_insert_of_mem hk)) b
      (Function.update x j (R j (a w) (x j)))
    refine ⟨h,u,?_,?_,?_⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · exact (h₂ _ hw).trans bw
      exact h₁ _ hk
    · intro k hk
      simp only [mem_insert,not_or] at hk
      exact (h₂ _ hk.2).trans (bo _ hk.1)
    rw [← h₃,act,Function.update_eq_self,← traceRight_mul]
    have e : (b,1) * insertF j.val (a w) = (a,1) :=
      Prod.ext (inv_mul_cancel_right _ _) (one_mul _)
    rw [e]

variable {ι : Type} {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {r : Places S K → ℕ} {x : ι → Places S K → ℝ}
variable (P : PacketModel E τ L component l r x ν n (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))
    (A : TraceLevels E τ L component l)
    (he : P.ρ = traceRight (finitePGLHaar F) ν) (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)

/-- Finite blocks around a single packet vector, allowing full local
actions at any finite set of spherical places. No compatibility
between different blocks is required. -/
def harmonicSphericalBlocks (v : H) : Prop :=
  (∃ i : l, ∃ u, v = P.vector i u) ∧
  ∀ J : Finset (FinitePlace F), Disjoint E J →
    ∃ (X : J → Type) (_ : ∀ j, NormedAddCommGroup (X j))
      (_ : ∀ j, InnerProductSpace ℂ (X j)) (_ : ∀ j, CompleteSpace (X j))
      (R : ∀ j : J, LocalPGL (fieldAt j.val) → X j ≃ₗᵢ[ℂ] X j)
      (T : (∀ j, X j) → H) (a : ∀ j, X j),
      (∀ u b, ⟪T u,T b⟫_ℂ = ∏ j, ⟪u j,b j⟫_ℂ) ∧
      (∀ u j g b, T (Function.update u j (R j g b)) =
        U (insertF j.val g) (T (Function.update u j b))) ∧
      (∀ (j : J) (b : X j), (∀ g : LocalPGL (fieldAt j.val), g ∈ A.wwLevel.coordLevel j.val → R j g b = b) → ∃ c : ℂ, b = c • a j) ∧
      T a = v

include he bad in
theorem harmonic_free_orbit (v : H) (hv : harmonicSphericalBlocks ν n P A v)
    (g : FinitePGL F) : U (g,1) v ∈ harmonicFreeTensors P A := by
  let t := Filter.eventually_cofinite.mp g.property
  let J := t.toFinset \ E
  have hj : Disjoint E J := disjoint_left.mpr (fun _ he h => (mem_sdiff.mp h).2 he)
  obtain ⟨⟨i,u,rfl⟩,blocks⟩ := hv
  obtain ⟨X,ng,ip,cp,R,T,a,pair,act,line,e⟩ := blocks J hj
  obtain ⟨h,b,hj',ho,eq⟩ := harmonic_finite_absorb ν J X
    (fun j r => R j r) T act g a
  have hc : h ∈ finiteCylinder E := by
    intro w hw
    by_cases hJ : w ∈ J
    · rw [hj' _ hJ]
      exact (integralPGL (fieldAt w)).one_mem
    rw [ho _ hJ]
    by_contra hn
    exact hJ (mem_sdiff.mpr ⟨t.mem_toFinset.mpr hn,hw⟩)
  refine ⟨J,hj,X,ng,ip,cp,fun j r => R j r.val,fun z => U (h,1) (T z),a,
    fun z y => ((U (h,1)).inner_map_map _ _).trans (pair z y),?_,
    fun j z hz => line j z (fun r hr => hz ⟨r,hr⟩),?_,b,?_⟩
  · intro z j r y
    dsimp only
    rw [act,← traceRight_mul,← traceRight_mul,harmonic_finite_commute h _ (hj' _ j.property)]
  · have hs : h ∈ finiteCylinder (packetPlaces E S K) :=
      fun w hw => hc w (fun hh => hw (mem_union_left _ hh))
    dsimp only
    rw [e,← he,P.vector_action _ _ (h,1) hs]
    refine ⟨i,fun w => (L w.val w.property).D.ρ (component w.val w.property i.val) (originalEquiv w.val (L w.val w.property) (h w.val)) (u w),?_⟩
    unfold PacketModel.vector
    congr 1
    · funext j
      apply (P.good i j).fixed
      exact hc _ fun hh => disjoint_left.mp (good_disjoint E bad K) hh (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
    funext j
    exact (P.arch i j).one_action
  dsimp only
  rw [← eq,e]

/-- A rejected summand needs just one equivariant local slice
through its chosen vector, with no fixed vector at that level. -/
def harmonicObstructionBlock (v : H) : Prop :=
  ∃ (w : FinitePlace F) (X : Type) (_ : NormedAddCommGroup X)
    (_ : InnerProductSpace ℂ X) (_ : CompleteSpace X)
    (R : LocalPGL (fieldAt w) → X ≃ₗᵢ[ℂ] X) (T : X →L[ℂ] H),
    (∀ g x, T (R g x) = U (insertF w g) (T x)) ∧
    (∀ x, (∀ g : LocalPGL (fieldAt w), g ∈ A.wwLevel.coordLevel w → R g x = x) → x = 0) ∧ v ∈ Set.range T

theorem harmonic_obstructed_orbit (v : H) (hv : harmonicObstructionBlock ν A v)
    (g : FinitePGL F) : U (g,1) v ∈ harmonicObstructed A ν := by
  obtain ⟨w,X,ng,ip,cp,R,T,act,none,x,rfl⟩ := hv
  let h := g * (ttFiniteInsert w (g w))⁻¹
  have hw : h w = 1 := by
    change g w * (ttFiniteInsert w (g w) w)⁻¹ = 1
    rw [tt_finsert_same,mul_inv_cancel]
  let Y := (U (h,1)).toContinuousLinearEquiv.toContinuousLinearMap.comp T
  refine ⟨w,X,ng,ip,cp,fun r => R r.val,Y,?_,
    fun y hy => none y (fun a ha => hy ⟨a,ha⟩),R (g w) x,?_⟩
  · intro r y
    change U (h,1) (T (R r.val y)) = U _ (U (h,1) (T y))
    rw [act,← traceRight_mul,← traceRight_mul,harmonic_finite_commute h _ hw]
  change U (h,1) (T (R (g w) x)) = _
  have e : (h,1) * insertF w (g w) = (g,1) :=
    Prod.ext (inv_mul_cancel_right _ _) (one_mul _)
  rw [act,← traceRight_mul,e]

include he bad in
theorem harmonic_tensor_density {I : Type} (C W : Submodule ℂ H)
    (hc : IsClosed (C : Set H)) (hw : W ≤ C) (rotW : ∀ z ∈ W, harmonicRotation ν n z)
    (Q : I → Submodule ℂ H) (D : HarmonicSpectrum U C Q)
    (v : I → H) (hv : ∀ i, v i ∈ Q i) (hn : ∀ i, v i ≠ 0)
    (slice : ∀ i j, harmonicDiskSlice ν n (v i) j)
    (blocks : ∀ i, harmonicSphericalBlocks ν n P A (v i) ∨ harmonicObstructionBlock ν A (v i))
    (low : ∀ i u, P.fixedVector A i u ∈ W) :
    W ≤ (Submodule.span ℂ
      (harmonicFreeTensors P A ∪ harmonicObstructed A ν)).topologicalClosure ∧
    KLFixed ν W (wwLevelIdeal E A.R) = P.fixedSpan A := by
  have total : W ≤ (Submodule.span ℂ
      (harmonicFreeTensors P A ∪ harmonicObstructed A ν)).topologicalClosure := by
    refine (harmonic_finite_orbit_total ν n C W hc hw rotW Q D v hv hn slice).trans ?_
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_mono
    rintro _ ⟨i,g,rfl⟩
    rcases blocks i with h|h
    · exact Or.inl (harmonic_free_orbit ν n P A he bad _ h g)
    exact Or.inr (harmonic_obstructed_orbit ν A _ h g)
  exact ⟨total,(P.full_fixed_span A he bad low
    (harmonic_fixed_exhaustion P A he bad low total)).symm⟩

end QuadraticTwists.Hilbert.Hecke
