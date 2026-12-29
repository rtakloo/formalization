import HilbertHarmonicConductorTransport
import HilbertHarmonicEulerRay

/-! §§22 and 29, TeX lines 6983–6986. Identifying local Euler factors
in the determinant twist. Use the first shift of the newvector in
positive conductor to distinguish the two possible special coefficients.
The local model of the twist and the local component of the global
image are specified independently. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable trace_product_haar trace_product_right
  localMeas localBorel localProper hHaar adelicMeas adelicBorel
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 850000
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d) (D : MixedFamily w L)
local notation "g" => fun m => L.H.e (projAt w m)
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "ρ" => L.D.ρ
local notation "Y" => shiftRep w D.family.a D.family.ne 1
local notation "Fix" => fun r => invariantSpace L.D (D.family.levels r)

theorem harmonic_new_line (σ : L.D.Ω) (r : ℕ) (hr : (D.label σ).1 = r) :
    oldVector (D.family.table σ).table 0 ≠ 0 ∧ oldVector (D.family.table σ).table 0 ∈ Fix r σ ∧
    ∀ z ∈ Fix r σ, ∃ b : ℂ, b • oldVector (D.family.table σ).table 0 = z := by
  have hn : oldVector (D.family.table σ).table 0 ≠ 0 := by
    intro hz
    have he : (D.family.table σ).table.W 0 = 0 := (D.family.table σ).table.embedding (hz.trans (map_zero (D.family.table σ).table.embed).symm)
    obtain ⟨i⟩ := (D.family.table σ).table.u
    have h := (D.family.table σ).table.values 0 0 i
    simp [he,(D.family.table σ).table.zero] at h
  have hm : oldVector (D.family.table σ).table 0 ∈ Fix r σ := by
    intro k hk
    obtain ⟨m,h,rfl⟩ := (D.family.member r k).mp hk
    exact (D.family.table σ).fixed m (hr.symm ▸ h)
  refine ⟨hn,hm,?_⟩
  intro z hz
  letI := D.family.finite r σ
  have hd : Module.finrank ℂ (Fix r σ) = 1 := by rw [D.family.dim,hr]; omega
  obtain ⟨b,hb⟩ := exists_smul_eq_of_finrank_eq_one hd
    (show (⟨oldVector (D.family.table σ).table 0,hm⟩ : Fix r σ) ≠ 0 from fun e => hn (congrArg Subtype.val e)) (⟨z,hz⟩ : Fix r σ)
  exact ⟨b,congrArg Subtype.val hb⟩

/-- In positive conductor the unit-shell expansion has no second shift.
Projecting away the shell detects the signed first coefficient. -/
theorem harmonic_positive_gram (hc : BallConductor (F:=F) w τ d)
    (σ : L.D.Ω) (r : ℕ) (hr : (D.label σ).1 = r) (hp : r ≠ 0)
    (u z : L.D.X σ) (hu : u ∈ Fix r σ) (hz : z ∈ Fix r σ) :
    ⟪ρ σ (g Y) u,z⟫_ℂ = oldFirst (D.family.table σ).table * ⟪u,z⟫_ℂ := by
  let B := D.family.fricke σ
  have sh : oldVector (D.family.table σ).table 1 = ρ σ (g Y) (oldVector (D.family.table σ).table 0) := by
    have e : shiftRep w B.a B.ne 1 = Y := by
      apply Subtype.ext
      simp only [shiftRep,show B.a = _ from D.family.common σ]
    rw [← e]
    exact B.shifts 1
  obtain ⟨U,hu'⟩ := realize_unit w L.D L.ψ L.P (place_normalized_character w L hc)
  let C := familyCutoff w L.D L.ψ L.P L.h L.H D.label D.x D.family hu' σ
  have e := C.us (oldVector (D.family.table σ).table 1) (oldVector (D.family.table σ).table 0)
  rw [mask_translate _ C.mask,mask_translate _ C.mask,if_neg one_ne_zero,if_pos rfl,
    inner_zero_left] at e
  have he := shell_expansion (D.family.table σ).table
  have hs : oldSecond (D.family.table σ).table = 0 := by simp [oldSecond,hr,hp]
  rw [hs,zero_smul,add_zero] at he
  have norm : ⟪oldVector (D.family.table σ).table 1,oldVector (D.family.table σ).table 1⟫_ℂ = ⟪oldVector (D.family.table σ).table 0,oldVector (D.family.table σ).table 0⟫_ℂ := by
    rw [sh]
    exact ambient_unitary w L.D L.ψ L.P L.h L.H σ _ _ _
  change (0:ℂ) = ⟪oldVector (D.family.table σ).table 1,L.h σ⟫_ℂ at e
  have e := e.trans (congrArg (fun x => ⟪oldVector (D.family.table σ).table 1,x⟫_ℂ) he)
  dsimp only at e
  rw [inner_sub_right,inner_smul_right,norm] at e
  have key := sub_eq_zero.mp e.symm
  obtain ⟨_,_,lin⟩ := harmonic_new_line w L D σ r hr
  obtain ⟨b,rfl⟩ := lin _ hu
  obtain ⟨c,rfl⟩ := lin _ hz
  rw [map_smul,← sh,inner_smul_left,inner_smul_right,key,inner_smul_left,inner_smul_right]
  ring

/-- A local map can kill many vectors. Nonvanishing on the new line
alone suffices to compare the full recurrence coefficients. -/
theorem harmonic_intertwine_first (hc : BallConductor (F:=F) w τ d)
    (σ π : L.D.Ω) (hl : D.label σ = D.label π) (S : L.D.X σ →L[ℂ] L.D.X π)
    (hn : S (oldVector (D.family.table σ).table 0) ≠ 0) (he : ∀ m z, S (ρ σ (g m) z) = ρ π (g m) (S z)) :
    oldFirst (D.family.table σ).table = oldFirst (D.family.table π).table := by
  let r := (D.label σ).1
  have hr : (D.label π).1 = r := by rw [← hl]
  let u := oldVector (D.family.table σ).table 0
  have hu : u ∈ Fix r σ := (harmonic_new_line w L D σ r rfl).2.1
  by_cases hs : r = 0
  · have hu' : u ∈ Fix 0 σ := (harmonic_new_line w L D σ 0 hs).2.1
    have e := (harmonic_twist_compare w L D hc σ π S u hu' hn
      (fun m _ => he m) 1 (by rw [one_smul]; exact he _ _)).2
    rw [one_mul] at e
    have hσ : (D.label σ).1 = 0 := hs
    have hπ : (D.label π).1 = 0 := hr.trans hs
    simp only [oldFirst,hσ,hπ,zero_le,if_true,D.family.satake σ hσ,D.family.satake π hπ,
      (D.family.table σ).residue,(D.family.table π).residue,e]
  have hv : S u ∈ Fix r π := by
    intro k hk
    obtain ⟨m,hm,rfl⟩ := (D.family.member r k).mp hk
    exact (he m u).symm.trans (congrArg S (hu _ hk))
  have hz : adjoint S (S u) ∈ Fix r σ := by
    intro k hk
    obtain ⟨m,hm,rfl⟩ := (D.family.member r k).mp hk
    apply ext_inner_left ℂ
    intro y
    obtain ⟨v,rfl⟩ := (ρ σ (g m)).surjective y
    refine (ambient_unitary w L.D L.ψ L.P L.h L.H σ (g m) v (adjoint S (S u))).trans ?_
    change ⟪v,adjoint S (S u)⟫_ℂ = _
    rw [adjoint_inner_right,adjoint_inner_right,he m]
    exact ((ambient_unitary w L.D L.ψ L.P L.h L.H π (g m) (S v) (S u)).trans
      rfl).symm.trans (congrArg (fun z => ⟪ρ π (g m) (S v),z⟫_ℂ) (hv _ hk))
  have e := harmonic_positive_gram w L D hc σ r rfl hs u _ hu hz
  have f := harmonic_positive_gram w L D hc π r hr hs (S u) _ hv hv
  rw [adjoint_inner_right,adjoint_inner_right,he,f] at e
  exact mul_right_cancel₀ (mt (inner_self_eq_zero (𝕜:=ℂ)).mp hn) e.symm


/-- Standard local roots in the unitary normalization, expressed via
the first two coefficients of Schmidt's §2.4 newvector recurrence.
Zero padding is explicit at positive conductor. -/
def harmonicNewRoots (σ : L.D.Ω) (a b : ℂ) : Prop :=
  a + b = oldFirst (D.family.table σ).table * (Real.sqrt q:ℂ) ∧
  a * b = if (D.label σ).1 = 0 then 1 else 0

variable [Countable F] [IsTotallyReal F]
    (μ : Measure (FinitePGL F)) (ν : InfinitePlace F → Measure RealPGL)
    [μ.IsHaarMeasure] [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume μ ν)
local notation "R" => traceRight μ ν
local notation "I" => harmonicInsert w

/-- Compare two possibly different models in the same summand.
The projection is chosen after fixing the newvector. -/
theorem harmonic_slice_recurrence (hc : BallConductor (F:=F) w τ d)
    {ι : Type} (C : Submodule ℂ H) (Q : ι → Submodule ℂ H)
    (B : HarmonicSpectrum R C Q) (i : ι) (σ π : L.D.Ω)
    (hσ : harmonicHasSlice w L μ ν (Q i) σ)
    (hπ : harmonicHasSlice w L μ ν (Q i) π) :
    D.label σ = D.label π ∧ oldFirst (D.family.table σ).table = oldFirst (D.family.table π).table := by
  have hl : D.label σ = D.label π := by
    apply harmonic_label_detect w L D
    intro r s
    rw [← harmonic_summand_witness w L D μ ν (Q i) (B.closed i) (B.inv i) (B.irr i) σ hσ,
      ← harmonic_summand_witness w L D μ ν (Q i) (B.closed i) (B.inv i) (B.irr i) π hπ]
  obtain ⟨A,ain,ha⟩ := hσ
  obtain ⟨Z,zin,hz⟩ := hπ
  have hn : Z (L.h π) ≠ 0 := by
    intro h
    have e := Z.injective (h.trans (map_zero Z).symm)
    have hu := L.H.unit π
    simp [e] at hu
  obtain ⟨J,hJ,ht⟩ := harmonic_slice_total w μ ν L π Z.toContinuousLinearMap hz
    (Q i) (B.closed i) (B.inv i) (B.irr i) _ (zin _) hn
  have hA : A (oldVector (D.family.table σ).table 0) ≠ 0 := fun h =>
    (harmonic_new_line w L D σ _ rfl).1 (A.injective (h.trans (map_zero A).symm))
  obtain ⟨b,hb,hb'⟩ := harmonic_find_slice J _ hA (ht (ain _))
  refine ⟨hl,harmonic_intertwine_first w L D hc σ π hl
    ((adjoint b).comp A.toContinuousLinearMap) hb' ?_⟩
  intro m z
  have e := harmonic_slice_project b A.toContinuousLinearMap (R (I m))
    (ρ σ (g m)) (ρ π (g m)) (ambient_unitary w L.D L.ψ L.P L.h L.H π (g m))
    1 (fun x => (ha m x).trans (one_smul ℂ _).symm) (hJ b hb m) z
  rw [one_smul] at e
  exact e

/-- Both twists use the same character on a single-place determinant.
In particular ψ need not be trivial on the units. -/
theorem harmonic_twist_new_roots (hc : BallConductor (F:=F) w τ d)
    {ι : Type} (C : Submodule ℂ H) (Q : ι → Submodule ℂ H)
    (B : HarmonicSpectrum R C Q) (i j : ι) (σ τ' π : L.D.Ω)
    (hσ : harmonicHasSlice w L μ ν (Q i) σ)
    (hπ : harmonicHasSlice w L μ ν (Q j) π)
    (ψ : fieldAt w → ℂ)
    (U : H ≃ₗᵢ[ℂ] H) (hmem : ∀ z, U z ∈ Q j ↔ z ∈ Q i)
    (hU : ∀ m z, R (I m) (U z) = ψ m.val.det • U (R (I m) z))
    (V : L.D.X σ ≃ₗᵢ[ℂ] L.D.X τ')
    (hV : ∀ m z, ρ τ' (g m) (V z) = ψ m.val.det • V (ρ σ (g m) z))
    {a b c e : ℂ} (h₁ : harmonicNewRoots w L D τ' a b)
    (h₂ : harmonicNewRoots w L D π c e) :
    D.label τ' = D.label π ∧ a + b = c + e ∧ a * b = c * e ∧
      ∀ s, harmonicEulerPoly w a b s = harmonicEulerPoly w c e s := by
  obtain ⟨A,ain,ha⟩ := hσ
  have ht : harmonicHasSlice w L μ ν (Q j) τ' := by
    refine ⟨U.toLinearIsometry.comp (A.comp V.symm.toLinearIsometry),
      fun z => (hmem _).mpr (ain _),?_⟩
    intro m z
    obtain ⟨x,rfl⟩ := V.surjective z
    change U (A (V.symm (ρ τ' (g m) (V x)))) = R (I m) (U (A (V.symm (V x))))
    rw [hV,map_smul,V.symm_apply_apply,V.symm_apply_apply,map_smul,map_smul,ha,hU]
  obtain ⟨hl,hf⟩ := harmonic_slice_recurrence w L D μ ν hc C Q B j τ' π ht hπ
  have hs : a + b = c + e := by rw [h₁.1,h₂.1,hf]
  have hp : a * b = c * e := by rw [h₁.2,h₂.2,hl]
  exact ⟨hl,hs,hp,fun s => by simp only [harmonicEulerPoly,hs,hp]⟩


omit [Countable F] [IsTotallyReal F] in
/-- The roots of the reciprocal polynomial are unordered. This
estimate includes repeated roots and the zero padding in degrees 0,1. -/
theorem harmonic_new_bounds (σ : L.D.Ω) {a b : ℂ} (h : harmonicNewRoots w L D σ a b) :
    ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 := by
  obtain ⟨hs,hp⟩ := h
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hq₀ : 0 < q := by linarith
  have hq₁ : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq₀
  by_cases hc : (D.label σ).1 = 0
  · obtain ⟨x,y,hx,hy,hb⟩ := D.unram σ hc
    have hn : ‖y‖ = 1 := by
      have e := congrArg norm hy
      rwa [norm_mul,hx,one_mul,norm_one] at e
    rw [if_pos hc] at hp
    have hz : (Real.sqrt q:ℂ) ≠ 0 := by exact_mod_cast hq₁.ne'
    rw [oldFirst,if_pos (by omega : (D.label σ).1 ≤ 1),hb,mul_assoc,inv_mul_cancel₀ hz,mul_one] at hs
    have hxy : (a-x)*(a-y) = 0 := by
      linear_combination a * hs - hp + hy
    rcases mul_eq_zero.mp hxy with h₁|h₂
    · have ha := sub_eq_zero.mp h₁
      rw [ha] at hs
      rw [ha,add_left_cancel hs,hx,hn]
      exact ⟨le_rfl,le_rfl⟩
    have ha := sub_eq_zero.mp h₂
    rw [ha,add_comm x y] at hs
    rw [ha,add_left_cancel hs,hx,hn]
    exact ⟨le_rfl,le_rfl⟩
  rw [if_neg hc] at hp
  have hsum : ‖a+b‖ ≤ 1 := by
    rw [hs,oldFirst]
    split
    · rename_i hle
      have e := D.family.special σ (by omega)
      rw [(D.family.table σ).residue] at e
      have en := congrArg norm e
      rw [norm_pow,norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg hq₀.le] at en
      have hnorm : ‖(D.family.table σ).table.b‖ = q⁻¹ := by
        nlinarith [norm_nonneg (D.family.table σ).table.b,inv_pos.mpr hq₀]
      rw [norm_mul,hnorm,Complex.norm_real,Real.norm_of_nonneg hq₁.le,
        inv_mul_le_iff₀ hq₀,mul_one]
      nlinarith [Real.sq_sqrt hq₀.le]
    simp
  rcases mul_eq_zero.mp hp with rfl|rfl <;> simpa using hsum


local notation "P₀" => FinitePlace F
local notation "A₀" => AdeleRing (𝓞 F) F

/-- One automorphic involution for the family comparison and the
comparison of entire finite L-functions. The two full rays can start
at different points. Their factors are specified independently in
the local twist model and in the global image. No root is divided out. -/
theorem harmonic_determinant_ray {ι : Type} (Q : ι → Submodule ℂ H) (ξ : Measure A₀) (S : Set A₀)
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
      ∀ v, harmonicNewRoots v (M v) (N v) (σ v i) (c i v) (e i v)) :
    let ℓ := fun v i => (N v).label (σ v i)
    ∃ (tw : ι → ι) (f : TraceQuotient F → ℂ) (U : H ≃ₗᵢ[ℂ] H),
      Function.Involutive tw ∧ Function.Involutive U ∧
      (∀ i z, U z ∈ Q (tw i) ↔ z ∈ Q i) ∧
      (∀ z, ∀ᵐ y ∂traceVolume μ ν, U z y = f y * z y) ∧
      (∀ y : A₀ˣ, f (leftProjection (diagonalPGL F).range (mellinRepresentative y)) =
        (χ (y : mellinClass F)).val) ∧
      (∀ k i, harmonicWeight μ ν (Q i) k ↔ harmonicWeight μ ν (Q (tw i)) k) ∧
      ∀ k i, harmonicWeight μ ν (Q i) k →
        A i = Z (tw i) ∧
        (∀ v, ℓ v (tw i) = (N v).label (t v (σ v i))) ∧
        (∀ v ∉ E, (ℓ v (tw i)).1 = (ℓ v i).1) ∧
        (∀ v s, harmonicEulerPoly v (a i v) (b i v) s =
          harmonicEulerPoly v (c (tw i) v) (e (tw i) v) s) ∧
        ∀ v, ‖c (tw i) v‖ ≤ 1 ∧ ‖e (tw i) v‖ ≤ 1 := by
  intro ℓ
  obtain ⟨Ξ,ψ,hc,hΞ,hΓ,hdiag,hdet,hsψ,hu,he⟩ :=
    harmonic_determinant_character χ hs E n hn fc
  obtain ⟨f,U,hf,hl,hi,ht,tr,_⟩ := harmonic_automorphic_twist (diagonalPGL F).range
    (μ.prod (Measure.pi ν)) Ξ hc hΞ hΓ
  obtain ⟨tw,htw,hm,_⟩ := harmonic_summand_involution μ ν ξ S Q D₀ Ξ hΞ f hf hl U hi ht tr
  have wt (k i) := harmonic_weight_transfer μ ν (Q i) (Q (tw i)) k Ξ hΞ U
    (fun z => (hm i z).mpr) tr
  refine ⟨tw,f,U,htw,hi,hm,ht,fun y => (hl _).trans (hdiag y),
    fun k i => ⟨wt k i,fun hk => by simpa only [htw i] using wt k (tw i) hk⟩,?_⟩
  intro k i hk
  obtain ⟨hd,hr,h₁⟩ := twisted i k hk
  obtain ⟨hd',hr',h₂⟩ := standard (tw i) k (wt k i hk)
  have eq (v) (x) (m : InvertibleAt v) (z) :
      (M v).D.ρ (t v x) ((M v).H.e (projAt v m)) (V v x z) =
        ψ v m.val.det • V v x ((M v).D.ρ x ((M v).H.e (projAt v m)) z) := by
    obtain ⟨y,hy,ey,ho⟩ := adjoint_local_idele v (Units.mk0 _ m.property)
    have hpos : ∀ j, 0 < (mellinRealUnit j y).val := by simp [hy]
    have em : (mellinFiniteUnit v y).val = m.val.det := by rw [ey]; rfl
    have h := he v y hpos ho
    rw [em] at h
    rw [h]
    exact inter v x m y hpos em ho z
  have matchAt (v) := harmonic_twist_new_roots v (M v) (N v) μ ν (hc₀ v) _ Q D₀ i (tw i)
    _ _ _ (slices v i k hk) (slices v (tw i) k (wt k i hk)) (ψ v) U (hm i)
    (fun m z => by rw [← hdet]; exact tr _ _) (V v _) (eq v _) (h₁ v) (h₂ v)
  refine ⟨harmonic_full_ray_match (fun v => (matchAt v).2.1)
    (fun v => (matchAt v).2.2.1) hd hr hd' hr',fun v => (matchAt v).1.symm,?_,
    fun v => (matchAt v).2.2.2,fun v => harmonic_new_bounds v (M v) (N v) _ (h₂ v)⟩
  intro v hv
  have profile := harmonic_twist_profile v (M v) (N v) μ ν _ Q D₀ i (tw i)
    _ _ (ψ v) U (hm i) (fun m z => by rw [← hdet]; exact tr _ _)
    (slices v i k hk) (slices v (tw i) k (wt k i hk))
  exact (harmonic_unramified_profile v (M v) (N v) _ _ (ψ v) (hsψ v) (hu v hv) profile).1

end QuadraticTwists.Hilbert.Hecke
