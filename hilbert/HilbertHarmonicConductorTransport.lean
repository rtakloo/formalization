import HilbertHarmonicTwistSummands

/-! §§22 and 29, lines 5044–5053 and 6978–6986. Detect the
conductor and Fricke sign in an entire automorphic summand by the
least level supporting a vector of the given type. A determinant
twist changes the level action as well as the Fricke operator.
At a ramified place these level spaces need not be fixed spaces. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable trace_product_haar trace_product_right
  localMeas localBorel localProper hHaar adelicMeas adelicBorel
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 850000
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d) (D : MixedFamily w L)
local notation "g" => fun m => L.H.e (projAt w m)
local notation "W" => frickeRep w D.family.a D.family.ne
local notation "K" => fieldAt w
local notation "ρ" => L.D.ρ

/-- A level and a sign detected by one nonzero vector. -/
def harmonicWitness {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (A : InvertibleAt w → X → X) (P : Set X) (r : ℕ) (s : ℂ) : Prop :=
  ∃ z ∈ P, z ≠ 0 ∧ (∀ m, levelRep w r m → A m z = z) ∧ A (W r) z = s • z

def harmonicLocalWitness (σ : L.D.Ω) (ψ : K → ℂ) (r : ℕ) (s : ℂ) :=
  harmonicWitness w L D (fun m z => ψ m.val.det • ρ σ (g m) z) Set.univ r s

theorem harmonic_new_witness (σ : L.D.Ω) :
    harmonicLocalWitness w L D σ 1 (D.label σ).1 (labelSign (D.label σ).2) := by
  let T := D.family.table σ
  let B := D.family.fricke σ
  let z := oldVector T.table 0
  refine ⟨z,Set.mem_univ _,?_,?_,?_⟩
  · intro hz
    have hz' : T.table.W 0 = 0 := T.table.embedding (hz.trans (map_zero T.table.embed).symm)
    obtain ⟨i⟩ := T.table.u
    have he := T.table.values 0 0 i
    simp [hz',T.table.zero] at he
  · intro m hm
    simp only [Pi.one_apply,one_smul]
    exact T.fixed m hm
  have e : frickeRep w B.a B.ne (D.label σ).1 = W (D.label σ).1 := by
    apply Subtype.ext
    simp only [frickeRep,show B.a = _ from D.family.common σ]
  simp only [Pi.one_apply,one_smul]
  rw [← e]
  exact B.eigen

theorem harmonic_witness_bound (σ : L.D.Ω) (r : ℕ) (s : ℂ)
    (h : harmonicLocalWitness w L D σ 1 r s) :
    (D.label σ).1 ≤ r ∧ ((D.label σ).1 = r → (labelSign (D.label σ).2:ℂ) = s) := by
  obtain ⟨z,_,hn,hz,he⟩ := h
  have hm : z ∈ invariantSpace L.D (D.family.levels r) σ := by
    intro k hk
    obtain ⟨m,hk',rfl⟩ := (D.family.member r k).mp hk
    simpa only [Pi.one_apply,one_smul] using hz m hk'
  let V := invariantSpace L.D (D.family.levels r) σ
  letI := D.family.finite r σ
  have hn' : (⟨z,hm⟩ : V) ≠ 0 := fun e => hn (congrArg Subtype.val e)
  have hp : 0 < Module.finrank ℂ V := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_,hn'⟩
  have hd : Module.finrank ℂ V = r+1-(D.label σ).1 := D.family.dim r σ
  refine ⟨by omega,?_⟩
  intro hr
  have h₀ := harmonic_new_witness w L D σ
  rw [hr] at h₀
  obtain ⟨u,_,hu,hf,hu'⟩ := h₀
  have hmu : u ∈ V := by
    intro k hk
    obtain ⟨m,hk',rfl⟩ := (D.family.member r k).mp hk
    simpa only [Pi.one_apply,one_smul] using hf m hk'
  obtain ⟨a,ha⟩ := exists_smul_eq_of_finrank_eq_one (show Module.finrank ℂ V = 1 by omega)
    hn' (⟨u,hmu⟩ : V)
  have e : a • z = u := congrArg Subtype.val ha
  simp only [Pi.one_apply,one_smul] at he hu'
  apply smul_left_injective ℂ hu
  dsimp only
  rw [← hu',← e,map_smul,he,smul_comm]


theorem harmonic_label_detect (σ π : L.D.Ω)
    (h : ∀ r s, harmonicLocalWitness w L D σ 1 r s ↔ harmonicLocalWitness w L D π 1 r s) :
    D.label σ = D.label π := by
  obtain ⟨h₁,e⟩ := harmonic_witness_bound w L D σ _ _ ((h _ _).mpr (harmonic_new_witness w L D π))
  have h₂ := (harmonic_witness_bound w L D π _ _
    ((h _ _).mp (harmonic_new_witness w L D σ))).1
  have he := le_antisymm h₁ h₂
  refine Prod.ext he ?_
  have es := Complex.ofReal_injective (e he)
  cases ha : (D.label σ).2 <;> cases hb : (D.label π).2 <;> norm_num [ha,hb,labelSign] at es ⊢

theorem harmonic_witness_map {X Y : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (A : InvertibleAt w → X → X) (B : InvertibleAt w → Y → Y)
    (P : Set X) (Q : Set Y) (J : X →ₗᵢ[ℂ] Y) (hm : ∀ z ∈ P, J z ∈ Q)
    (he : ∀ m z, J (A m z) = B m (J z)) (r : ℕ) (s : ℂ)
    (h : harmonicWitness w L D A P r s) :
    harmonicWitness w L D B Q r s := by
  obtain ⟨z,hz,hn,hf,hw⟩ := h
  refine ⟨J z,hm _ hz,fun e => hn (J.injective (e.trans (map_zero J).symm)),?_,?_⟩
  · intro m h
    rw [← he,hf m h]
  rw [← he,hw,map_smul]

theorem harmonic_local_twist_witness (σ π : L.D.Ω) (ψ : K → ℂ)
    (V : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π)
    (hV : ∀ m z, ρ π (g m) (V z) = ψ m.val.det • V (ρ σ (g m) z))
    (r : ℕ) (s : ℂ) :
    harmonicLocalWitness w L D σ ψ r s ↔ harmonicLocalWitness w L D π 1 r s := by
  constructor
  · apply harmonic_witness_map w L D _ _ _ _ V.toLinearIsometry (fun _ _ => Set.mem_univ _)
    intro m z
    change V (_ • _) = (1:ℂ) • ρ π (g m) (V z)
    rw [one_smul,hV,map_smul]
  apply harmonic_witness_map w L D _ _ _ _ V.symm.toLinearIsometry (fun _ _ => Set.mem_univ _)
  intro m z
  obtain ⟨u,rfl⟩ := V.surjective z
  change V.symm ((1:ℂ) • ρ π (g m) (V u)) = ψ m.val.det • ρ σ (g m) (V.symm (V u))
  rw [one_smul,hV,map_smul,V.symm_apply_apply,V.symm_apply_apply]


theorem harmonic_project_witness {X Y : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (A : InvertibleAt w → X → X) (B : InvertibleAt w → Y → Y)
    (J : X →L[ℂ] Y) (z : X) (h : J z ≠ 0) (he : ∀ m, J (A m z) = B m (J z))
    (r : ℕ) (s : ℂ) (ψ : K → ℂ)
    (hf : ∀ m, levelRep w r m → ψ m.val.det • A m z = z)
    (hw : ψ (W r).val.det • A (W r) z = s • z) :
    harmonicWitness w L D (fun m y => ψ m.val.det • B m y) Set.univ r s := by
  refine ⟨J z,Set.mem_univ _,h,?_,?_⟩
  · intro m hm
    exact (congrArg (fun y => ψ m.val.det • y) (he m).symm).trans
      ((map_smul J _ _).symm.trans (congrArg J (hf m hm)))
  exact (congrArg (fun y => ψ (W r).val.det • y) (he (W r)).symm).trans
    ((map_smul J _ _).symm.trans ((congrArg J hw).trans (map_smul J _ _)))

variable [Countable F] [IsTotallyReal F]
    (μ : Measure (FinitePGL F)) (ν : InfinitePlace F → Measure RealPGL)
    [μ.IsHaarMeasure] [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume μ ν)
local notation "R" => traceRight μ ν
local notation "I" => harmonicInsert w

def harmonicGlobalWitness (Q : Submodule ℂ H) (ψ : K → ℂ) (r : ℕ) (s : ℂ) :=
  harmonicWitness w L D (fun m z => ψ m.val.det • R (I m) z) (Q : Set H) r s

def harmonicHasSlice (Q : Submodule ℂ H) (σ : L.D.Ω) : Prop :=
  ∃ A : L.D.X σ →ₗᵢ[ℂ] H, (∀ z, A z ∈ Q) ∧
    ∀ m z, A (ρ σ (g m) z) = R (I m) (A z)

/- A level witness in the full summand need not lie in the selected
slice. Project to a translate at the complementary places which is
nonzero on this particular vector. -/
theorem harmonic_summand_witness (P : Submodule ℂ H) (hq : IsClosed (P : Set H))
    (iq : ∀ x, ∀ z ∈ P, R x z ∈ P)
    (irr : ∀ Y : Submodule ℂ H, Y ≤ P → Y ≠ ⊥ → IsClosed (Y : Set H) →
      (∀ x, ∀ z ∈ Y, R x z ∈ Y) → Y = P) (σ : L.D.Ω)
    (hA : harmonicHasSlice w L μ ν P σ) (ψ : K → ℂ) (r : ℕ) (s : ℂ) :
    harmonicGlobalWitness w L D μ ν P ψ r s ↔ harmonicLocalWitness w L D σ ψ r s := by
  obtain ⟨A,hin,hA⟩ := hA
  constructor
  · rintro ⟨z,hz,hn,hf,hw⟩
    have hn' : A (L.h σ) ≠ 0 := by
      intro h
      have e := A.injective (h.trans (map_zero A).symm)
      have hu := L.H.unit σ
      simp [e] at hu
    obtain ⟨J,hJ,ht⟩ := harmonic_slice_total w μ ν L σ A.toContinuousLinearMap hA
      P hq iq irr _ (hin _) hn'
    obtain ⟨b,hb,hz'⟩ := harmonic_find_slice J z hn (ht hz)
    have eq (m : InvertibleAt w) :
        adjoint b (R (I m) z) = ρ σ (g m) (adjoint b z) := by
      have e := harmonic_slice_project b (ContinuousLinearMap.id ℂ H) (R (I m))
        (R (I m)).toContinuousLinearEquiv (ρ σ (g m))
        (ambient_unitary w L.D L.ψ L.P L.h L.H σ (g m)) 1
        (fun x => (one_smul ℂ (R (I m) x)).symm) (hJ b hb m) z
      rw [one_smul] at e
      exact e
    exact harmonic_project_witness w L D (fun m => R (I m)) (fun m => ρ σ (g m))
      (adjoint b) z hz' eq r s ψ hf hw
  apply harmonic_witness_map w L D _ _ _ _ A (fun x _ => hin x)
  intro m z
  dsimp only
  rw [map_smul,hA]

theorem harmonic_global_twist_witness (P P' : Submodule ℂ H) (ψ : K → ℂ) (U : H ≃ₗᵢ[ℂ] H)
    (hmem : ∀ z, U z ∈ P' ↔ z ∈ P)
    (hU : ∀ m z, R (I m) (U z) = ψ m.val.det • U (R (I m) z)) (r : ℕ) (s : ℂ) :
    harmonicGlobalWitness w L D μ ν (P) ψ r s ↔
      harmonicGlobalWitness w L D μ ν (P') 1 r s := by
  constructor
  · apply harmonic_witness_map w L D _ _ _ _ U.toLinearIsometry (fun z => (hmem z).mpr)
    intro m z
    change U (_ • _) = (1:ℂ) • R (I m) (U z)
    rw [one_smul,hU,map_smul]
  have hi (z) (hz : z ∈ P') : U.symm z ∈ P := (hmem _).mp (by rwa [U.apply_symm_apply])
  apply harmonic_witness_map w L D _ _ _ _ U.symm.toLinearIsometry hi
  intro m z
  obtain ⟨x,rfl⟩ := U.surjective z
  change U.symm ((1:ℂ) • R (I m) (U x)) = ψ m.val.det • R (I m) (U.symm (U x))
  rw [one_smul,hU,map_smul,U.symm_apply_apply,U.symm_apply_apply]


/-- The two local models need only have slices in the corresponding
summands. No matching of vectors under U is assumed. -/
theorem harmonic_twist_profile {ι : Type} (C : Submodule ℂ H) (Q : ι → Submodule ℂ H)
    (B : HarmonicSpectrum R C Q) (i j : ι) (σ π : L.D.Ω) (ψ : K → ℂ)
    (U : H ≃ₗᵢ[ℂ] H) (hmem : ∀ z, U z ∈ Q j ↔ z ∈ Q i)
    (hU : ∀ m z, R (I m) (U z) = ψ m.val.det • U (R (I m) z))
    (hσ : harmonicHasSlice w L μ ν (Q i) σ)
    (hπ : harmonicHasSlice w L μ ν (Q j) π) (r : ℕ) (s : ℂ) :
    harmonicLocalWitness w L D σ ψ r s ↔ harmonicLocalWitness w L D π 1 r s := by
  rw [← harmonic_summand_witness w L D μ ν (Q i) (B.closed _) (B.inv _) (B.irr _) σ hσ,
    ← harmonic_summand_witness w L D μ ν (Q j) (B.closed _) (B.inv _) (B.irr _) π hπ]
  exact harmonic_global_twist_witness w L D μ ν (Q i) (Q j) ψ U hmem hU r s

omit [Countable F] [IsTotallyReal F] in
theorem harmonic_unramified_profile (σ π : L.D.Ω) (ψ : K →*₀ ℂ)
    (hs : ∀ x ≠ 0, ψ x ^ 2 = 1) (hu : ∀ x, ‖x‖ = 1 → ψ x = 1)
    (h : ∀ r s, harmonicLocalWitness w L D σ ψ r s ↔ harmonicLocalWitness w L D π 1 r s) :
    (D.label π).1 = (D.label σ).1 ∧
    (labelSign (D.label π).2:ℂ) =
      ψ D.family.a ^ (D.label σ).1 * (labelSign (D.label σ).2:ℂ) := by
  have hc (r : ℕ) : ψ (W r).val.det = ψ D.family.a ^ r := by
    simp [frickeRep,Matrix.det_fin_two,map_pow]
  have forward (r : ℕ) (s : ℂ) (hv : harmonicLocalWitness w L D σ 1 r s) :
      harmonicLocalWitness w L D π 1 r (ψ D.family.a ^ r * s) := by
    apply (h _ _).mp
    obtain ⟨z,hz,hn,hk,he⟩ := hv
    refine ⟨z,hz,hn,?_,?_⟩
    · intro m hm
      simpa only [hu _ hm.1,Pi.one_apply] using hk m hm
    simp only [Pi.one_apply,one_smul] at he
    dsimp only
    rw [hc,he,mul_smul]
  have back (r : ℕ) (s : ℂ) (hv : harmonicLocalWitness w L D π 1 r s) :
      harmonicLocalWitness w L D σ 1 r (ψ D.family.a ^ r * s) := by
    obtain ⟨z,hz,hn,hk,he⟩ := (h _ _).mpr hv
    refine ⟨z,hz,hn,?_,?_⟩
    · intro m hm
      simpa only [hu _ hm.1,Pi.one_apply] using hk m hm
    have sqr : ψ D.family.a ^ r * ψ D.family.a ^ r = 1 := by
      rw [← sq,← pow_mul,mul_comm,pow_mul,hs _ D.family.ne,one_pow]
    dsimp only at he ⊢
    rw [Pi.one_apply,one_smul,mul_smul,← he,hc,smul_smul,sqr,one_smul]
  obtain ⟨hl,he⟩ := harmonic_witness_bound w L D π _ _
    (forward _ _ (harmonic_new_witness w L D σ))
  have hr := (harmonic_witness_bound w L D σ _ _
    (back _ _ (harmonic_new_witness w L D π))).1
  exact ⟨le_antisymm hl hr,he (le_antisymm hl hr)⟩

/-- For positive determinant choose a sign of the square root so
that tr(g)+2u is nonzero. Then (g+uI)^2=(tr(g)+2u)g. -/
theorem harmonic_real_root (a : RealMatˣ) (ha : 0 < a.val.det) :
    ∃ b : RealPGL, b*b = realClass a := by
  let t := a.val 0 0 + a.val 1 1
  obtain ⟨u,hu,he⟩ : ∃ u : ℝ, u^2 = a.val.det ∧ t+2*u ≠ 0 := by
    by_cases h : t+2*Real.sqrt a.val.det = 0
    · refine ⟨-Real.sqrt a.val.det,by rw [neg_sq,Real.sq_sqrt ha.le],?_⟩
      linarith [Real.sqrt_pos.mpr ha]
    exact ⟨_,Real.sq_sqrt ha.le,h⟩
  let M : RealMat := !![a.val 0 0+u,a.val 0 1;a.val 1 0,a.val 1 1+u]
  have hm : M*M = (t+2*u) • a.val := by
    rw [Matrix.det_fin_two] at hu
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M,t,Matrix.mul_apply,Fin.sum_univ_two] <;> nlinarith
  have hn : M.det ≠ 0 := by
    have e := congrArg Matrix.det hm
    rw [Matrix.det_mul,Matrix.det_smul,Fintype.card_fin] at e
    exact left_ne_zero_of_mul (e.trans_ne (mul_ne_zero (pow_ne_zero 2 he) ha.ne'))
  let b := Matrix.GeneralLinearGroup.mkOfDetNeZero M hn
  refine ⟨realClass b,?_⟩
  rw [← map_mul]
  exact ((local_class_iff a (b*b)).mpr ⟨Units.mk0 _ he,hm.symm⟩).symm

def harmonicArch (v : InfinitePlace F) : RealPGL →* TraceGroup F :=
  (1 : RealPGL →* FinitePGL F).prod (MonoidHom.mulSingle (fun _ : InfinitePlace F => RealPGL) v)

def harmonicWeight (P : Submodule ℂ H) (k : InfinitePlace F → ℕ) :=
  ∃ z ∈ P, ∀ v, LowestInput (ν v) (k v) (fun a => R (harmonicArch v a)) z

theorem harmonic_weight_transfer (P P' : Submodule ℂ H) (k : InfinitePlace F → ℕ)
    (χ : TraceGroup F →* ℂ) (hs : ∀ x, χ x ^ 2 = 1)
    (U : H ≃ₗᵢ[ℂ] H) (hmem : ∀ z ∈ P, U z ∈ P')
    (tr : ∀ x z, R x (U z) = χ x • U (R x z))
    (h : harmonicWeight μ ν P k) : harmonicWeight μ ν P' k := by
  obtain ⟨z,hz,hl⟩ := h
  refine ⟨U z,hmem z hz,?_⟩
  intro v
  let r := fun a => R (harmonicArch v a)
  have e (a) : lowestCoeff r (U z) a = lowestCoeff r z a := by
    obtain ⟨m,rfl⟩ := QuotientGroup.mk_surjective a
    change ⟪U z,R (harmonicArch v (realClass m)) (U z)⟫_ℂ = _
    rw [tr,inner_smul_right,U.inner_map_map]
    change χ _ * lowestCoeff r z (realClass m) = lowestCoeff r z (realClass m)
    rcases lt_or_gt_of_ne (real_det_ne m) with hm|hm
    · rw [(hl v).neg m hm,mul_zero]
    obtain ⟨b,hb⟩ := harmonic_real_root m hm
    rw [← hb,map_mul,map_mul,← sq,hs,one_mul]
  have H₁ : ‖U z‖ = 1 := (U.norm_map z).trans (hl v).unit
  refine ⟨(hl v).haar,(hl v).weight,(hl v).even,(hl v).rep,(hl v).cont,H₁,
    fun m hm => (e _).trans ((hl v).pos m hm),fun m hm => (e _).trans ((hl v).neg m hm),?_⟩
  change (∫ a, ‖lowestCoeff r (U z) a‖^2 ∂ν v) = _
  simp_rw [e,U.norm_map]
  exact (hl v).orth


local notation "P₀" => FinitePlace F
local notation "A₀" => AdeleRing (𝓞 F) F

/-- For a global label i on the ρ side, P tests the ordered pair
(π,ρ) at exceptional places. On the ρ side use the actual labels
of the two global summands, and require spherical conductor elsewhere.
No matching of their local newvectors is used. Slice data are
needed only on the holomorphic part of the spectrum. -/
theorem harmonic_conductor_transport {ι : Type} (Q : ι → Submodule ℂ H) (ξ : Measure A₀) (S : Set A₀)
    (D₀ : HarmonicSpectrum R (harmonicCuspSpace μ ν ξ S) Q)
    (χ : mellinClass F →* ℂˣ) (hs : ∀ x, χ x ^ 2 = 1)
    (E : Finset P₀) (n : P₀ → ℕ) (hn : ∀ v ∉ E, n v = 0)
    (fc : ∀ y : A₀ˣ, adjointRayIdele n y → χ (y : mellinClass F) = 1)
    {τ₀ : ∀ v : P₀, fieldAt v → ℂ} {d₀ : P₀ → ℕ}
    (M : ∀ v, TracePlace v (τ₀ v) (d₀ v)) (N : ∀ v, MixedFamily v (M v))
    (σ : ∀ v, ι → (M v).D.Ω)
    (slices : ∀ v i k, harmonicWeight μ ν (Q i) k → harmonicHasSlice v (M v) μ ν (Q i) (σ v i))
    (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (V : ∀ v ∈ E, ∀ a, (M v).D.X a ≃ₗᵢ[ℂ] (M v).D.X (t v a))
    (inter : ∀ v (hv : v ∈ E) a (m : InvertibleAt v) (y : A₀ˣ),
      (∀ j, 0 < (mellinRealUnit j y).val) → (mellinFiniteUnit v y).val = m.val.det →
      (∀ j : P₀, j ≠ v → mellinFiniteUnit j y = 1) →
      ∀ z, (M v).D.ρ (t v a) ((M v).H.e (projAt v m)) (V v hv a z) =
        (χ (y : mellinClass F)).val • V v hv a ((M v).D.ρ a ((M v).H.e (projAt v m)) z))
    (P : P₀ → JointLabel → Prop)
    (sph : ∀ v ∉ E, ∀ a, P v (twistPair (N v).label (t v) a) ↔ ((N v).label a).1 = 0) :
    let b := fun v i => (N v).label (σ v i)
    ∃ (tw : ι → ι) (f : TraceQuotient F → ℂ) (U : H ≃ₗᵢ[ℂ] H),
      Function.Involutive tw ∧ Function.Involutive U ∧
      (∀ i z, U z ∈ Q (tw i) ↔ z ∈ Q i) ∧
      (∀ z, ∀ᵐ y ∂traceVolume μ ν, U z y = f y * z y) ∧
      (∀ y : A₀ˣ, f (leftProjection (diagonalPGL F).range (mellinRepresentative y)) =
        (χ (y : mellinClass F)).val) ∧
      (∀ k i, harmonicWeight μ ν (Q i) k ↔ harmonicWeight μ ν (Q (tw i)) k) ∧
      (∀ v ∈ E, ∀ i k, harmonicWeight μ ν (Q i) k → b v (tw i) = (N v).label (t v (σ v i))) ∧
      (∀ v ∉ E, ∀ i k, harmonicWeight μ ν (Q i) k → (b v (tw i)).1 = (b v i).1) ∧
      ∀ k i, (harmonicWeight μ ν (Q i) k ∧
        (∀ v ∈ E, P v (b v (tw i),b v i)) ∧ (∀ v ∉ E, (b v i).1 = 0)) ↔
        (harmonicWeight μ ν (Q (tw i)) k ∧
          ∀ v, P v (twistPair (N v).label (t v) (σ v (tw i)))) := by
  intro b
  obtain ⟨Ξ,ψ,hc,hΞ,hΓ,hdiag,hdet,hsψ,hu,he⟩ :=
    harmonic_determinant_character χ hs E n hn fc
  obtain ⟨f,U,hf,hl,hi,ht,tr,_⟩ := harmonic_automorphic_twist (diagonalPGL F).range
    (μ.prod (Measure.pi ν)) Ξ hc hΞ hΓ
  obtain ⟨tw,htw,hm,_⟩ := harmonic_summand_involution μ ν ξ S Q D₀ Ξ hΞ f hf hl U hi ht tr
  have wt (k i) := harmonic_weight_transfer μ ν (Q i) (Q (tw i)) k Ξ hΞ U
    (fun z => (hm i z).mpr) tr
  have weight (k i) : harmonicWeight μ ν (Q i) k ↔ harmonicWeight μ ν (Q (tw i)) k :=
    ⟨wt k i,fun hk => by simpa only [htw i] using wt k (tw i) hk⟩
  have profile (v i k) (hk : harmonicWeight μ ν (Q i) k) := harmonic_twist_profile v (M v) (N v) μ ν _ Q D₀ i (tw i)
    (σ v i) (σ v (tw i)) (ψ v) U (hm i)
    (fun m z => by rw [← hdet]; exact tr _ _) (slices v i k hk) (slices v (tw i) k (wt k i hk))
  have bad (v) (hv : v ∈ E) (i k) (hk : harmonicWeight μ ν (Q i) k) : b v (tw i) = (N v).label (t v (σ v i)) := by
    have eq (a) (m : InvertibleAt v) (z) :
        (M v).D.ρ (t v a) ((M v).H.e (projAt v m)) (V v hv a z) =
          ψ v m.val.det • V v hv a ((M v).D.ρ a ((M v).H.e (projAt v m)) z) := by
      obtain ⟨y,hy,ey,ho⟩ := adjoint_local_idele v (Units.mk0 _ m.property)
      have hpos : ∀ j, 0 < (mellinRealUnit j y).val := by simp [hy]
      have e : (mellinFiniteUnit v y).val = m.val.det := by rw [ey]; rfl
      have h := he v y hpos ho
      rw [e] at h
      rw [h]
      exact inter v hv a m y hpos e ho z
    apply harmonic_label_detect v (M v) (N v)
    exact fun r s => (profile v i k hk r s).symm.trans
      (harmonic_local_twist_witness v (M v) (N v) _ _ _ (V v hv _) (eq _) r s)
  have good (v) (hv : v ∉ E) (i k) (hk : harmonicWeight μ ν (Q i) k) : (b v (tw i)).1 = (b v i).1 :=
    (harmonic_unramified_profile v (M v) (N v) _ _ (ψ v) (hsψ v) (hu v hv) (profile v i k hk)).1
  refine ⟨tw,f,U,htw,hi,hm,ht,fun y => (hl _).trans (hdiag y),weight,bad,good,?_⟩
  intro k i
  have pair (hk : harmonicWeight μ ν (Q (tw i)) k) (v) (hv : v ∈ E) :
      twistPair (N v).label (t v) (σ v (tw i)) = (b v (tw i),b v i) := by
    have e := bad v hv (tw i) k hk
    rw [htw] at e
    exact Prod.ext rfl e.symm
  constructor
  · rintro ⟨hk,h₁,h₂⟩
    refine ⟨wt k i hk,?_⟩
    intro v
    by_cases hv : v ∈ E
    · rw [pair (wt k i hk) v hv]; exact h₁ v hv
    exact (sph v hv _).mpr ((good v hv i k hk).trans (h₂ v hv))
  rintro ⟨hk,hp⟩
  have hi' := (weight k i).mpr hk
  refine ⟨hi',?_,?_⟩
  · intro v hv
    rw [← pair hk v hv]
    exact hp v
  intro v hv
  exact (good v hv i k hi').symm.trans ((sph v hv _).mp (hp v))


end QuadraticTwists.Hilbert.Hecke
