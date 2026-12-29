import HilbertHarmonicTwistOverlap

/-! §29, lines 6983–6991 and 7013–7016.
Obtain a total collection of local slices by translating only the
other components of a single tensor. Transfer the spherical parameter
using the equivalence of the global representations. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable trace_product_haar trace_product_right
  localMeas localBorel localProper hHaar
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)

/-- Delete the chosen component, leaving a commuting adelic translate. -/
theorem harmonic_external_factor (x : TraceGroup F) :
    ∃ (y : TraceGroup F) (m : InvertibleAt w), y.1 w = 1 ∧ x = y * harmonicInsert w m := by
  obtain ⟨m,hm⟩ := pglAt_surj w (x.1 w)
  have h : (harmonicInsert w m).1 w = x.1 w :=
    (Pi.mulSingle_eq_same (f:=fun k : FinitePlace F => LocalPGL (fieldAt k)) w _).trans hm
  refine ⟨x * (harmonicInsert w m)⁻¹,m,?_,(inv_mul_cancel_right _ _).symm⟩
  change x.1 w * ((harmonicInsert w m).1 w)⁻¹ = 1
  rw [h,mul_inv_cancel]

theorem harmonic_external_commute (x : TraceGroup F) (hx : x.1 w = 1) (m : InvertibleAt w) :
    x * harmonicInsert w m = harmonicInsert w m * x := by
  apply Prod.ext
  · apply Subtype.ext
    funext j
    change x.1 j * (harmonicInsert w m).1 j = (harmonicInsert w m).1 j * x.1 j
    by_cases h : j = w
    · subst j
      rw [hx,one_mul,mul_one]
    rw [harmonic_insert_other _ _ _ h,mul_one,one_mul]
  change x.2 * 1 = 1 * x.2
  rw [mul_one,one_mul]

variable [Countable F] [IsTotallyReal F]
    (μ : Measure (FinitePGL F)) (ν : InfinitePlace F → Measure RealPGL)
    [μ.IsHaarMeasure] [∀ j, (ν j).IsHaarMeasure]
local notation "Ω" => traceVolume μ ν
local notation "H" => Lp ℂ 2 Ω
local notation "R" => traceRight μ ν

/-- The cyclicity implication for an irreducible summand of the
right regular representation. -/
theorem harmonic_cyclic (Q : Submodule ℂ H) (hq : IsClosed (Q : Set H))
    (iq : ∀ x, ∀ z ∈ Q, R x z ∈ Q)
    (irr : ∀ W : Submodule ℂ H, W ≤ Q → W ≠ ⊥ → IsClosed (W : Set H) →
      (∀ x, ∀ z ∈ W, R x z ∈ W) → W = Q)
    (v : H) (hv : v ∈ Q) (hn : v ≠ 0) :
    (Submodule.span ℂ (Set.range (fun x => R x v))).topologicalClosure = Q := by
  let V := Submodule.span ℂ (Set.range (fun x => R x v))
  apply irr
  · apply Submodule.topologicalClosure_minimal _ _ hq
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact iq _ _ hv
  · intro he
    have h : v ∈ V.topologicalClosure :=
      V.le_topologicalClosure (Submodule.subset_span ⟨1,traceRight_one μ ν v⟩)
    change V.topologicalClosure = ⊥ at he
    rw [he] at h
    exact hn h
  · exact V.isClosed_topologicalClosure
  intro x z hz
  let W := V.topologicalClosure.comap (R x).toLinearEquiv.toLinearMap
  have hW : IsClosed (W : Set H) := V.isClosed_topologicalClosure.preimage (R x).continuous
  have he : V ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    change R x (R y v) ∈ V.topologicalClosure
    exact V.le_topologicalClosure (Submodule.subset_span ⟨x*y,traceRight_mul μ ν x y v⟩)
  exact V.topologicalClosure_minimal he hW hz

variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
local notation "I" => harmonicInsert w
local notation "g" => fun m => L.H.e (projAt w m)

theorem harmonic_slice_total (ρ : L.D.Ω) (A : L.D.X ρ →L[ℂ] H)
    (ha : ∀ m z, A (L.D.ρ ρ (g m) z) = R (I m) (A z))
    (Q : Submodule ℂ H) (hq : IsClosed (Q : Set H))
    (iq : ∀ x, ∀ z ∈ Q, R x z ∈ Q)
    (irr : ∀ W : Submodule ℂ H, W ≤ Q → W ≠ ⊥ → IsClosed (W : Set H) →
      (∀ x, ∀ z ∈ W, R x z ∈ W) → W = Q)
    (u : L.D.X ρ) (hu : A u ∈ Q) (hn : A u ≠ 0) :
    ∃ B : Set (L.D.X ρ →L[ℂ] H),
      (∀ b ∈ B, ∀ m z, b (L.D.ρ ρ (g m) z) = R (I m) (b z)) ∧
      Q ≤ (Submodule.span ℂ {v | ∃ b ∈ B, ∃ z, b z = v}).topologicalClosure := by
  let b := fun x => (R x).toContinuousLinearEquiv.toContinuousLinearMap.comp A
  refine ⟨b '' {x | x.1 w = 1},?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ m z
    change R x (A (L.D.ρ ρ (g m) z)) = R (I m) (R x (A z))
    rw [ha,← traceRight_mul,harmonic_external_commute w x hx,traceRight_mul]
  rw [← harmonic_cyclic μ ν Q hq iq irr _ hu hn]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,m,hy,rfl⟩ := harmonic_external_factor w x
  refine ⟨b y,⟨y,hy,rfl⟩,L.D.ρ ρ (g m) u,?_⟩
  change R y (A _) = R (y * I m) (A u)
  rw [ha,traceRight_mul]

open ContinuousLinearMap
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

/-- The global equivalence is applied before any local projection.
No scalar law for local vectors is required from that equivalence. -/
theorem harmonic_global_transfer (D : MixedFamily w L)
    (hc : BallConductor (F:=F) w τ d)
    (χ : TraceGroup F →* ℂ) (ψ : fieldAt w →*₀ ℂ)
    (unitχ : ∀ z, ‖z‖ = 1 → ψ z = 1)
    (detχ : ∀ m, χ (I m) = ψ m.val.det)
    (ϖ : fieldAt w) (hp : ‖ϖ‖ = q⁻¹)
    (π ρ : L.D.Ω) (hs : (D.label π).1 = 0)
    (P Q : Submodule ℂ H) (hq : IsClosed (Q : Set H))
    (ip : ∀ x, ∀ z ∈ P, R x z ∈ P) (iq : ∀ x, ∀ z ∈ Q, R x z ∈ Q)
    (irr : ∀ W : Submodule ℂ H, W ≤ Q → W ≠ ⊥ → IsClosed (W : Set H) →
      (∀ x, ∀ z ∈ W, R x z ∈ W) → W = Q)
    (Z : P ≃ₗᵢ[ℂ] Q)
    (tw : ∀ x (z : P), (Z ⟨R x z.val,ip x _ z.property⟩).val = χ x • R x (Z z).val)
    (A : L.D.X π →ₗᵢ[ℂ] H) (B : L.D.X ρ →ₗᵢ[ℂ] H)
    (ain : ∀ y, A y ∈ P) (bin : B (L.h ρ) ∈ Q)
    (ha : ∀ m z, A (L.D.ρ π (g m) z) = R (I m) (A z))
    (hb : ∀ m z, B (L.D.ρ ρ (g m) z) = R (I m) (B z)) :
    (D.label ρ).1 = 0 ∧ (harmonicEigen w L D ρ:ℂ) =
      ψ ϖ * (harmonicEigen w L D π:ℂ) ∧
    (D.family.table ρ).table.b * (Real.sqrt q:ℂ) =
      ψ ϖ * (harmonicEigen w L D π:ℂ) := by
  have hn : B (L.h ρ) ≠ 0 := by
    intro h
    have e := B.injective (h.trans (map_zero B).symm)
    have hu := L.H.unit ρ
    simp [e] at hu
  obtain ⟨J,hJ,hspan⟩ := harmonic_slice_total w μ ν L ρ B.toContinuousLinearMap hb
    Q hq iq irr _ bin hn
  let u := oldVector (D.family.table π).table 0
  obtain ⟨hn₀,hu,_⟩ := harmonic_gram_entry w L D hc π hs
  let a := A.toContinuousLinearMap.codRestrict P ain
  let C := Q.subtypeL.comp (Z.toContinuousLinearEquiv.toContinuousLinearMap.comp a)
  have nz : C u ≠ 0 := by
    intro e
    have ez : Z (a u) = 0 := Subtype.ext e
    have ea := Z.injective (ez.trans (map_zero Z).symm)
    have ea' : A u = 0 := congrArg Subtype.val ea
    exact hn₀ (A.injective (ea'.trans (map_zero A).symm))
  have hC (m : InvertibleAt w) (z : L.D.X π) :
      C (L.D.ρ π (g m) z) = χ (I m) • R (I m) (C z) := by
    have he : a (L.D.ρ π (g m) z) = ⟨R (I m) (a z).val,ip _ _ (a z).property⟩ :=
      Subtype.ext (ha m z)
    change (Z (a _)).val = χ _ • R _ (Z (a z)).val
    rw [he,tw]
  obtain ⟨b,hb',hv⟩ := harmonic_find_slice J _ nz (hspan (Z (a u)).property)
  let S := (adjoint b).comp C
  have inter (m : InvertibleAt w) (z : L.D.X π) :
      S (L.D.ρ π (g m) z) = χ (I m) • L.D.ρ ρ (g m) (S z) :=
    harmonic_slice_project b C (R (I m)) (L.D.ρ π (g m)) (L.D.ρ ρ (g m))
      (ambient_unitary w L.D L.ψ L.P L.h L.H ρ (g m)) _ (hC m) (hJ b hb' m) z
  -- Finish with the uniformizer normalization of harmonic_automorphic_overlap.
  let m := frickeRep w D.family.a D.family.ne 1
  obtain ⟨hρ,he⟩ := harmonic_twist_compare w L D hc π ρ S u hu hv
    (fun k hk z => by rw [inter,detχ,unitχ _ hk.1,one_smul]) _ (inter m u)
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans
      (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hnorm : ‖D.family.a‖ = q := by
    rw [← D.family.common ρ]
    exact (D.family.fricke ρ).norm
  have e := unitχ (D.family.a * ϖ) (by rw [norm_mul,hnorm,hp,mul_inv_cancel₀ hq.ne'])
  rw [map_mul,← show m.val.det = D.family.a by simp [m,frickeRep,Matrix.det_fin_two],
    ← detχ,mul_comm] at e
  have eig : (harmonicEigen w L D ρ:ℂ) = ψ ϖ * (harmonicEigen w L D π:ℂ) := by
    simp only [harmonicEigen,Complex.ofReal_mul,he]
    rw [mul_left_comm (ψ ϖ),← mul_assoc (ψ ϖ),e,one_mul]
  refine ⟨hρ,eig,?_⟩
  obtain ⟨_,α,β,_,_,hb₀,hx⟩ := harmonic_satake_coordinate w L D ρ hρ
  rw [hb₀,mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'),
    mul_one,← hx]
  exact eig
variable {ι X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {S : Set (Ideal (𝓞 F))} {k : ℝ}
    {E : Finset (FinitePlace F)} {t : ∀ j : FinitePlace F, fieldAt j → ℂ}
    {N : ∀ j ∈ E, TracePlace j (t j) (localExponent (differentIdeal ℤ (𝓞 F)) j)}
    {component : ∀ j (hj : j ∈ E), ι → (N j hj).D.Ω} {l : Finset ι}
    {r : Places S k → ℕ} {x : ι → Places S k → ℝ}
    {n : InfinitePlace F → ℕ}

/-- The same global equivalence gives all the signed coordinates,
with no hypothesis on how it acts on decomposable vectors. -/
theorem harmonic_packet_transfer {ι' X' : Type} [NormedAddCommGroup X'] [InnerProductSpace ℂ X']
    {S' : Set (Ideal (𝓞 F))} {k' : ℝ}
    {component' : ∀ v (hv : v ∈ E), ι' → (N v hv).D.Ω} {l' : Finset ι'}
    {r' : Places S' k' → ℕ} {x' : ι' → Places S' k' → ℝ}
    (M : PacketModel E t N component l r x ν n X)
    (M' : PacketModel E t N component' l' r' x' ν n X')
    (i : l) (i' : l')
    (bad : ∀ a ∈ E, a.maximalIdeal.asIdeal ∈ S)
    (bad' : ∀ a ∈ E, a.maximalIdeal.asIdeal ∈ S')
    (A : X →ₗᵢ[ℂ] H) (B : X' →ₗᵢ[ℂ] H)
    (ha : ∀ x z, A (M.ρ x z) = R x (A z))
    (hb : ∀ x z, B (M'.ρ x z) = R x (B z))
    (P Q : Submodule ℂ H) (hq : IsClosed (Q : Set H))
    (ip : ∀ x, ∀ z ∈ P, R x z ∈ P) (iq : ∀ x, ∀ z ∈ Q, R x z ∈ Q)
    (irr : ∀ W : Submodule ℂ H, W ≤ Q → W ≠ ⊥ → IsClosed (W : Set H) →
      (∀ x, ∀ z ∈ W, R x z ∈ W) → W = Q)
    (ain : ∀ u, A (M.vector i u) ∈ P)
    (bin : ∀ v, B (M'.vector i' v) ∈ Q)
    (χ : TraceGroup F →* ℂ) (Z : P ≃ₗᵢ[ℂ] Q)
    (tw : ∀ x (z : P), (Z ⟨R x z.val,ip x _ z.property⟩).val = χ x • R x (Z z).val)
    (j : E) (D₀ : MixedFamily j.val (N j.val j.property))
    (hc : BallConductor (F:=F) j.val (t j.val) (localExponent (differentIdeal ℤ (𝓞 F)) j.val))
    (hs : (D₀.label (component j.val j.property i.val)).1 = 0)
    (ψ : fieldAt j.val →*₀ ℂ) (unitχ : ∀ z, ‖z‖ = 1 → ψ z = 1)
    (detχ : ∀ m, χ (harmonicInsert j.val m) = ψ m.val.det)
    (ϖ : fieldAt j.val) (hp : ‖ϖ‖ = (Ideal.absNorm j.val.maximalIdeal.asIdeal:ℝ)⁻¹) :
    let ρ := component' j.val j.property i'.val
    let π := component j.val j.property i.val
    let coord := harmonicEigen j.val (N j.val j.property) D₀
    (D₀.label ρ).1 = 0 ∧ (coord ρ:ℂ) = ψ ϖ * (coord π:ℂ) ∧
    (D₀.family.table ρ).table.b * (Real.sqrt (Ideal.absNorm j.val.maximalIdeal.asIdeal):ℂ) =
      ψ ϖ * (coord π:ℂ) := by
  let u : BadVectors E t N component i.val :=
    fun a => (N a.val a.property).h (component a.val a.property i.val)
  let v : BadVectors E t N component' i'.val :=
    fun a => (N a.val a.property).h (component' a.val a.property i'.val)
  obtain ⟨a,ea,ra⟩ := harmonic_packet_slice M i u j bad
    (fun b _ => (N b.val b.property).H.unit _) μ A ha
  obtain ⟨b,eb,rb⟩ := harmonic_packet_slice M' i' v j bad'
    (fun c _ => (N c.val c.property).H.unit _) μ B hb
  refine harmonic_global_transfer j.val μ ν (N j.val j.property) D₀ hc χ ψ unitχ detχ ϖ hp
    _ _ hs P Q hq ip iq irr Z tw a b ?_ ?_ (fun m z => ra z m) (fun m z => rb z m)
  · intro y
    rw [ea]
    exact ain _
  · rw [eb]
    exact bin _

/-- On the realization π = ρ ⊗ χ one may take P to be exactly
the inverse image of Q under multiplication by χ. This supplies
both the global equivalence and a pair of nonzero twisted vectors
without any assertion about their tensor factorizations. -/
theorem harmonic_twisted_copy
    (χ : TraceGroup F →* ℂ) (cont : Continuous χ) (hs : ∀ x, χ x ^ 2 = 1)
    (hd : ∀ x ∈ (diagonalPGL F).range, χ x = 1)
    (Q : Submodule ℂ H) (hq : IsClosed (Q : Set H))
    (iq : ∀ x, ∀ z ∈ Q, R x z ∈ Q)
    (z₀ : H) (h₀ : z₀ ∈ Q) (hn : z₀ ≠ 0) :
    ∃ (P : Submodule ℂ H) (ip : ∀ x, ∀ z ∈ P, R x z ∈ P) (Z : P ≃ₗᵢ[ℂ] Q),
      IsClosed (P : Set H) ∧
      (∀ x (z : P), (Z ⟨R x z.val,ip x _ z.property⟩).val = χ x • R x (Z z).val) ∧
      ∃ v : H, v ∈ P ∧ v ≠ 0 ∧ ∀ f : TraceQuotient F → ℂ,
        (∀ x, f (leftProjection (diagonalPGL F).range x) = χ x) →
        ∀ᵐ y ∂Ω, z₀ y = f y * v y := by
  obtain ⟨f,T,_,liftχ,inv,ht,tr,_⟩ := harmonic_automorphic_twist (diagonalPGL F).range
    (μ.prod (Measure.pi ν)) χ cont hs hd
  let P := Q.comap T.toLinearEquiv.toLinearMap
  have eq (x z) : T (R x z) = χ x • R x (T z) := by
    change T (R x z) = χ x • rightRegular (diagonalPGL F).range
      (μ.prod (Measure.pi ν)) x (T z)
    rw [tr,smul_smul,← sq,hs,one_smul]
    rfl
  have ip : ∀ x, ∀ z ∈ P, R x z ∈ P := by
    intro x z hz
    change T (R x z) ∈ Q
    rw [eq]
    exact Q.smul_mem _ (iq _ _ hz)
  let U : P →ₗᵢ[ℂ] Q :=
    { toFun := fun z => ⟨T z.val,z.property⟩
      map_add' := fun a b => Subtype.ext (map_add T a.val b.val)
      map_smul' := fun c a => Subtype.ext (map_smul T c a.val)
      norm_map' := fun a => T.norm_map a.val }
  have sur : Function.Surjective U := by
    intro z
    have hz : T z.val ∈ P := by
      change T (T z.val) ∈ Q
      rw [inv z.val]
      exact z.property
    exact ⟨⟨T z.val,hz⟩,Subtype.ext (inv _)⟩
  refine ⟨P,ip,LinearIsometryEquiv.ofSurjective U sur,hq.preimage T.continuous,
    fun x z => eq x z.val,T z₀,?_,?_,?_⟩
  · change T (T z₀) ∈ Q
    rwa [inv z₀]
  · exact fun e => hn (T.injective (e.trans (map_zero T).symm))
  intro b hb
  have ef : f = b := by
    funext y
    obtain ⟨x,rfl⟩ := leftProjection_surj (diagonalPGL F).range y
    rw [liftχ,hb]
  filter_upwards [ht (T z₀)] with y hy
  rwa [inv z₀,ef] at hy

end QuadraticTwists.Hilbert.Hecke
