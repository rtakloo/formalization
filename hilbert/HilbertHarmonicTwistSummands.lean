import HilbertHarmonicDeterminantCharacter
import HilbertAxisRight
import Mathlib.Analysis.InnerProductSpace.Projection

/-! §29, lines 6983–6991 and 7013–7016. Construct the permutation of
irreducible cuspidal summands from the quadratic determinant operator.
The spectrum is the whole multiplicity-free decomposition, before
selection of a conductor or a finite packet. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable trace_product_haar trace_product_right
  localMeas localBorel localProper hHaar adelicMeas adelicBorel
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000

section Spectrum
variable {X G I : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [Group G] (R : G → X ≃ₗᵢ[ℂ] X) (C : Submodule ℂ X) (Q : I → Submodule ℂ X)

/-- The usual multiplicity-one input at line 5518 in its bounded
intertwiner form. Totality means the orthogonal complement of all
the summands inside the cuspidal space is zero. -/
structure HarmonicSpectrum : Prop where
  closed : ∀ i, IsClosed (Q i : Set X)
  mem : ∀ i, Q i ≤ C
  live : ∀ i, ∃ z ∈ Q i, z ≠ 0
  orth : ∀ i j, i ≠ j → ∀ z ∈ Q i, ∀ y ∈ Q j, ⟪z,y⟫_ℂ = 0
  total : ∀ z ∈ C, (∀ i, ∀ y ∈ Q i, ⟪z,y⟫_ℂ = 0) → z = 0
  inv : ∀ i g, ∀ z ∈ Q i, R g z ∈ Q i
  irr : ∀ i (W : Submodule ℂ X), W ≤ Q i → W ≠ ⊥ → IsClosed (W : Set X) →
    (∀ g, ∀ z ∈ W, R g z ∈ W) → W = Q i
  schur : ∀ i j, i ≠ j → ∀ D : X →L[ℂ] X,
    (∀ z ∈ Q i, D z ∈ Q j) → (∀ g, ∀ z ∈ Q i, D (R g z) = R g (D z)) →
    ∀ z ∈ Q i, D z = 0

theorem harmonic_spectral_projection (hm : ∀ g z, R g (R g⁻¹ z) = z)
    (S : HarmonicSpectrum R C Q) (i : I) :
    ∃ p : X →L[ℂ] X, (∀ x, p x ∈ Q i) ∧
      (∀ x, ∀ y ∈ Q i, ⟪x - p x,y⟫_ℂ = 0) ∧ ∀ g x, p (R g x) = R g (p x) := by
  letI : CompleteSpace (Q i) := (S.closed i).completeSpace_coe
  let p := (Q i).subtypeL.comp (Q i).orthogonalProjection
  refine ⟨p,fun x => ((Q i).orthogonalProjection x).property,
    fun x => Submodule.orthogonalProjection_inner_eq_zero x,?_⟩
  intro g x
  refine Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
    (S.inv i g _ ((Q i).orthogonalProjection x).property) ?_
  intro y hy
  rw [← map_sub,← hm g y,(R g).inner_map_map]
  exact Submodule.orthogonalProjection_inner_eq_zero x _ (S.inv i g⁻¹ y hy)

theorem harmonic_commutant_mem (hm : ∀ g z, R g (R g⁻¹ z) = z)
    (S : HarmonicSpectrum R C Q) (D : X →L[ℂ] X)
    (hd : ∀ g x, D (R g x) = R g (D x)) (i : I) (v : X) (hv : v ∈ Q i) (hc : D v ∈ C) :
    D v ∈ Q i := by
  obtain ⟨p,hp,ho,_⟩ := harmonic_spectral_projection R C Q hm S i
  have h : D v - p (D v) = 0 := by
    refine S.total _ (C.sub_mem hc (S.mem i (hp _))) ?_
    intro j y hy
    by_cases e : i = j
    · subst j; exact ho _ _ hy
    obtain ⟨b,hb,hor,he⟩ := harmonic_spectral_projection R C Q hm S j
    have hz : b (D v) = 0 :=
      S.schur i j e (b.comp D) (fun z _ => hb _) (fun g x _ => by
        simp only [ContinuousLinearMap.comp_apply,hd,he]) v hv
    have h₀ := hor (D v) y hy
    rw [hz,sub_zero] at h₀
    rw [inner_sub_left,h₀,S.orth i j e _ (hp _) y hy,sub_zero]
  exact (sub_eq_zero.mp h).symm ▸ hp (D v)


/-- A nonzero projection of Uv to Q j produces a vector in both
U(Q i) and Q j. Indeed U pⱼ U is in the ordinary commutant. -/
theorem harmonic_spectral_overlap (hm : ∀ g z, R g (R g⁻¹ z) = z)
    (S : HarmonicSpectrum R C Q) (χ : G →* ℂ) (U : X ≃ₗᵢ[ℂ] X)
    (hi : Function.Involutive U) (hc : ∀ z ∈ C, U z ∈ C)
    (tr : ∀ g z, R g (U z) = χ g • U (R g z)) (i : I) :
    ∃ j, ∃ z ∈ Q i, z ≠ 0 ∧ U z ∈ Q j := by
  obtain ⟨x,hx,hn⟩ := S.live i
  have nz : U x ≠ 0 := fun h => hn (U.injective (h.trans (map_zero U).symm))
  obtain ⟨j,y,hy,hxy⟩ : ∃ j, ∃ y ∈ Q j, ⟪U x,y⟫_ℂ ≠ 0 := by
    by_contra! h
    exact nz (S.total _ (hc _ (S.mem i hx)) h)
  obtain ⟨p,hp,ho,he⟩ := harmonic_spectral_projection R C Q hm S j
  have hn' : p (U x) ≠ 0 := by
    intro e
    have h := ho (U x) y hy
    rw [e,sub_zero] at h
    exact hxy h
  let u := U.toContinuousLinearEquiv.toContinuousLinearMap
  let D := u.comp (p.comp u)
  have hd (g z) : D (R g z) = R g (D z) := by
    change U (p (U (R g z))) = R g (U (p (U z)))
    rw [tr g (p _),← he,tr g z,map_smul,map_smul,smul_smul]
    have e : χ g * χ g = 1 := by
      have h := tr g (U (R g⁻¹ x))
      rw [hi,hm,tr,hm,map_smul,hi,smul_smul] at h
      exact (smul_left_injective ℂ hn) (h.symm.trans (one_smul _ x).symm)
    rw [e,one_smul]
  refine ⟨j,D x,harmonic_commutant_mem R C Q hm S D hd i x hx
    (hc _ (S.mem j (hp _))),?_,?_⟩
  · exact fun e => hn' (U.injective (e.trans (map_zero U).symm))
  change U (U (p (U x))) ∈ Q j
  rw [hi]; exact hp _

end Spectrum

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "G" => TraceGroup F
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL F))
variable (μ : Measure (FinitePGL F)) (ν : InfinitePlace F → Measure RealPGL)
    [μ.IsHaarMeasure] [∀ j, (ν j).IsHaarMeasure]
local notation "Ω" => traceVolume μ ν
local notation "H" => Lp ℂ 2 Ω
local notation "R" => traceRight μ ν

omit [Countable F] in
theorem harmonic_quadratic_unipotent (χ : G →* ℂ) (hs : ∀ x, χ x ^ 2 = 1) (x : A) :
    χ (axisUnipotent x) = 1 := by
  let y := (2 : F)⁻¹ • x
  have e : y+y = x := by
    rw [← two_smul F y]
    exact smul_inv_smul₀ (by norm_num : (2 : F) ≠ 0) x
  rw [← e,axisUnipotent_add,map_mul,← sq,hs]

/-- Closed span of continuous cuspidal representatives in the
quotient. ξ restricted to S is the chosen additive domain measure. -/
def harmonicCuspSpace (ξ : Measure A) (S : Set A) : Submodule ℂ H :=
  (Submodule.span ℂ {z : H | ∃ φ : TraceQuotient F → ℂ, Continuous φ ∧
    (∀ᵐ y ∂Ω, z y = φ y) ∧
    ∀ g : G, (∫ x in S, φ (q (axisUnipotent x * g)) ∂ξ) = 0}).topologicalClosure

omit [μ.IsHaarMeasure] [∀ j, (ν j).IsHaarMeasure] in
theorem harmonic_cusp_stable (ξ : Measure A) (S : Set A)
    (χ : G →* ℂ) (hs : ∀ x, χ x ^ 2 = 1)
    (f : TraceQuotient F → ℂ) (hf : Continuous f) (hl : ∀ x, f (q x) = χ x)
    (U : H ≃ₗᵢ[ℂ] H) (ht : ∀ z, ∀ᵐ y ∂Ω, U z y = f y * z y) :
    ∀ z ∈ harmonicCuspSpace μ ν ξ S, U z ∈ harmonicCuspSpace μ ν ξ S := by
  let C := harmonicCuspSpace μ ν ξ S
  let W := C.comap U.toLinearEquiv.toLinearMap
  have hw : IsClosed (W : Set H) := (show IsClosed (C : Set H) from
    Submodule.isClosed_topologicalClosure _).preimage U.continuous
  suffices h : C ≤ W from fun _ hz => h hz
  apply Submodule.topologicalClosure_minimal _ _ hw
  apply Submodule.span_le.mpr
  rintro z ⟨φ,hφ,he,hz⟩
  change U z ∈ C
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨fun y => f y * φ y,hf.mul hφ,?_,?_⟩
  · filter_upwards [ht z,he] with y hu hy
    rw [hu,hy]
  intro g
  simp only [hl,map_mul,harmonic_quadratic_unipotent χ hs,one_mul,integral_const_mul,hz,mul_zero]


local notation "C" => harmonicCuspSpace μ ν
variable {I : Type}

/-- The labels are those of the full decomposition. In particular
nothing here assumes the finite family is stable under twisting. -/
theorem harmonic_summand_involution (ξ : Measure A) (S : Set A)
    (Q : I → Submodule ℂ H) (D : HarmonicSpectrum R (C ξ S) Q)
    (χ : G →* ℂ) (hs : ∀ x, χ x ^ 2 = 1)
    (f : TraceQuotient F → ℂ) (hf : Continuous f) (hl : ∀ x, f (q x) = χ x)
    (U : H ≃ₗᵢ[ℂ] H) (hi : Function.Involutive U)
    (ht : ∀ z, ∀ᵐ y ∂Ω, U z y = f y * z y)
    (tr : ∀ g z, R g (U z) = χ g • U (R g z)) :
    ∃ tw : I → I, Function.Involutive tw ∧
      (∀ i z, U z ∈ Q (tw i) ↔ z ∈ Q i) ∧
      ∀ i, ∃ Z : Q i ≃ₗᵢ[ℂ] Q (tw i),
        (∀ z, (Z z).val = U z.val) ∧
        ∀ g (z : Q i), (Z ⟨R g z.val,D.inv i g _ z.property⟩).val = χ g • R g (Z z).val := by
  have hm (g z) : R g (R g⁻¹ z) = z := by
    rw [← traceRight_mul,mul_inv_cancel,traceRight_one]
  have hc := harmonic_cusp_stable μ ν ξ S χ hs f hf hl U ht
  choose tw v hv hn hU using harmonic_spectral_overlap R _ Q hm D χ U hi hc tr
  have hforward (i) : ∀ z ∈ Q i, U z ∈ Q (tw i) :=
    harmonic_twist_subspace (diagonalPGL F).range (μ.prod (Measure.pi ν)) χ hs U tr
      (Q i) (Q (tw i)) (D.closed i) (D.closed _) (D.inv i) (D.inv _) (D.irr i)
      (v i) (hv i) (hn i) (hU i)
  have htw : Function.Involutive tw := by
    intro i
    have h := hforward (tw i) _ (hU i)
    rw [hi] at h
    by_contra e
    exact hn i (inner_self_eq_zero.mp (D.orth _ _ e _ h _ (hv i)))
  have he (i z) : U z ∈ Q (tw i) ↔ z ∈ Q i := by
    refine ⟨fun h => ?_,hforward i z⟩
    have hx := hforward (tw i) _ h
    rwa [htw,hi] at hx
  refine ⟨tw,htw,he,?_⟩
  intro i
  let B : Q i →ₗᵢ[ℂ] Q (tw i) :=
    { toFun := fun z => ⟨U z.val,hforward i _ z.property⟩
      map_add' := fun a b => Subtype.ext (map_add U a.val b.val)
      map_smul' := fun c a => Subtype.ext (map_smul U c a.val)
      norm_map' := fun a => U.norm_map a.val }
  have sur : Function.Surjective B := by
    intro z
    refine ⟨⟨U z.val,(he i _).mp ?_⟩,Subtype.ext (hi z.val)⟩
    rw [hi]; exact z.property
  refine ⟨LinearIsometryEquiv.ofSurjective B sur,fun _ => rfl,?_⟩
  intro g z
  change U (R g z.val) = χ g • R g (U z.val)
  rw [tr,smul_smul,← sq,hs,one_smul]


local notation "P" => FinitePlace F

/-- A single twist permutation and a single family of local signs
for every weight and every finite selection of spectral labels. Only
the two selected rows need equivariant local slices. The two images
of the selected rows need not be disjoint. -/
theorem harmonic_twist_summands (ξ : Measure A) (S : Set A)
    (Q : I → Submodule ℂ H) (D : HarmonicSpectrum R (C ξ S) Q)
    (χ : mellinClass F →* ℂˣ) (hs : ∀ x, χ x ^ 2 = 1)
    (E T : Finset P) (n : P → ℕ) (hn : ∀ w ∉ E, n w = 0)
    (fc : ∀ y : Aˣ, adjointRayIdele n y → χ (y : mellinClass F) = 1)
    (hd : Disjoint E T)
    {τ : ∀ w : P, fieldAt w → ℂ} {d : P → ℕ}
    (L : ∀ w, TracePlace w (τ w) (d w)) (B : ∀ w, MixedFamily w (L w))
    (hc₀ : ∀ w, BallConductor (F:=F) w (τ w) (d w)) :
    ∃ (f : TraceQuotient F → ℂ) (U : H ≃ₗᵢ[ℂ] H) (tw : I → I) (ε : P → ℝ),
      Continuous f ∧ Function.Involutive U ∧ (∀ z, ∀ᵐ y ∂Ω, U z y = f y * z y) ∧
      (∀ y : Aˣ, f (q (mellinRepresentative y)) = (χ (y : mellinClass F)).val) ∧
      Function.Involutive tw ∧ (∀ i z, U z ∈ Q (tw i) ↔ z ∈ Q i) ∧
      (∀ w, |ε w| = 1) ∧
      (∀ w ∉ E, ∀ y : Aˣ, (∀ v, 0 < (mellinRealUnit v y).val) →
        (∀ j : P, j ≠ w → mellinFiniteUnit j y = 1) →
        ‖(mellinFiniteUnit w y).val‖ = (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹ →
        (χ (y : mellinClass F)).val = (ε w:ℂ)) ∧
      ∀ (π : ℕ → Finset I) (component : ∀ w, ℕ → I → (L w).D.Ω),
        let ρ := fun k => (π k).image tw
        let yρ := fun k i (v : T) => Set.projIcc (-2:ℝ) 2 (by norm_num)
          (harmonicEigen v.val (L v.val) (B v.val) (component v.val k i))
        (∀ k i, i ∈ ρ k ↔ tw i ∈ π k) ∧
        ((∀ k, ∀ i ∈ π k, ∀ v : T, ((B v.val).label (component v.val k i)).1 = 0) →
         (∀ k, ∀ i ∈ π k ∪ ρ k, ∀ v : T,
           let w := v.val
           let σ := component w k i
           ∃ b : (L w).D.X σ →ₗᵢ[ℂ] H, (∀ z, b z ∈ Q i) ∧
             ∀ (m : InvertibleAt w) z,
               b ((L w).D.ρ σ ((L w).H.e (projAt w m)) z) = R (harmonicInsert w m) (b z)) →
         ∀ k, ∀ i ∈ ρ k, ∀ v : T,
           ((B v.val).label (component v.val k i)).1 = 0 ∧
           ((yρ k i v).val:ℂ) = ((B v.val).family.table (component v.val k i)).table.b *
             (Real.sqrt (Ideal.absNorm v.val.maximalIdeal.asIdeal):ℂ) ∧
           yρ k i v = Set.projIcc (-2:ℝ) 2 (by norm_num)
             (ε v.val * harmonicEigen v.val (L v.val) (B v.val) (component v.val k (tw i)))) := by
  obtain ⟨Ξ,ψ,hc,hΞ,hΓ,hdiag,hdet,hsψ,hu,he⟩ :=
    harmonic_determinant_character χ hs E n hn fc
  obtain ⟨f,U,hf,hl,hi,ht,tr,_⟩ := harmonic_automorphic_twist (diagonalPGL F).range
    (μ.prod (Measure.pi ν)) Ξ hc hΞ hΓ
  obtain ⟨tw,htw,hm,hZ⟩ := harmonic_summand_involution μ ν ξ S Q D Ξ hΞ f hf hl U hi ht tr
  choose ε hε hv using (show ∀ w : P, ∃ e : ℝ, |e| = 1 ∧
      (w ∉ E → ∀ x, ‖x‖ = (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹ → ψ w x = (e:ℂ)) by
    intro w
    by_cases hw : w ∈ E
    · exact ⟨1,abs_one,fun h => (h hw).elim⟩
    obtain ⟨e,h,h',_⟩ := harmonic_uniformizer_sign w (ψ w) (hsψ w) (hu w hw)
    exact ⟨e,h,fun _ => h'⟩)
  refine ⟨f,U,tw,ε,hf,hi,ht,fun y => (hl _).trans (hdiag y),htw,hm,hε,?_,?_⟩
  · intro w hw y hy ho h
    exact (he w y hy ho).symm.trans (hv w hw _ h)
  intro π component ρ yρ
  have hp (k i) : i ∈ ρ k ↔ tw i ∈ π k := by
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      rwa [htw]
    exact fun h => Finset.mem_image.mpr ⟨tw i,h,htw i⟩
  refine ⟨hp,?_⟩
  intro sph slices k i h v
  have hw : v.val ∉ E := fun e => Finset.disjoint_left.mp hd e v.property
  have hπ := (hp k i).mp h
  obtain ⟨a,ha,ea⟩ := slices k _ (Finset.mem_union_left _ hπ) v
  obtain ⟨b,hb,eb⟩ := slices k i (Finset.mem_union_right _ h) v
  obtain ⟨p,ep⟩ := completion_generator v.val.maximalIdeal
  have he' := prime_norm _ _ ep
  have hZ' : ∃ Z : Q (tw i) ≃ₗᵢ[ℂ] Q i,
      ∀ g (z : Q (tw i)), (Z ⟨R g z.val,D.inv (tw i) g _ z.property⟩).val =
        Ξ g • R g (Z z).val := by
    have t := hZ (tw i)
    rw [htw] at t
    obtain ⟨Z,_,hz⟩ := t
    exact ⟨Z,hz⟩
  obtain ⟨Z,hz⟩ := hZ'
  obtain ⟨hρ,hy,hb'⟩ := harmonic_global_transfer v.val μ ν (L v.val) (B v.val)
    (hc₀ v.val) Ξ (ψ v.val) (hu _ hw) (hdet _) _ he' _ _ (sph k _ hπ v)
    (Q (tw i)) (Q i) (D.closed _) (D.inv _) (D.inv _) (D.irr _) Z hz a b ha (hb _) ea eb
  rw [hv _ hw _ he',← Complex.ofReal_mul] at hy
  have heq := Complex.ofReal_injective hy
  refine ⟨hρ,?_,?_⟩
  · have bound : |harmonicEigen v.val (L v.val) (B v.val) (component v.val k i)| ≤ 2 :=
      (harmonic_satake_coordinate v.val (L v.val) (B v.val) _ hρ).1
    unfold yρ
    rw [Set.projIcc_of_mem _ (abs_le.mp bound),hb',hv _ hw _ he',← Complex.ofReal_mul]
    exact hy
  unfold yρ
  rw [heq]


end QuadraticTwists.Hilbert.Hecke
