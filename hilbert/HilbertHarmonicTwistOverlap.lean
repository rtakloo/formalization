import HilbertHarmonicTwistGram
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! §29, lines 6983–6991 and 7013–7016. The quadratic twist on
the whole quotient Hilbert space. Transport the compact-fixed
condition and compare Fricke matrix coefficients across local
slices by adjunction, without identifying any two pure tensors. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000

theorem harmonic_mask_involution {Y : Type} [MeasurableSpace Y] (ν : Measure Y)
    (f : Y → ℂ) (hf : Measurable f) (hs : ∀ y, f y ^ 2 = 1) :
    ∃ T : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν, Function.Involutive T ∧
      ∀ u, ∀ᵐ y ∂ν, T u y = f y * u y := by
  have hn (u : Lp ℂ 2 ν) (y) : ‖f y * u y‖ = ‖u y‖ := by
    rcases sq_eq_one_iff.mp (hs y) with h|h <;> simp [h]
  have hm (u : Lp ℂ 2 ν) : MemLp (fun y => f y * u y) 2 ν :=
    (Lp.memLp u).norm.mono' (hf.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
      (Filter.Eventually.of_forall fun y => (hn u y).le)
  let M := fun u => (hm u).toLp _
  have he (u) : ∀ᵐ y ∂ν, M u y = f y * u y := (hm u).coeFn_toLp
  have hi : Function.Involutive M := by
    intro u
    apply Lp.ext
    filter_upwards [he (M u),he u] with y h h'
    rw [h,h',← mul_assoc,← sq,hs,one_mul]
  let A : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν :=
    { toFun := M
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [he (u+v),he u,he v,Lp.coeFn_add u v,Lp.coeFn_add (M u) (M v)]
          with y h a b c d
        rw [h,d,c,Pi.add_apply,Pi.add_apply,a,b,mul_add]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [he (c • u),he u,Lp.coeFn_smul c u,Lp.coeFn_smul c (M u)]
          with y h a b e
        rw [RingHom.id_apply,h,b,e,Pi.smul_apply,Pi.smul_apply,a,smul_eq_mul,smul_eq_mul,
          mul_left_comm]
      norm_map' := by
        intro u
        have hh : ∀ᵐ y ∂ν, ‖M u y‖ = ‖u y‖ := by
          filter_upwards [he u] with y h
          rw [h,hn]
        exact le_antisymm (Lp.norm_le_norm_of_ae_le (hh.mono fun _ h => h.le))
          (Lp.norm_le_norm_of_ae_le (hh.mono fun _ h => h.ge)) }
  exact ⟨LinearIsometryEquiv.ofSurjective A hi.surjective,hi,he⟩

section Quotient
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [Countable Γ]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
local notation "Ω" => leftVolume Γ μ
local notation "H" => Lp ℂ 2 Ω

theorem harmonic_automorphic_twist (χ : G →* ℂ) (hc : Continuous χ)
    (hs : ∀ g, χ g ^ 2 = 1) (hΓ : ∀ g ∈ Γ, χ g = 1) :
    ∃ (f : G ⧸ Γ → ℂ) (T : H ≃ₗᵢ[ℂ] H), Continuous f ∧
      (∀ x, f (leftProjection Γ x) = χ x) ∧ Function.Involutive T ∧
      (∀ u, ∀ᵐ y ∂Ω, T u y = f y * u y) ∧
      (∀ g u, rightRegular Γ μ g (T u) = χ g • T (rightRegular Γ μ g u)) ∧
      (∀ g u, rightRegular Γ μ g (T u) = T u ↔ rightRegular Γ μ g u = χ g • u) := by
  choose r hr using leftProjection_surj Γ
  let f := fun y => χ (r y)
  have he (x) : f (leftProjection Γ x) = χ x := by
    obtain ⟨γ,h⟩ := (leftProjection_fiber Γ _ x).mp (hr _)
    change χ (r _) = _
    rw [h,show γ • x = γ.val * x from rfl,map_mul,hΓ _ γ.property,one_mul]
  have hf : Continuous f := by
    apply ((leftProjection_open Γ).isQuotientMap (leftProjection_cont Γ)
      (leftProjection_surj Γ)).continuous_iff.mpr
    exact (show f ∘ leftProjection Γ = χ from funext he).symm ▸ hc
  letI := leftProjection_opens Γ
  obtain ⟨T,hi,ht⟩ := harmonic_mask_involution Ω f hf.measurable (fun y => hs (r y))
  have tr (g u) : rightRegular Γ μ g (T u) = χ g • T (rightRegular Γ μ g u) := by
    apply Lp.ext
    filter_upwards [rightRegular_ae Γ μ g (T u),rightRegular_ae Γ μ g u,
      (quotientRight_preserving Γ μ g).quasiMeasurePreserving.ae (ht u),
      ht (rightRegular Γ μ g u),Lp.coeFn_smul (χ g) (T (rightRegular Γ μ g u))]
      with y hv hu h a b
    rw [hv,h,b,Pi.smul_apply,a,hu,smul_eq_mul]
    obtain ⟨x,rfl⟩ := leftProjection_surj Γ y
    rw [quotientRight_project,he,he,map_mul]
    ring
  refine ⟨f,T,hf,he,hi,ht,tr,?_⟩
  intro g u
  rw [tr,← map_smul,T.injective.eq_iff]
  constructor
  · intro e
    rw [← e,smul_smul,← sq,hs,one_smul,e]
  · intro e
    rw [e,smul_smul,← sq,hs,one_smul]

/-- Propagate one vector by irreducibility. The intersection is closed
before taking the irreducibility step. -/
theorem harmonic_twist_subspace (χ : G →* ℂ) (hs : ∀ x, χ x ^ 2 = 1)
    (T : H ≃ₗᵢ[ℂ] H)
    (tr : ∀ x z, rightRegular Γ μ x (T z) = χ x • T (rightRegular Γ μ x z))
    (P Q : Submodule ℂ H) (hp : IsClosed (P : Set H)) (hq : IsClosed (Q : Set H))
    (ip : ∀ x, ∀ z ∈ P, rightRegular Γ μ x z ∈ P)
    (iq : ∀ x, ∀ z ∈ Q, rightRegular Γ μ x z ∈ Q)
    (irr : ∀ W : Submodule ℂ H, W ≤ P → W ≠ ⊥ → IsClosed (W : Set H) →
      (∀ x, ∀ z ∈ W, rightRegular Γ μ x z ∈ W) → W = P)
    (v : H) (hv : v ∈ P) (hn : v ≠ 0) (ht : T v ∈ Q) :
    ∀ z ∈ P, T z ∈ Q := by
  let W := P ⊓ Q.comap T.toLinearEquiv.toLinearMap
  have hw : W = P := by
    apply irr W inf_le_left
    · intro h
      have he : v ∈ W := ⟨hv,ht⟩
      rw [h] at he
      exact hn he
    · exact hp.inter (hq.preimage T.continuous)
    · intro x z hz
      refine ⟨ip x z hz.1,?_⟩
      change T (rightRegular Γ μ x z) ∈ Q
      have h := Q.smul_mem (χ x) (iq x (T z) hz.2)
      rwa [tr,smul_smul,← sq,hs,one_smul] at h
  intro z hz
  exact (show z ∈ W from hw.symm ▸ hz).2

end Quotient

section Slices
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d) (D : MixedFamily w L)
local notation "G₀" => L.H.e (projAt w (frickeRep w D.family.a D.family.ne 1))
local notation "V" => invariantSpace L.D (D.family.levels 0)
local notation "g" => fun m => L.H.e (projAt w m)
open ContinuousLinearMap
attribute [local instance] localMeas localBorel localProper hHaar

theorem harmonic_gram_fixed (hc : BallConductor (F:=F) w τ d)
    (σ : L.D.Ω) (u z : L.D.X σ) (hu : u ∈ V σ) (hz : z ∈ V σ) (hn : u ≠ 0) :
    (D.label σ).1 = 0 ∧ ⟪z,L.D.ρ σ G₀ u⟫_ℂ = (D.x σ:ℂ) * ⟪z,u⟫_ℂ := by
  letI := D.family.finite 0 σ
  have hp : 0 < Module.finrank ℂ (V σ) := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨u,hu⟩,fun h => hn (congrArg Subtype.val h)⟩
  have hd : Module.finrank ℂ (V σ) = 1-(D.label σ).1 := D.family.dim 0 σ
  have hs : (D.label σ).1 = 0 := by omega
  obtain ⟨ha,hm,he⟩ := harmonic_gram_entry w L D hc σ hs
  let a := oldVector (D.family.table σ).table 0
  have h0 : (⟨a,hm⟩ : V σ) ≠ 0 := fun h => ha (congrArg Subtype.val h)
  have lin (x : L.D.X σ) (hx : x ∈ V σ) : ∃ b : ℂ, b • a = x := by
    obtain ⟨b,hb⟩ := exists_smul_eq_of_finrank_eq_one (show Module.finrank ℂ (V σ) = 1 by omega)
      h0 (⟨x,hx⟩ : V σ)
    exact ⟨b,congrArg Subtype.val hb⟩
  obtain ⟨b,hb⟩ := lin u hu
  obtain ⟨c,hc'⟩ := lin z hz
  change ⟪a,L.D.ρ σ G₀ a⟫_ℂ = _ * ⟪a,a⟫_ℂ at he
  refine ⟨hs,?_⟩
  rw [← hb,← hc',map_smul,inner_smul_left,inner_smul_right,he,inner_smul_left,inner_smul_right]
  ring

/-- An ambient symmetry intertwining two embeddings gives a local
intertwining map by projection. It need not be surjective. -/
theorem harmonic_slice_project {X Y Z : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    (B : Y →L[ℂ] Z) (A : X →L[ℂ] Z) (R : Z ≃ₗᵢ[ℂ] Z)
    (P : X ≃L[ℂ] X) (Q : Y ≃L[ℂ] Y)
    (hq : ∀ y z, ⟪Q y,Q z⟫_ℂ = ⟪y,z⟫_ℂ) (c : ℂ)
    (ha : ∀ u, A (P u) = c • R (A u)) (hb : ∀ v, B (Q v) = R (B v)) (u : X) :
    adjoint B (A (P u)) = c • Q (adjoint B (A u)) := by
  apply ext_inner_left ℂ
  intro y
  obtain ⟨v,rfl⟩ := Q.surjective y
  rw [adjoint_inner_right,ha,hb,inner_smul_right,R.inner_map_map,
    inner_smul_right,hq,adjoint_inner_right]

theorem harmonic_twist_compare (hc : BallConductor (F:=F) w τ d)
    (π ρ : L.D.Ω) (S : L.D.X π →L[ℂ] L.D.X ρ)
    (u : L.D.X π) (hu : u ∈ V π) (hn : S u ≠ 0)
    (he : ∀ m, levelRep w 0 m → ∀ x, S (L.D.ρ π (g m) x) = L.D.ρ ρ (g m) (S x))
    (c : ℂ) (hf : S (L.D.ρ π G₀ u) = c • L.D.ρ ρ G₀ (S u)) :
    (D.label ρ).1 = 0 ∧ (D.x π:ℂ) = c * (D.x ρ:ℂ) := by
  have hu0 : u ≠ 0 := fun h => hn (h.symm ▸ map_zero S)
  have hv : S u ∈ V ρ := by
    intro k hk
    obtain ⟨m,hm,rfl⟩ := (D.family.member 0 _).mp hk
    exact (he m hm u).symm.trans (congrArg S (hu _ hk))
  have hz : adjoint S (S u) ∈ V π := by
    intro k hk
    obtain ⟨m,hm,rfl⟩ := (D.family.member 0 _).mp hk
    apply ext_inner_left ℂ
    intro y
    obtain ⟨v,rfl⟩ := (L.D.ρ π (g m)).surjective y
    change ⟪L.D.ρ π (g m) v,L.D.ρ π (g m) (adjoint S (S u))⟫_ℂ = _
    refine (ambient_unitary w L.D L.ψ L.P L.h L.H π (g m) v (adjoint S (S u))).trans ?_
    change ⟪v,adjoint S (S u)⟫_ℂ = _
    rw [adjoint_inner_right,adjoint_inner_right,he m hm]
    exact ((ambient_unitary w L.D L.ψ L.P L.h L.H ρ (g m) (S v) (S u)).trans
      rfl).symm.trans (congrArg (fun z => ⟪L.D.ρ ρ (g m) (S v),z⟫_ℂ) (hv _ hk))
  have hp := (harmonic_gram_fixed w L D hc π u _ hu hz hu0).2
  obtain ⟨hs,hr⟩ := harmonic_gram_fixed w L D hc ρ (S u) _ hv hv hn
  rw [adjoint_inner_left,adjoint_inner_left,hf,inner_smul_right,hr,← mul_assoc] at hp
  exact ⟨hs,mul_right_cancel₀ (mt (inner_self_eq_zero (𝕜:=ℂ)).mp hn) hp.symm⟩


theorem harmonic_find_slice {Z Y : Type}
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (B : Set (Y →L[ℂ] Z)) (v : Z) (hn : v ≠ 0)
    (hv : v ∈ (Submodule.span ℂ {z | ∃ b ∈ B, ∃ y, b y = z}).topologicalClosure) :
    ∃ b ∈ B, adjoint b v ≠ 0 := by
  by_contra! hall
  let K := Submodule.span ℂ ({v} : Set Z)
  have hle : Submodule.span ℂ {z | ∃ b ∈ B, ∃ y, b y = z} ≤ Kᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,hb,y,rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [← adjoint_inner_left,hall b hb,inner_zero_left]
  have hv' : v ∈ Kᗮ := closure_minimal (show
    (↑(Submodule.span ℂ {z | ∃ b ∈ B, ∃ y, b y = z}) : Set Z) ⊆ Kᗮ from hle)
      K.isClosed_orthogonal hv
  exact hn ((inner_self_eq_zero (𝕜:=ℂ)).mp
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv'))


attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable trace_product_haar trace_product_right
variable [Countable F] [IsTotallyReal F]
    (μ : Measure (FinitePGL F)) (ν : InfinitePlace F → Measure RealPGL)
    [μ.IsHaarMeasure] [∀ j, (ν j).IsHaarMeasure]
local notation "Γ₀" => MonoidHom.range (diagonalPGL F)
local notation "Ω₀" => traceVolume μ ν
local notation "H₀" => Lp ℂ 2 Ω₀
local notation "R" => fun m => traceRight μ ν (harmonicInsert w m)
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

/-- For a fixed auxiliary place, the twisted vector needs only to
belong to the representation generated by the original local slices.
The original vector need not be decomposable. The input on those
slices is equivariance, as supplied by harmonic_packet_slice. -/
theorem harmonic_automorphic_overlap (hc : BallConductor (F:=F) w τ d)
    (χ : TraceGroup F →* ℂ) (cont : Continuous χ) (hs : ∀ x, χ x ^ 2 = 1)
    (hd : ∀ x ∈ Γ₀, χ x = 1)
    (ψ : fieldAt w →*₀ ℂ) (unitχ : ∀ z, ‖z‖ = 1 → ψ z = 1)
    (detχ : ∀ m, χ (harmonicInsert w m) = ψ m.val.det)
    (ϖ : fieldAt w) (hp : ‖ϖ‖ = q⁻¹)
    (π ρ : L.D.Ω) (u : L.D.X π) (hu : u ∈ V π)
    (A : L.D.X π →L[ℂ] H₀) (hn : A u ≠ 0)
    (ha : ∀ m z, A (L.D.ρ π (g m) z) = R m (A z))
    (B : Set (L.D.X ρ →L[ℂ] H₀))
    (hb : ∀ b ∈ B, ∀ m z, b (L.D.ρ ρ (g m) z) = R m (b z))
    (P Q : Submodule ℂ H₀) (hp₀ : IsClosed (P : Set H₀)) (hq₀ : IsClosed (Q : Set H₀))
    (ip : ∀ x, ∀ z ∈ P, traceRight μ ν x z ∈ P)
    (iq : ∀ x, ∀ z ∈ Q, traceRight μ ν x z ∈ Q)
    (irr : ∀ W : Submodule ℂ H₀, W ≤ P → W ≠ ⊥ → IsClosed (W : Set H₀) →
      (∀ x, ∀ z ∈ W, traceRight μ ν x z ∈ W) → W = P)
    (hA : A u ∈ P)
    (spanρ : Q ≤ (Submodule.span ℂ {v | ∃ b ∈ B, ∃ y, b y = v}).topologicalClosure)
    (v₀ z₀ : H₀) (hv₀ : v₀ ∈ P) (hn₀ : v₀ ≠ 0) (hz₀ : z₀ ∈ Q)
    (tw : ∀ f : TraceQuotient F → ℂ, (∀ x, f (leftProjection Γ₀ x) = χ x) →
      ∀ᵐ y ∂Ω₀, z₀ y = f y * v₀ y) :
    (D.label ρ).1 = 0 ∧ (harmonicEigen w L D ρ:ℂ) =
      ψ ϖ * (harmonicEigen w L D π:ℂ) ∧
    (D.family.table ρ).table.b * (Real.sqrt q:ℂ) =
      ψ ϖ * (harmonicEigen w L D π:ℂ) := by
  obtain ⟨f,T,_,liftχ,_,ht,tr,_⟩ := harmonic_automorphic_twist Γ₀
    (μ.prod (Measure.pi ν)) χ cont hs hd
  have nz : T (A u) ≠ 0 := fun e => hn (T.injective (e.trans (map_zero T).symm))
  have ht₀ : T v₀ = z₀ := by
    apply Lp.ext
    filter_upwards [ht v₀,tw f liftχ] with y hy hy'
    exact hy.trans hy'.symm
  have hi := harmonic_twist_subspace Γ₀ (μ.prod (Measure.pi ν)) χ hs T tr P Q
    hp₀ hq₀ ip iq irr v₀ hv₀ hn₀ (ht₀.symm ▸ hz₀) (A u) hA
  obtain ⟨b,hb',hv⟩ := harmonic_find_slice B _ nz (spanρ hi)
  let C := T.toContinuousLinearEquiv.toContinuousLinearMap.comp A
  let S := (adjoint b).comp C
  have inter (m : InvertibleAt w) (z : L.D.X π) :
      S (L.D.ρ π (g m) z) = χ (harmonicInsert w m) • L.D.ρ ρ (g m) (S z) := by
    refine harmonic_slice_project b C (R m) (L.D.ρ π (g m)) (L.D.ρ ρ (g m))
      (ambient_unitary w L.D L.ψ L.P L.h L.H ρ (g m)) _ ?_ (hb b hb' m) z
    intro v
    change T (A (L.D.ρ π (g m) v)) =
      χ (harmonicInsert w m) • rightRegular Γ₀ (μ.prod (Measure.pi ν)) (harmonicInsert w m) (T (A v))
    rw [ha,tr,smul_smul,← sq,hs,one_smul]
    rfl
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

end Slices
end QuadraticTwists.Hilbert.Hecke
