import HilbertWhittakerBadAction
import HilbertPairMultilinear
import HilbertPacketPairing
import HilbertHarmonicHeckeTwist
import HilbertLevelGram
import HilbertRightRegular

/-! §§22 and 29, lines 5114–5123, 6990–6991 and 7004–7021.
Read the signed coordinate from the level-one Gram entry of §23.
Use the actual right translation on an arithmetic quotient and one
spherical pure tensor on each side of the twist. This avoids assuming
an equivalence of local Hilbert models or a shell integral formula for
the twist comparison. The separate polynomial trace calculation still
uses the spherical Hecke action. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate
attribute [local instance] localMeas localBorel localProper hHaar
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d) (D : MixedFamily w L)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "M" => ambientKirillov w L.D L.ψ L.P L.h L.H
local notation "R" => ambientRealization w L.D L.ψ L.P L.h L.H
local notation "a₁" => frickeRep w D.family.a D.family.ne 1
local notation "g₁" => L.H.e (projAt w a₁)

theorem harmonic_gram_entry (hc : BallConductor (F:=F) w τ d)
    (σ : L.D.Ω) (hs : (D.label σ).1 = 0) :
    let z := oldVector (D.family.table σ).table 0
    z ≠ 0 ∧ z ∈ invariantSpace L.D (D.family.levels 0) σ ∧
    ⟪z,L.D.ρ σ g₁ z⟫_ℂ = (D.x σ:ℂ) * ⟪z,z⟫_ℂ := by
  intro z
  let T := D.family.table σ
  let B := D.family.fricke σ
  refine ⟨?_,?_,?_⟩
  · intro hz
    have hz' : T.table.W 0 = 0 := T.table.embedding (hz.trans (map_zero T.table.embed).symm)
    obtain ⟨i⟩ := T.table.u
    have he := T.table.values 0 0 i
    simp [hz',T.table.zero] at he
  · intro g hg
    obtain ⟨m,hm,rfl⟩ := (D.family.member 0 g).mp hg
    exact T.fixed m (by rw [hs]; exact hm)
  obtain ⟨U,hu⟩ := realize_unit w L.D L.ψ L.P (place_normalized_character w L hc)
  let C := familyCutoff w L.D L.ψ L.P L.h L.H D.label D.x D.family hu σ
  let H := unitLevelOfDim T.table C.U (C.E 1) C.mask (L.H.unit σ) C.us (C.es 1)
    (C.dim 1) (translate_fixed w M R σ T (C.E 1) (C.fixed 1))
  have hF := matrix_level_fricke w M R T B (ambient_unitary w L.D L.ψ L.P L.h L.H)
    (D.x σ:ℂ) C.satake C.special
  have he := ((level_one_gram T.table C.U (C.E 1) H hF
    (fun u v => ambient_unitary w L.D L.ψ L.P L.h L.H σ (frickeAt w M R B.a B.ne 1) u v)).1 hs).2.1
  rw [← (hF.swap hs).1,common_fricke w L.D L.ψ L.P L.h L.H D.label D.x D.family] at he
  exact he

theorem harmonic_spherical_gram (hc : BallConductor (F:=F) w τ d)
    (σ : L.D.Ω) (v : L.D.X σ) (hv : v ∈ invariantSpace L.D (D.family.levels 0) σ)
    (hn : ‖v‖ = 1) :
    (D.label σ).1 = 0 ∧ ⟪v,L.D.ρ σ g₁ v⟫_ℂ = (D.x σ:ℂ) := by
  let V := invariantSpace L.D (D.family.levels 0) σ
  letI := D.family.finite 0 σ
  have hdim : 0 < Module.finrank ℂ V := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨v,hv⟩,fun h => by
      have e : v = 0 := congrArg Subtype.val h
      simp [e] at hn⟩
  have hd : Module.finrank ℂ V = 1-(D.label σ).1 := D.family.dim 0 σ
  have hs : (D.label σ).1 = 0 := by omega
  obtain ⟨hz,hm,he⟩ := harmonic_gram_entry w L D hc σ hs
  let z := oldVector (D.family.table σ).table 0
  have h0 : (⟨z,hm⟩ : V) ≠ 0 := fun h => hz (congrArg Subtype.val h)
  obtain ⟨b,hb⟩ := exists_smul_eq_of_finrank_eq_one (show Module.finrank ℂ V = 1 by omega)
    h0 (⟨v,hv⟩ : V)
  have e : b • z = v := congrArg Subtype.val hb
  refine ⟨hs,?_⟩
  have h : ⟪v,v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,hn]; simp
  change ⟪z,L.D.ρ σ g₁ z⟫_ℂ = _ * ⟪z,z⟫_ℂ at he
  rw [← e,inner_smul_left,inner_smul_right] at h
  rw [← e,map_smul,inner_smul_left,inner_smul_right,he]
  linear_combination (D.x σ:ℂ) * h

section Quotient
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [Countable Γ]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
local notation "Ω" => leftVolume Γ μ
local notation "H" => Lp ℂ 2 Ω

/-- Evaluate a twisted matrix coefficient in the quotient. The almost
everywhere equalities are used for a fixed translate at a time. -/
theorem harmonic_quotient_coefficient
    (χ : G →* ℂ) (sqχ : ∀ g, χ g ^ 2 = 1)
    (fχ : G ⧸ Γ → ℂ) (liftχ : ∀ x, fχ (leftProjection Γ x) = χ x)
    (u v : H) (tw : ∀ᵐ y ∂Ω, v y = fχ y * u y) (g : G) :
    ⟪v,rightRegular Γ μ g v⟫_ℂ = χ g * ⟪u,rightRegular Γ μ g u⟫_ℂ ∧
    (χ g = 1 → rightRegular Γ μ g u = u → rightRegular Γ μ g v = v) := by
  have tr : ∀ᵐ y ∂Ω, rightRegular Γ μ g v y =
      χ g * (fχ y * rightRegular Γ μ g u y) := by
    filter_upwards [rightRegular_ae Γ μ g v,rightRegular_ae Γ μ g u,
      (quotientRight_preserving Γ μ g).quasiMeasurePreserving.ae tw] with y hv hu hw
    rw [hv,hu,hw]
    obtain ⟨x,rfl⟩ := leftProjection_surj Γ y
    rw [quotientRight_project,liftχ,liftχ,map_mul]
    ring
  constructor
  · rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def,← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [tw,tr] with y hy ht
    rw [hy,ht]
    obtain ⟨x,rfl⟩ := leftProjection_surj Γ y
    rw [liftχ]
    rcases sq_eq_one_iff.mp (sqχ x) with e|e <;>
      simp only [e,one_mul,neg_mul,inner_neg_left,inner_neg_right,mul_neg,neg_neg,
        ← smul_eq_mul,inner_smul_right,one_smul,neg_smul]
  · intro he hu
    apply Lp.ext
    filter_upwards [tw,tr] with y hy ht
    rw [ht,hu,he,one_mul,hy]

/-- A packet slice at a finite place. Only the orbit of its chosen
vector is used. Specialize G to TraceGroup, Γ to the rational diagonal,
and the two maps to pure tensors with fixed unit vectors elsewhere. -/
theorem harmonic_quotient_twist
    (hc : BallConductor (F:=F) w τ d)
    (insertAt : InvertibleAt w → G)
    (χ : G →* ℂ) (sqχ : ∀ g, χ g ^ 2 = 1)
    (fχ : G ⧸ Γ → ℂ) (liftχ : ∀ x, fχ (leftProjection Γ x) = χ x)
    (ψ : K →*₀ ℂ) (unitχ : ∀ z, ‖z‖ = 1 → ψ z = 1)
    (detχ : ∀ m, χ (insertAt m) = ψ m.val.det)
    (ϖ : K) (hp : ‖ϖ‖ = q⁻¹)
    (π ρ : L.D.Ω) (u : L.D.X π) (v : L.D.X ρ)
    (A : L.D.X π →ₗᵢ[ℂ] H) (B : L.D.X ρ →ₗᵢ[ℂ] H)
    (ha : ∀ m, A (L.D.ρ π (L.H.e (projAt w m)) u) =
      rightRegular Γ μ (insertAt m) (A u))
    (hb : ∀ m, B (L.D.ρ ρ (L.H.e (projAt w m)) v) =
      rightRegular Γ μ (insertAt m) (B v))
    (hu : u ∈ invariantSpace L.D (D.family.levels 0) π)
    (hn : ‖u‖ = 1) (tw : ∀ᵐ y ∂Ω, B v y = fχ y * A u y) :
    (D.label ρ).1 = 0 ∧
    (harmonicEigen w L D ρ:ℂ) = ψ ϖ * (harmonicEigen w L D π:ℂ) ∧
    (D.family.table ρ).table.b * (Real.sqrt q:ℂ) =
      ψ ϖ * (harmonicEigen w L D π:ℂ) := by
  have h := harmonic_quotient_coefficient Γ μ χ sqχ fχ liftχ (A u) (B v) tw
  have hv : v ∈ invariantSpace L.D (D.family.levels 0) ρ := by
    intro g hg
    obtain ⟨m,hm,rfl⟩ := (D.family.member 0 g).mp hg
    apply B.injective
    change B (L.D.ρ ρ (L.H.e (projAt w m)) v) = B v
    rw [hb]
    apply (h (insertAt m)).2 ((detχ m).trans (unitχ _ hm.1))
    rw [← ha]
    exact congrArg A (hu _ ((D.family.member 0 _).mpr ⟨m,hm,rfl⟩))
  have hvn : ‖v‖ = 1 := by
    have he := (h 1).1
    rw [rightRegular_one,rightRegular_one,map_one,one_mul,B.inner_map_map,A.inner_map_map,
      inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,hn] at he
    have eq : ‖v‖ ^ 2 = 1 := by
      have hh : ‖v‖ ^ 2 = (1:ℝ) ^ 2 := by exact_mod_cast he
      rw [one_pow] at hh
      exact hh
    exact (sq_eq_one_iff.mp eq).resolve_right (by linarith [norm_nonneg v])
  obtain ⟨hs,hρ⟩ := harmonic_spherical_gram w L D hc ρ v hv hvn
  have hπ := (harmonic_spherical_gram w L D hc π u hu hn).2
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans
      (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hsign : χ (insertAt a₁) = ψ ϖ := by
    have hnorm : ‖D.family.a‖ = q := by
      rw [← D.family.common ρ]
      exact (D.family.fricke ρ).norm
    have e := unitχ (D.family.a * ϖ) (by rw [norm_mul,hnorm,hp,mul_inv_cancel₀ hq.ne'])
    rw [map_mul,← show (a₁).val.det = D.family.a by simp [frickeRep,Matrix.det_fin_two],
      ← detχ] at e
    apply mul_left_cancel₀ (show χ (insertAt a₁) ≠ 0 from left_ne_zero_of_mul_eq_one e)
    rw [← sq,sqχ,e]
  have coeff := (h (insertAt a₁)).1
  rw [← hb,← ha,B.inner_map_map,A.inner_map_map,hρ,hπ,hsign] at coeff
  have eig : (harmonicEigen w L D ρ:ℂ) = ψ ϖ * (harmonicEigen w L D π:ℂ) := by
    simp only [harmonicEigen,Complex.ofReal_mul,coeff]
    ring
  refine ⟨hs,eig,?_⟩
  obtain ⟨_,α,β,_,_,he,hx⟩ := harmonic_satake_coordinate w L D ρ hs
  rw [he,mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'),
    mul_one,← hx]
  exact eig

end Quotient

section Packet
open Finset
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable trace_product_haar trace_product_right

def harmonicInsert (m : InvertibleAt w) : TraceGroup F :=
  (⟨Pi.mulSingle (f:=fun j : FinitePlace F => LocalPGL (fieldAt j)) w
    (pglAtHomeo w (projAt w m)),by
      filter_upwards [Filter.eventually_cofinite_ne w] with j hj
      rw [Pi.mulSingle_eq_of_ne hj]
      exact (integralPGL (fieldAt j)).one_mem⟩,1)

theorem harmonic_insert_other (m : InvertibleAt w) (j : FinitePlace F) (hj : j ≠ w) :
    (harmonicInsert w m).1 j = 1 :=
  Pi.mulSingle_eq_of_ne (f:=fun k : FinitePlace F => LocalPGL (fieldAt k)) hj _

theorem harmonic_insert_here (m : InvertibleAt w) :
    originalEquiv w L ((harmonicInsert w m).1 w) = L.H.e (projAt w m) := by
  have h : (harmonicInsert w m).1 w = pglAtHomeo w (projAt w m) :=
    Pi.mulSingle_eq_same (f:=fun k : FinitePlace F => LocalPGL (fieldAt k)) w _
  rw [h]
  change L.H.e ((pglAtHomeo w).symm (pglAtHomeo w (projAt w m))) = _
  rw [Homeomorph.symm_apply_apply]

variable {ι X : Type} [Countable F] [IsTotallyReal F] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {S : Set (Ideal (𝓞 F))} {k : ℝ}
    {E : Finset (FinitePlace F)} {t : ∀ j : FinitePlace F, fieldAt j → ℂ}
    {N : ∀ j ∈ E, TracePlace j (t j) (localExponent (differentIdeal ℤ (𝓞 F)) j)}
    {component : ∀ j (hj : j ∈ E), ι → (N j hj).D.Ω} {l : Finset ι}
    {r : Places S k → ℕ} {x : ι → Places S k → ℝ}
    {ν : InfinitePlace F → Measure RealPGL} {n : InfinitePlace F → ℕ}
    (P : PacketModel E t N component l r x ν n X)
    (i : l) (u : BadVectors E t N component i.val) (j : E)

/-- Form the local slice from tensor pairings. No isometric slice or
local action on the quotient is taken as an extra input. -/
theorem harmonic_packet_slice (bad : ∀ v ∈ E, v.maximalIdeal.asIdeal ∈ S)
    (hu : ∀ v ≠ j, ‖u v‖ = 1)
    (μ : Measure (FinitePGL F)) [μ.IsHaarMeasure] [∀ v, (ν v).IsHaarMeasure]
    (A : X →ₗᵢ[ℂ] Lp ℂ 2 (traceVolume μ ν))
    (hr : ∀ g z, A (P.ρ g z) = traceRight μ ν g (A z)) :
    ∃ B : (N j.val j.property).D.X (component j.val j.property i.val) →ₗᵢ[ℂ] Lp ℂ 2 (traceVolume μ ν),
      (∀ z, B z = A (P.vector i (Function.update u j z))) ∧
      ∀ z m, B ((N j.val j.property).D.ρ (component j.val j.property i.val) ((N j.val j.property).H.e (projAt j.val m)) z) =
        traceRight μ ν (harmonicInsert j.val m) (B z) := by
  let C := (pairMultilinear (P.vector i) (P.vector_pair i)).toLinearMap u j
  have hC (z b : (N j.val j.property).D.X (component j.val j.property i.val)) : ⟪C z,C b⟫_ℂ = ⟪z,b⟫_ℂ := by
    change ⟪P.vector i (Function.update u j z),P.vector i (Function.update u j b)⟫_ℂ = _
    rw [paired_update (P.vector i) (P.vector_pair i),Function.update_self]
    have e : (∏ v ∈ univ.erase j, ⟪Function.update u j z v,u v⟫_ℂ) = 1 := by
      refine prod_eq_one fun v hv => ?_
      have h := (mem_erase.mp hv).1
      rw [Function.update_of_ne h,inner_self_eq_norm_sq_to_K,hu v h]
      simp
    rw [e,one_mul]
  refine ⟨A.comp (C.isometryOfInner hC),fun z => rfl,?_⟩
  intro z m
  let g := harmonicInsert j.val m
  change A (P.vector i (Function.update u j _)) =
    traceRight μ ν g (A (P.vector i (Function.update u j z)))
  rw [← hr]
  have hg : g.1 ∈ finiteCylinder (packetPlaces E S k) := by
    intro v hv
    rw [show g.1 v = 1 from harmonic_insert_other j.val m v
      (fun e => hv (e.symm ▸ mem_union_left _ j.property))]
    exact (integralPGL (fieldAt v)).one_mem
  rw [P.vector_action _ _ _ hg,PacketModel.vector]
  congr 2
  · funext v
    by_cases h : v = j
    · subst v
      simp only [Function.update_self,g,harmonic_insert_here]
    have hn : v.val ≠ j.val := fun he => h (Subtype.ext he)
    simp only [g,Function.update_of_ne h,harmonic_insert_other _ _ _ hn,map_one,packetBad_one]
  · funext y
    have hn : goodPlace y ≠ j.val := by
      intro he
      have h : goodPlace y ∈ E := he.symm ▸ j.property
      exact disjoint_left.mp (good_disjoint E bad k) h (mem_image.mpr ⟨y,mem_univ _,rfl⟩)
    rw [show g.1 (goodPlace y) = 1 from harmonic_insert_other _ _ _ hn]
    apply ((P.good i y).ρ 1).injective
    rw [← (P.good i y).rep,one_mul]
  · funext y
    rw [show g.2 = 1 from rfl,Pi.one_apply,packetArch_one]

/-- At an auxiliary place listed among the finitely many varying
components on both sides, identify the original Whittaker coordinate
directly from a twisted pure tensor. The two packets may have different
indices, ambient Hilbert spaces and Hecke ranges. -/
theorem harmonic_packet_gram {ι' X' : Type} [NormedAddCommGroup X'] [InnerProductSpace ℂ X']
    {S' : Set (Ideal (𝓞 F))} {k' : ℝ}
    {component' : ∀ v (hv : v ∈ E), ι' → (N v hv).D.Ω} {l' : Finset ι'}
    {r' : Places S' k' → ℕ} {x' : ι' → Places S' k' → ℝ}
    (Q : PacketModel E t N component' l' r' x' ν n X')
    (i' : l') (v : BadVectors E t N component' i'.val)
    (D₀ : MixedFamily j.val (N j.val j.property))
    (hc : BallConductor (F:=F) j.val (t j.val) (localExponent (differentIdeal ℤ (𝓞 F)) j.val))
    (bad : ∀ a ∈ E, a.maximalIdeal.asIdeal ∈ S)
    (bad' : ∀ a ∈ E, a.maximalIdeal.asIdeal ∈ S')
    (hu : ∀ a, ‖u a‖ = 1) (hv : ∀ a ≠ j, ‖v a‖ = 1)
    (fixed : u j ∈ invariantSpace (N j.val j.property).D (D₀.family.levels 0)
      (component j.val j.property i.val))
    (μ : Measure (FinitePGL F)) [μ.IsHaarMeasure] [∀ a, (ν a).IsHaarMeasure]
    (A : X →ₗᵢ[ℂ] Lp ℂ 2 (traceVolume μ ν))
    (B : X' →ₗᵢ[ℂ] Lp ℂ 2 (traceVolume μ ν))
    (ha : ∀ g z, A (P.ρ g z) = traceRight μ ν g (A z))
    (hb : ∀ g z, B (Q.ρ g z) = traceRight μ ν g (B z))
    (χ : TraceGroup F →* ℂ) (sqχ : ∀ g, χ g ^ 2 = 1)
    (fχ : TraceQuotient F → ℂ)
    (liftχ : ∀ g, fχ (leftProjection (diagonalPGL F).range g) = χ g)
    (ψ : fieldAt j.val →*₀ ℂ) (unitχ : ∀ z, ‖z‖ = 1 → ψ z = 1)
    (detχ : ∀ m, χ (harmonicInsert j.val m) = ψ m.val.det)
    (ϖ : fieldAt j.val) (hp : ‖ϖ‖ = (Ideal.absNorm j.val.maximalIdeal.asIdeal:ℝ)⁻¹)
    (tw : ∀ᵐ y ∂traceVolume μ ν, B (Q.vector i' v) y = fχ y * A (P.vector i u) y) :
    let ρ := component' j.val j.property i'.val
    let π := component j.val j.property i.val
    let coord := harmonicEigen j.val (N j.val j.property) D₀
    (D₀.label ρ).1 = 0 ∧ (coord ρ:ℂ) = ψ ϖ * (coord π:ℂ) ∧
    (D₀.family.table ρ).table.b * (Real.sqrt (Ideal.absNorm j.val.maximalIdeal.asIdeal):ℂ) =
      ψ ϖ * (coord π:ℂ) := by
  obtain ⟨a,ea,ra⟩ := harmonic_packet_slice P i u j bad (fun b _ => hu b) μ A ha
  obtain ⟨b,eb,rb⟩ := harmonic_packet_slice Q i' v j bad' hv μ B hb
  apply harmonic_quotient_twist j.val (N j.val j.property) D₀ (diagonalPGL F).range
    (μ.prod (Measure.pi ν)) hc (harmonicInsert j.val) χ sqχ fχ liftχ ψ unitχ detχ ϖ hp
    _ _ (u j) (v j) a b (ra _) (rb _) fixed (hu j)
  change ∀ᵐ y ∂traceVolume μ ν, b (v j) y = fχ y * a (u j) y
  rw [ea,eb,Function.update_eq_self,Function.update_eq_self]
  exact tw

end Packet
end QuadraticTwists.Hilbert.Hecke
