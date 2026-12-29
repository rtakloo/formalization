import HilbertHarmonicPrincipalUnitary
import Mathlib.Analysis.InnerProductSpace.Completion

/-! §23, lines 5317–5326. Completion of the normalized smooth unramified model. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open UniformSpace Filter Topology NumberField
open scoped Classical InnerProductSpace
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000

theorem harmonic_complete_action {J E : Type} [Group J] [TopologicalSpace J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (r : J → Module.End ℂ E)
    (norm : ∀ g x, ‖r g x‖ = ‖x‖) (one : ∀ x, r 1 x = x)
    (rep : ∀ g h x, r (g*h) x = r g (r h x))
    (smooth : ∀ x g, ∀ᶠ a in 𝓝 g, r a x = r g x) :
    ∃ S : J → Completion E ≃ₗᵢ[ℂ] Completion E,
      (∀ g x, S g (x : E) = (r g x : Completion E)) ∧
      (∀ g h x, S (g*h) x = S g (S h x)) ∧
      ∀ x, Continuous (fun g => S g x) := by
  let A := fun g => Completion.map (r g)
  have hc (g) : Continuous (A g) := Completion.continuous_map
  have ext (g) (x : E) : A g x = (r g x : Completion E) := by
    let T : E →ₗᵢ[ℂ] E := ⟨r g,norm g⟩
    exact Completion.map_coe T.isometry.uniformContinuous x
  have mul (g h) (x : Completion E) : A (g*h) x = A g (A h x) := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (hc _) ((hc _).comp (hc _))
    | ih x => rw [ext,ext,ext,rep]
  have iden (x : Completion E) : A 1 x = x := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (hc _) continuous_id
    | ih x => rw [ext,one]
  let T : J → Completion E →ₗᵢ[ℂ] Completion E := fun g => {
    toFun := A g
    map_add' := by
      intro x y
      induction x,y using Completion.induction_on₂ with
      | hp => exact isClosed_eq ((hc g).comp (continuous_fst.add continuous_snd)) (((hc g).comp continuous_fst).add ((hc g).comp continuous_snd))
      | ih x y => rw [← Completion.coe_add,ext,ext,ext,map_add,Completion.coe_add]
    map_smul' := by
      intro c x
      induction x using Completion.induction_on with
      | hp => exact isClosed_eq ((hc g).comp (continuous_const.smul continuous_id)) (continuous_const.smul (hc g))
      | ih x => rw [← Completion.coe_smul,ext,ext,map_smul,Completion.coe_smul,RingHom.id_apply]
    norm_map' := by
      intro x
      induction x using Completion.induction_on with
      | hp => exact isClosed_eq (hc g).norm continuous_id.norm
      | ih x => change ‖A g x‖ = ‖(x : Completion E)‖; rw [ext,Completion.norm_coe,Completion.norm_coe,norm] }
  have sur (g) : Function.Surjective (T g) := by
    intro x
    exact ⟨A g⁻¹ x,show A g (A g⁻¹ x) = x by rw [← mul,mul_inv_cancel,iden]⟩
  let S := fun g => LinearIsometryEquiv.ofSurjective (T g) (sur g)
  refine ⟨S,ext,mul,?_⟩
  intro x
  rw [continuous_iff_continuousAt]
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y,hy⟩ := Completion.denseRange_coe.exists_dist_lt x (half_pos hε)
  filter_upwards [smooth y g] with a ha
  have eq : S a y = S g y := by
    change A a y = A g y
    rw [ext,ext,ha]
  calc
    _ ≤ dist (S a x) (S a y) + dist (S a y) (S g x) := dist_triangle _ _ _
    _ < ε := by
      rw [(S a).isometry.dist_eq,eq,dist_comm (S g y) (S g x),(S g).isometry.dist_eq]
      linarith

attribute [local instance] localMeas localBorel localProper projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (α : ℂˣ)
local notation "G" => LocalPGL (fieldAt w)
local notation "V" => ttPrincipalSpace w α
local notation "R" => ttPrincipalAction w α

structure HarmonicPrincipalHilbert where
  H : Type
  [normed : NormedAddCommGroup H]
  [ips : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  inc : V →ₗ[ℂ] H
  inj : Function.Injective inc
  dense : DenseRange inc
  pair : ∀ x y, ⟪inc x,inc y⟫_ℂ = harmonicSectionPair w α x y
  act : G → H ≃ₗᵢ[ℂ] H
  inter : ∀ g x, act g (inc x) = inc (R g x)
  rep : ∀ g h x, act (g*h) x = act g (act h x)
  cont : ∀ x, Continuous (fun g => act g x)

attribute [local instance] HarmonicPrincipalHilbert.normed HarmonicPrincipalHilbert.ips
  HarmonicPrincipalHilbert.complete

theorem harmonic_principal_hilbert (ha : ‖(α:ℂ)‖ = 1) :
    Nonempty (HarmonicPrincipalHilbert w α) := by
  letI : InnerProductSpace.Core ℂ V := harmonicSectionCore w α
  letI ng : NormedAddCommGroup V := @InnerProductSpace.Core.toNormedAddCommGroup ℂ V _ _ _ _
  letI : UniformSpace V := ng.toMetricSpace.toUniformSpace
  letI : InnerProductSpace ℂ V := InnerProductSpace.ofCore (harmonicSectionCore w α)
  have hn (g : G) : ∀ x, ‖R g x‖ = ‖x‖ :=
    (LinearMap.norm_map_iff_inner_map_map (𝕜:=ℂ) (R g)).mpr (harmonic_principal_unitary w α ha g)
  have ho (x : V) : R 1 x = x := Subtype.ext (funext fun g => congrArg x.val (mul_one g))
  have hs (x : V) (g : G) : ∀ᶠ a in 𝓝 g, R a x = R g x := by
    have ht : Tendsto (fun a : G => g⁻¹*a) (𝓝 g) (𝓝 1) := by
      simpa using (continuous_const.mul continuous_id : Continuous (fun a : G => g⁻¹*a)).tendsto g
    filter_upwards [ht.eventually x.property.1] with a h
    apply Subtype.ext
    funext z
    simpa only [← mul_assoc,mul_inv_cancel_right] using h (z*g)
  obtain ⟨S,he,hm,hc⟩ := harmonic_complete_action (R) hn ho
    (fun g h x => (tt_principal_rep w α g h x).symm) hs
  let i : V →ₗᵢ[ℂ] Completion V := Completion.toComplₗᵢ
  exact ⟨{ H := Completion V
           inc := i.toLinearMap
           inj := i.injective
           dense := Completion.denseRange_coe
           pair := i.inner_map_map
           act := S
           inter := he
           rep := hm
           cont := hc }⟩

variable (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (D : MixedFamily w L)

theorem harmonic_completed_coverage
    (occ : ∀ β : ℂˣ, ‖(β:ℂ)‖ = 1 → ∀ M : HarmonicPrincipalHilbert w β,
      ∃ (j : L.D.Ω) (e : M.H ≃ₗᵢ[ℂ] L.D.X j), ∀ (g : G) z,
        e (M.act g z) = L.D.ρ j (originalEquiv w L g) (e z)) :
    harmonicCircleCoverage w L D := by
  apply harmonic_circle_model w L D
  intro β hb
  obtain ⟨M⟩ := harmonic_principal_hilbert w β hb
  obtain ⟨j,e,h⟩ := occ β hb M
  refine ⟨j,e.toLinearEquiv.toLinearMap.comp M.inc,e.injective.comp M.inj,?_⟩
  intro g x
  change e (M.inc (ttPrincipalAction w β g x)) = L.D.ρ j (originalEquiv w L g) (e (M.inc x))
  rw [← M.inter,h]

end QuadraticTwists.Hilbert.Hecke
