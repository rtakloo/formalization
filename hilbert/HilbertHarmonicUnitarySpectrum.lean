import HilbertHarmonicTwistSummands
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! §24, 5514–5519. Coordinates of the unitary cuspidal decomposition.
Finite dimensionality of the KL fixed space is a separate input. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable trace_product_haar trace_product_right
  localMeas localBorel localProper hHaar adelicMeas adelicBorel
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 300000

variable {F I : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "G" => TraceGroup F
variable (μ : Measure (FinitePGL F)) (ν : InfinitePlace F → Measure RealPGL)
    [μ.IsHaarMeasure] [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume μ ν)
local notation "R" => traceRight μ ν

theorem harmonic_unitary_spectrum (ξ : Measure A) (S : Set A) (V : I → Type) [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℂ (V i)] [∀ i, CompleteSpace (V i)] [∀ i, Nontrivial (V i)]
    (π : ∀ i, G → V i ≃ₗᵢ[ℂ] V i)
    (U : lp V 2 ≃ₗᵢ[ℂ] (harmonicCuspSpace μ ν ξ S))
    (action : ∀ i g (x : V i), R g (U (lp.single 2 i x)) = U (lp.single 2 i (π i g x)))
    (irr : ∀ i (W : Submodule ℂ (V i)), W ≠ ⊥ → IsClosed (W : Set (V i)) →
      (∀ g, ∀ x ∈ W, π i g x ∈ W) → W = ⊤)
    (schur : ∀ i j (T : V i →L[ℂ] V j), T ≠ 0 →
      (∀ g x, T (π i g x) = π j g (T x)) →
      ∃ e : V i ≃ₗᵢ[ℂ] V j, ∀ g x, e (π i g x) = π j g (e x))
    (sep : ∀ i j (e : V i ≃ₗᵢ[ℂ] V j), (∀ g x, e (π i g x) = π j g (e x)) → i = j) :
    ∃ Q : I → Submodule ℂ H, (∀ i, (Q i : Set H) =
      Set.range (fun x : V i => (U (lp.single 2 i x) : H))) ∧ HarmonicSpectrum R (harmonicCuspSpace μ ν ξ S) Q := by
  let J := (harmonicCuspSpace μ ν ξ S).subtypeₗᵢ.comp U.toLinearIsometry
  let e : ∀ i, V i →ₗᵢ[ℂ] H := fun i =>
    ⟨(J.toLinearMap.comp (lp.singleContinuousLinearMap ℂ V 2 i).toLinearMap),by
      intro x
      change ‖J (lp.single 2 i x)‖ = _
      rw [J.norm_map,lp.norm_single (by norm_num : (0:ENNReal) < 2)]⟩
  let Q := fun i => LinearMap.range (e i).toLinearMap
  have mem (i) (x : V i) : e i x ∈ Q i := ⟨x,rfl⟩
  have equiv (i g) (x : V i) : R g (e i x) = e i (π i g x) := action i g x
  refine ⟨Q,fun _ => rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun i => (e i).isometry.isClosedEmbedding.isClosed_range
  · rintro i _ ⟨x,rfl⟩
    exact (U (lp.single 2 i x)).property
  · intro i
    obtain ⟨x,hx⟩ := exists_ne (0 : V i)
    exact ⟨e i x,mem i x,fun h => hx ((e i).injective (h.trans (map_zero _).symm))⟩
  · rintro i j hij _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    change ⟪J (lp.single 2 i x),J (lp.single 2 j y)⟫_ℂ = 0
    rw [J.inner_map_map,lp.inner_single_right,lp.single_apply_ne _ _ _ hij.symm,inner_zero_left]
  · intro z hz ho
    let a := U.symm ⟨z,hz⟩
    have eq : J a = z := congrArg Subtype.val (U.apply_symm_apply ⟨z,hz⟩)
    have sums := (lp.hasSum_single ENNReal.ofNat_ne_top a).mapL J.toContinuousLinearMap
    have h : HasSum (fun i => ⟪z,e i (a i)⟫_ℂ) ⟪z,J a⟫_ℂ :=
      sums.mapL (innerSL ℂ z)
    have zero : (fun i => ⟪z,e i (a i)⟫_ℂ) = fun _ => (0:ℂ) :=
      funext fun i => ho i _ (mem i _)
    rw [zero,eq] at h
    exact inner_self_eq_zero.mp (h.unique hasSum_zero)
  · rintro i g _ ⟨x,rfl⟩
    change R g (e i x) ∈ Q i
    rw [equiv]
    exact mem _ _
  · intro i W sub ne closed stable
    let B := W.comap (e i).toLinearMap
    have full : B = ⊤ := by
      apply irr
      · intro h
        apply ne
        refine le_bot_iff.mp fun z hz => ?_
        obtain ⟨x,rfl⟩ := sub hz
        have hx : x ∈ B := hz
        rw [h,Submodule.mem_bot] at hx
        rw [hx,map_zero,Submodule.mem_bot]
      · exact closed.preimage (e i).continuous
      · intro g x hx
        change e i (π i g x) ∈ W
        rw [← equiv]
        exact stable g _ hx
    refine le_antisymm sub ?_
    rintro _ ⟨x,rfl⟩
    change x ∈ B
    rw [full]
    exact Submodule.mem_top
  · intro i j hij D into comm
    let p := ContinuousLinearMap.adjoint (e j).toContinuousLinearMap
    have left (y : V j) : p (e j y) = y := by
      apply ext_inner_right ℂ
      intro z
      exact (ContinuousLinearMap.adjoint_inner_left (e j).toContinuousLinearMap z (e j y)).trans
        ((e j).inner_map_map y z)
    let T := p.comp (D.comp (e i).toContinuousLinearMap)
    have lift (x : V i) : e j (T x) = D (e i x) := by
      obtain ⟨y,hy⟩ := into _ (mem i x)
      change e j y = D (e i x) at hy
      change e j (p (D (e i x))) = _
      rw [← hy,left]
    have vanish : T = 0 := by
      by_contra hn
      apply hij
      obtain ⟨u,hu⟩ := schur i j T hn (by
        intro g x
        apply (e j).injective
        rw [lift,← equiv,← equiv,lift,comm g _ (mem i x)])
      exact sep i j u hu
    rintro _ ⟨x,rfl⟩
    change D (e i x) = 0
    rw [← lift,vanish,ContinuousLinearMap.zero_apply,map_zero]

end QuadraticTwists.Hilbert.Hecke
