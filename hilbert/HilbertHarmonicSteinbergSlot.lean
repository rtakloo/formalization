import HilbertHarmonicSteinbergTensor
import HilbertHarmonicAxisPattern

/-! §30, lines 7031–7035. Use only the action on the new tuple,
once for each inserted element. Global invariance comes from the
continuous representative of the given fixed vector. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  finitePGLHaar_isHaar
local notation "P" => FinitePlace ℚ
local notation "G" => TraceGroup ℚ
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))

variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "Q" => TraceQuotient ℚ

variable {τ : ∀ v : P, fieldAt v → ℂ} {d : P → ℕ}
    (M : ∀ v, TracePlace v (τ v) (d v)) (J : ∀ v, MixedFamily v (M v))
    (σ : ∀ v, (M v).D.Ω) (E : Finset P)
local notation "u₀" => (fun v : E => harmonicAxisNew M J σ v)
variable (Φ : TraceQuotient ℚ → MultilinearMap ℂ (fun v : E => (M v).D.X (σ v)) ℂ)

local notation "Λ" => MonoidHom.range (diagonalPGL ℚ)

theorem harmonic_steinberg_slot
    (act : ∀ (g : G) (v : E) (m : InvertibleAt v.val),
      Φ (q (g * harmonicInsert v.val m)) u₀ =
      Φ (q g) (Function.update (β := fun v : E => (M v).D.X (σ v)) u₀ v
        ((M v).D.ρ (σ v) ((M v).H.e (projAt v.val m))
        (harmonicAxisNew M J σ v))))
    (i : E) (x : Q) (g : LocalPGL (fieldAt i.val)) :
    Φ (quotientRight Λ (ttFiniteInsert i.val g,1) x) u₀ =
      (Φ x).toLinearMap u₀ i
        ((M i).D.ρ (σ i) (originalEquiv i.val (M i) g) (harmonicAxisNew M J σ i)) := by
  obtain ⟨y,rfl⟩ := leftProjection_surj Λ x
  obtain ⟨z,rfl⟩ := (pglAtHomeo i.val).surjective g
  obtain ⟨m,rfl⟩ := Quotient.exists_rep z
  have he (a : ProjectiveAt i.val) :
      originalEquiv i.val (M i) (pglAtHomeo i.val a) = (M i).H.e a := by
    change (M i).H.e ((pglAtHomeo i.val).symm (pglAtHomeo i.val a)) = _
    rw [Homeomorph.symm_apply_apply]
  rw [he,quotientRight_project]
  exact act y i m

theorem harmonic_steinberg_slot_data
    (act : ∀ (g : G) (v : E) (m : InvertibleAt v.val),
      Φ (q (g * harmonicInsert v.val m)) u₀ =
      Φ (q g) (Function.update (β := fun v : E => (M v).D.X (σ v)) u₀ v
        ((M v).D.ρ (σ v) ((M v).H.e (projAt v.val m))
        (harmonicAxisNew M J σ v))))
    (n : ℕ)
    (N : Ideal (𝓞 ℚ)) (hn : N ≠ 0)
    (v : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) N)
    (hc : Continuous (fun y => Φ y u₀))
    (rep : ⇑v.val =ᵐ[traceVolume (finitePGLHaar ℚ) ν] fun y => Φ y u₀)
    (i : E) (p : ℕ) (hp : p.Prime) (hw : harmonicRatNorm i.val = p)
    (cond : ((J i).label (σ i)).1 = 1) :
    harmonicSteinbergData p hp N (fun y => Φ y u₀) (labelSign ((J i).label (σ i)).2:ℂ) := by
  let w : harmonicFiniteSmooth ν (fun _ => 2*n+1) :=
    ⟨v.val,harmonic_level_incl ν (fun _ => 2*n+1) N hn v.property⟩
  have he : ⇑(harmonicRealization ν (fun _ => 2*n+1) w) = (fun y => Φ y u₀) :=
    Measure.eq_of_ae_eq ((harmonic_realization_ae ν (fun _ => 2*n+1) w).symm.trans rep)
      (harmonicRealization ν (fun _ => 2*n+1) w).continuous hc
  have level := (harmonic_realization_level ν (fun _ => 2*n+1) N w).mp v.property
  rw [he] at level
  refine harmonic_steinberg_tensor i.val (M i) (J i) (σ i) p hp hw cond N
    (fun y => Φ y u₀) (fun y => (Φ y).toLinearMap u₀ i) level ?_
    (harmonic_steinberg_slot M J σ E Φ act i)
  intro x
  change Φ x (Function.update (β := fun v : E => (M v).D.X (σ v)) u₀ i (u₀ i)) = Φ x u₀
  rw [Function.update_eq_self]

theorem harmonic_steinberg_slot_U
    (act : ∀ (g : G) (v : E) (m : InvertibleAt v.val),
      Φ (q (g * harmonicInsert v.val m)) u₀ =
      Φ (q g) (Function.update (β := fun v : E => (M v).D.X (σ v)) u₀ v
        ((M v).D.ρ (σ v) ((M v).H.e (projAt v.val m))
        (harmonicAxisNew M J σ v))))
    (n : ℕ)
    (N : Ideal (𝓞 ℚ)) (hn : N ≠ 0)
    (v : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) N)
    (hc : Continuous (fun y => Φ y u₀))
    (rep : ⇑v.val =ᵐ[traceVolume (finitePGLHaar ℚ) ν] fun y => Φ y u₀)
    (i : E) (p : ℕ) (hp : p.Prime) (hw : harmonicRatNorm i.val = p)
    (cond : ((J i).label (σ i)).1 = 1) (x : Q) :
    (∑ j ∈ Finset.range p, Φ (quotientRight Λ
      (harmonicGoodRep j p (by exact_mod_cast hp.ne_zero)) x) u₀) =
        -(labelSign ((J i).label (σ i)).2:ℂ) * Φ x u₀ :=
  harmonic_steinberg_raw p hp
    (harmonic_steinberg_slot_data ν M J σ E Φ act n N hn v hc rep i p hp hw cond) x

theorem harmonic_steinberg_slot_twisted_U
    (act : ∀ (g : G) (v : E) (m : InvertibleAt v.val),
      Φ (q (g * harmonicInsert v.val m)) u₀ =
      Φ (q g) (Function.update (β := fun v : E => (M v).D.X (σ v)) u₀ v
        ((M v).D.ρ (σ v) ((M v).H.e (projAt v.val m))
        (harmonicAxisNew M J σ v))))
    (n : ℕ)
    (N : Ideal (𝓞 ℚ)) (hn : N ≠ 0)
    (v : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) N)
    (hc : Continuous (fun y => Φ y u₀))
    (rep : ⇑v.val =ᵐ[traceVolume (finitePGLHaar ℚ) ν] fun y => Φ y u₀)
    (i : E) (p : ℕ) (hp : p.Prime) (hw : harmonicRatNorm i.val = p)
    (a : (M i).D.Ω) (cond : ((J i).label a).1 = 1)
    (ψ : fieldAt i.val →*₀ ℂ) (hs : ∀ z ≠ 0, ψ z ^ 2 = 1)
    (hu : ∀ z, ‖z‖ = 1 → ψ z = 1)
    (U : (M i).D.X a ≃ₗᵢ[ℂ] (M i).D.X (σ i))
    (inter : ∀ m z, (M i).D.ρ (σ i) ((M i).H.e (projAt i.val m)) (U z) =
      ψ m.val.det • U ((M i).D.ρ a ((M i).H.e (projAt i.val m)) z))
    (x : Q) :
    (∑ j ∈ Finset.range p, Φ (quotientRight Λ
      (harmonicGoodRep j p (by exact_mod_cast hp.ne_zero)) x) u₀) =
        ψ (J i).family.a * (-(labelSign ((J i).label a).2:ℂ)) * Φ x u₀ := by
  obtain ⟨hb,he⟩ := harmonic_unramified_profile i.val (M i) (J i) a (σ i) ψ hs hu
    (harmonic_local_twist_witness i.val (M i) (J i) a (σ i) ψ U inter)
  rw [cond,pow_one] at he
  rw [harmonic_steinberg_slot_U ν M J σ E Φ act n N hn v hc rep i p hp hw
    (hb.trans cond) x,he,mul_neg]

end QuadraticTwists.Hilbert.Hecke
