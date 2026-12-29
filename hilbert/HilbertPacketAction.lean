import HilbertPacketIntegral

/-! §24. Evaluate the integral for the explicit product of local
matrix coefficients. Identifying this product with the restriction
of a global representation coefficient is a separate obligation.
The positive-exponent shell law is Knightly–Li, Proposition 4.4,
in the unweighted determinant-shell convention of SphericalInput. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical InnerProductSpace
attribute [local instance] finiteGroupMeas finiteGroupBorel localPGLMeas localPGLBorel
  projMeas projBorel localMeas localBorel localProper hHaar sphericalHaar_finite

theorem packet_rank_one (D : TestDual) (h : ∀ σ, D.X σ) (B : SpectralTest D h)
    (σ : D.Ω) (u v : D.X σ) :
    (∫ y, B.f y * ⟪u,D.ρ σ y v⟫_ℂ ∂D.μ) =
      (B.A σ:ℂ) * (⟪h σ,v⟫_ℂ * ⟪u,h σ⟫_ℂ) := by
  have he := integral_inner (𝕜:=ℂ) (smooth_integrable D B.smooth σ v) u
  rw [B.action] at he
  simp only [inner_smul_right] at he
  exact he

variable {F ι : Type} [Field F] [NumberField F]

structure PacketSpherical (w : FinitePlace F) (b : ProjectiveAt w → ℂ) (x : ℝ) (r : ℕ) : Prop where
  cont : Continuous b
  fixed : ∀ m, levelRep w 0 m → b (projAt w m) = 1
  kl : 0 < r → ∃ α β : ℂ, α*β=1 ∧ α+β=(x:ℂ) ∧
    (∫ g in sphericalSet w r, b g ∂sphericalHaar w) =
      (↑((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^((r:ℝ)/2)):ℂ)*satakeSum α β r

theorem PacketSpherical.input {w : FinitePlace F} {b : ProjectiveAt w → ℂ} {x : ℝ} {r : ℕ}
    (h : PacketSpherical w b x r) : SphericalInput w (sphericalHaar w) b x r :=
  ⟨h.cont,sphericalHaar_mass w,h.fixed,h.kl⟩

variable {S : Set (Ideal (𝓞 F))} {K : ℝ}
    (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}

def packetMatrix (σ : ∀ w : E, (L w.val w.property).D.Ω)
    (u v : ∀ w : E, (L w.val w.property).D.X (σ w))
    (c : ∀ j : Places S K, ProjectiveAt (goodPlace j) → ℂ) :=
  purePacket E τ L (fun w y => ⟪u w,(L w.val w.property).D.ρ (σ w) y (v w)⟫_ℂ) c

variable [Countable F] (A : TraceLevels E τ L component l)
    (mass : ∀ v : E, (L v.val v.property).D.μ ((A.family v).levels 0) = 1)
    (bad : ∀ w : FinitePlace F, w ∈ E ↔ w.maximalIdeal.asIdeal ∈ S)
    (r : Places S K → ℕ)
    (σ : ∀ w : E, (L w.val w.property).D.Ω)
    (c : ∀ j : Places S K, ProjectiveAt (goodPlace j) → ℂ)
    (x : Places S K → ℝ)
    (hc : ∀ j, PacketSpherical (goodPlace j) (c j) (x j) (r j))

include mass bad hc

set_option maxHeartbeats 1000000 in
theorem packet_action (u v : ∀ w : E, (L w.val w.property).D.X (σ w)) :
    let f := finitePGLTest r E (originalTests E τ L)
    let g := fun z => f z * packetMatrix E τ L σ u v c z
    let h := fun w : E => (L w.val w.property).h (σ w)
    Integrable g (finitePGLHaar F) ∧ (∫ z, g z ∂finitePGLHaar F) =
      (∏ w : E, ((L w.val w.property).B.A (σ w):ℂ) * (⟪h w,v w⟫_ℂ * ⟪u w,h w⟫_ℂ)) *
      (Primes.basis r x:ℂ) := by
  intro f g h
  have hp := packet_integral E τ L A mass bad r
    (fun w y => ⟪u w,(L w.val w.property).D.ρ (σ w) y (v w)⟫_ℂ)
    (fun w => continuous_const.inner ((L w.val w.property).D.cont (σ w) (v w))) c
    (fun j => (hc j).cont)
  refine ⟨hp.1,hp.2.trans ?_⟩
  rw [Primes.basis,Complex.ofReal_prod]
  exact congrArg₂ (· * ·)
    (prod_congr rfl fun w _ => packet_rank_one _ _ _ (σ w) (u w) (v w))
    (prod_congr rfl fun j _ => (spherical_scalar _ _ _ _ _ (hc j).input).2)

set_option maxHeartbeats 1000000 in
theorem packet_line :
    let h := fun w : E => (L w.val w.property).h (σ w)
    let g := fun z => finitePGLTest r E (originalTests E τ L) z * packetMatrix E τ L σ h h c z
    Integrable g (finitePGLHaar F) ∧ (∫ z, g z ∂finitePGLHaar F) =
      (↑((∏ w : E, (L w.val w.property).B.A (σ w)) * Primes.basis r x):ℂ) := by
  intro h g
  have hp := packet_action E τ L A mass bad r σ c x hc h h
  refine ⟨hp.1,hp.2.trans ?_⟩
  rw [Complex.ofReal_mul,Complex.ofReal_prod]
  refine congrArg₂ (· * ·) (prod_congr rfl ?_) rfl
  intro w _
  have hn : ‖h w‖ = 1 := (L w.val w.property).H.unit (σ w)
  change _ * (⟪h w,h w⟫_ℂ * ⟪h w,h w⟫_ℂ) = _
  simp [inner_self_eq_norm_sq_to_K,hn]

end QuadraticTwists.Hilbert.Hecke
