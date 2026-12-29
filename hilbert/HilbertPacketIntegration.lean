import HilbertPacketPairing

/-! §24. Integrate the ambient representation coefficient against
the product test on the group, before passing to a finite invariant
space. The scale is the same at every invocation of the finite test. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar projMeas projBorel
variable {F ι H : Type} [Field F] [NumberField F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {r : Places S K → ℕ} {x : ι → Places S K → ℝ}
    {ν : InfinitePlace F → Measure RealPGL} {n : InfinitePlace F → ℕ}
    (P : PacketModel E τ L component l r x ν n H)

def wwGroupTest (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (r : Places S K → ℕ) (n : InfinitePlace F → ℕ) (even : ∀ j, Even (n j+1)) :=
  productTest (finitePGLTest r E (originalTests E τ L)) n even

variable (even : ∀ j, Even (n j+1))

theorem packet_product (i : l) (u v : BadVectors E τ L component i.val) (g : TraceGroup F) :
    wwGroupTest E τ L r n even g * ⟪P.vector i u,P.ρ g (P.vector i v)⟫_ℂ =
    (finitePGLTest r E (originalTests E τ L) g.1 * P.finiteCoeff i u v g.1) *
    ((∏ j, realTestPGL (n j) (even j) (g.2 j)) * P.realCoeff i g.2) := by
  unfold wwGroupTest productTest
  by_cases h : g.1 ∈ finiteCylinder (packetPlaces E S K)
  · rw [P.diagonal i u v g h,mul_mul_mul_comm]
  rw [finite_test_outside E _ r h,zero_mul,zero_mul,zero_mul,zero_mul]

variable [Countable F]
local notation "dg" => Measure.prod (finitePGLHaar F) (Measure.pi ν)

theorem packet_separate (i k : l) (hne : i ≠ k) (u : BadVectors E τ L component i.val)
    (v : BadVectors E τ L component k.val) :
    (∫ g, wwGroupTest E τ L r n even g * ⟪P.vector i u,P.ρ g (P.vector k v)⟫_ℂ ∂dg) = 0 := by
  have he (g : TraceGroup F) :
      wwGroupTest E τ L r n even g * ⟪P.vector i u,P.ρ g (P.vector k v)⟫_ℂ = 0 := by
    by_cases h : g.1 ∈ finiteCylinder (packetPlaces E S K)
    · rw [P.separate i k hne u v g h,mul_zero]
    rw [wwGroupTest,productTest,finite_test_outside E _ r h,zero_mul,zero_mul]
  simp only [he,integral_zero]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1500000 in
theorem packet_diagonal (A : TraceLevels E τ L component l)
    (mass : ∀ w : E, (L w.val w.property).D.μ ((A.family w).levels 0) = 1)
    (bad : ∀ w : FinitePlace F, w ∈ E ↔ w.maximalIdeal.asIdeal ∈ S)
    (i : l) (u v : BadVectors E τ L component i.val) :
    let σ := fun w : E => component w.val w.property i.val
    let h := fun w : E => (L w.val w.property).h (σ w)
    let f := fun g => wwGroupTest E τ L r n even g * ⟪P.vector i u,P.ρ g (P.vector i v)⟫_ℂ
    Integrable f dg ∧ (∫ g, f g ∂dg) =
      (∏ w : E, ((L w.val w.property).B.A (σ w):ℂ) * (⟪h w,v w⟫_ℂ * ⟪u w,h w⟫_ℂ)) *
      (Primes.basis r (x i.val):ℂ) := by
  intro σ h f
  letI : ∀ j, (ν j).IsHaarMeasure := fun j => (P.arch i j).data.haar
  letI : ∀ j, SigmaFinite (ν j) := fun _ => inferInstance
  letI : SigmaFinite (finitePGLHaar F) := inferInstance
  let a := fun z => finitePGLTest r E (originalTests E τ L) z * P.finiteCoeff i u v z
  let b := fun y : InfinitePlace F → RealPGL =>
    (∏ j, realTestPGL (n j) (even j) (y j)) * P.realCoeff i y
  have ha := packet_action E τ L A mass bad r σ (fun j => (P.good i j).coeff)
    (x i.val) (fun j => (P.good i j).spherical) u v
  have hb : Integrable b (Measure.pi ν) ∧ (∫ y, b y ∂Measure.pi ν) = 1 :=
    lowest_product (X:=fun j => (P.arch i j).X) (fun j => (P.arch i j).data)
  have he : f = fun g : TraceGroup F => a g.1 * b g.2 := funext (packet_product P even i u v)
  rw [he]
  refine ⟨ha.1.mul_prod hb.1,?_⟩
  rw [integral_prod_mul a b,hb.2,mul_one]
  exact ha.2

end QuadraticTwists.Hilbert.Hecke
