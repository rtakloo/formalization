import HilbertWWSatakeTable

/-! §24, lines 5487–5540. Apply all normalized good-place
operators to the tensor defining the packet vector. The positive
shell action is the existing Knightly–Li input in AllPowers. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel projMeas projBorel sphericalHaar_finite
section
variable {F : Type} [Field F] [NumberField F] {w : FinitePlace F}
  {x : ℝ} (D : GoodVector w x 0)

def klGoodAction (r : ℕ) :=
  ∫ g, sphericalTest w r g • D.ρ (pglAtHomeo w g) D.v ∂sphericalHaar w

theorem kl_good_eigen (h : D.AllPowers) (r : ℕ) :
    klGoodAction D r = (Typical.U r x : ℂ) • D.v := by
  unfold klGoodAction sphericalTest
  rw [← Set.indicator_smul_left _ _ (fun g => D.ρ (pglAtHomeo w g) D.v),
    integral_indicator (spherical_set_open w r).measurableSet,integral_smul]
  by_cases hr : r = 0
  · subst r
    rw [setIntegral_congr_fun (spherical_set_open w 0).measurableSet (g:=fun _ => D.v)
      (fun g hg => D.fixed _ (by change pglAtHomeo w g ∈ (integralPGL (fieldAt w) : Set _); rw [← pgl_zero_set]; exact ⟨g,hg,rfl⟩)),setIntegral_const]
    simp [measureReal_def,spherical_zero,sphericalHaar_mass,shellWeight,Typical.U]
  obtain ⟨a,b,hm,hx,he⟩ := h
  rw [he r (Nat.pos_of_ne_zero hr),smul_smul,← mul_assoc,← Complex.ofReal_mul,
    shell_cancel,Complex.ofReal_one,one_mul,satake_polynomial a b hm x hx]

theorem kl_good_table (bad : Finset (FinitePlace F)) (hw : w ∉ bad)
    (α : FinitePlace F → ℂˣ) (ha : ‖(α w : ℂ)‖ = 1)
    (D : GoodVector w (2 * (α w : ℂ).re) 0) (h : D.AllPowers)
    {v : D.X} (T : NewvectorTable D.X v 0)
    (hq : T.q = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ))
    (hb : T.b = ((α w : ℂ) + (α w : ℂ)⁻¹) * (Real.sqrt T.q : ℂ)⁻¹)
    (c : ℂ) (hc : D.v = c • T.embed (T.W 0)) (r : ℕ) (u : T.ι) :
    (shellWeight w r : ℂ) • klGoodAction D r =
      (c * T.kir (T.W 0) (r : ℤ) u) • T.embed (T.W 0) := by
  rw [kl_good_eigen D h,← ww_real_prime_power bad α w hw ha,
    ww_table_prime_power bad α w hw T hq (by rw [← hq]; exact hb),hc,
    smul_smul,smul_smul]
  congr 1
  ring

end
variable {F ι H : Type} [Field F] [NumberField F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {x : ι → Places S K → ℝ}
    {ν : InfinitePlace F → Measure RealPGL} {n : InfinitePlace F → ℕ}
    (P : PacketModel E τ L component l (fun _ => 0) x ν n H)

set_option maxHeartbeats 1200000 in
theorem kl_packet_eigen (h : P.AllPowers) (r : Places S K → ℕ)
    (i : l) (u : BadVectors E τ L component i.val) :
    P.pure i u (fun j => klGoodAction (P.good i j) (r j)) (fun j => (P.arch i j).v) =
      (Primes.basis r (x i.val) : ℂ) • P.vector i u := by
  let b := fun j => klGoodAction (P.good i j) (r j)
  let v := fun j => (P.good i j).v
  let a := fun j => (P.arch i j).v
  let z := (Primes.basis r (x i.val) : ℂ)
  have pair (d : ∀ j, (P.good i j).X) :
      ⟪P.pure i u d a,P.pure i u b a⟫_ℂ = ⟪P.pure i u d a,z • P.pure i u v a⟫_ℂ := by
    rw [inner_smul_right,P.pair,P.pair]
    simp only [b,v,z,kl_good_eigen _ (h i _),inner_smul_right,prod_mul_distrib,
      Primes.basis,Complex.ofReal_prod]
    ring
  change P.pure i u b a = z • P.pure i u v a
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜:=ℂ) |>.mp
  rw [inner_sub_left,inner_smul_left,inner_sub_right,inner_sub_right,pair b,pair v]
  simp


theorem kl_packet_ideal_eigen (h : P.AllPowers) (i : l)
    (u : BadVectors E τ L component i.val)
    (α : FinitePlace F → ℂˣ)
    (ha : ∀ w ∉ E, ‖(α w : ℂ)‖ = 1)
    (hx : ∀ j, x i.val j = 2 * (α (goodPlace j) : ℂ).re)
    (bad : ∀ w : FinitePlace F, w ∈ E ↔ w.maximalIdeal.asIdeal ∈ S)
    (I : Ideal (𝓞 F)) (hl : 1 ≤ (Ideal.absNorm I : ℝ)) (hu : (Ideal.absNorm I : ℝ) ≤ K)
    (cop : ∀ w ∈ E, ¬ w.maximalIdeal.asIdeal ∣ I) :
    P.pure i u (fun j => klGoodAction (P.good i j) (heckeExponents I j))
      (fun j => (P.arch i j).v) =
      wwEulerCoeff E (fun w => (α w : ℂ)) I • P.vector i u := by
  have eq (q : Places S K) : (goodPlace q).maximalIdeal.asIdeal = q.val :=
    congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal (FinitePlace.maximalIdeal_mk (goodPrime q))
  have hq (q : Places S K) : goodPlace q ∉ E :=
    fun e => q.property.2.2.1 (eq q ▸ (bad _).mp e)
  rw [kl_packet_eigen P h]
  refine congrArg (fun c : ℂ => c • P.vector i u) ?_
  let a := fun w => (α w : ℂ)
  refine hecke_basis_ideal (wwEulerCoeff E a) (wwEulerCoeff_one E a)
    (wwEulerCoeff_mul E a) (x i.val) (fun j => a (goodPlace j))
    (fun j => (α (goodPlace j)).ne_zero) (fun j => by rw [hx]; exact ww_unitary_trace _ (ha _ (hq j)))
    ?_ I hl hu (fun w hw => cop w ((bad w).mpr hw))
  intro q r
  have H := wwEulerCoeff_pow E a (goodPlace q) r
  rw [eq] at H
  exact H.trans (if_neg (hq q))

end QuadraticTwists.Hilbert.Hecke
