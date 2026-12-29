import HilbertKLPacketEigen

/-! §24, lines 5487–5669. A bound on the first normalized shell on
the packet vector is equivalent to unitary trace coordinates. The
extension away from the Hecke window is auxiliary. Only ideals in
the window enter the common eigenvector assertion. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel projMeas projBorel sphericalHaar_finite

theorem ww_trace_unit_exists (x : ℝ) (h : |x| ≤ 2) :
    ∃ a : ℂˣ, ‖(a : ℂ)‖ = 1 ∧ x = 2 * (a : ℂ).re := by
  let z : ℂ := ⟨x / 2, Real.sqrt (1 - (x / 2)^2)⟩
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have hp : 0 ≤ 1 - (x / 2)^2 := by nlinarith
  have hn : ‖z‖ = 1 := by
    have he : ‖z‖^2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change x / 2 * (x / 2) + Real.sqrt _ * Real.sqrt _ = 1
      rw [Real.mul_self_sqrt hp]
      ring
    nlinarith [norm_nonneg z]
  refine ⟨Units.mk0 z (norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)),hn,?_⟩
  change x = 2 * (x / 2)
  ring

variable {F ι H : Type} [Field F] [NumberField F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {x : ι → Places S K → ℝ}
    {ν : InfinitePlace F → Measure RealPGL} {n : InfinitePlace F → ℕ}
    (P : PacketModel E τ L component l (fun _ => 0) x ν n H)

theorem ww_first_shell_norm (h : P.AllPowers) (i : l) (j : Places S K) :
    ‖klGoodAction (P.good i j) 1‖ = |x i.val j| := by
  rw [kl_good_eigen _ (h i j),norm_smul,(P.good i j).unit,mul_one,
    Complex.norm_real,Real.norm_eq_abs,Typical.U]

theorem ww_unitary_shell_iff (h : P.AllPowers) :
    (∀ i : l, ∀ j, ‖klGoodAction (P.good i j) 1‖ ≤ 2) ↔
    ∃ α : ι → FinitePlace F → ℂˣ, (∀ i w, ‖(α i w : ℂ)‖ = 1) ∧
      ∀ i ∈ l, ∀ j, x i j = 2 * (α i (goodPlace j) : ℂ).re := by
  constructor
  · intro hb
    have hex (i : ι) (j : Places S K) :
        ∃ a : ℂˣ, ‖(a : ℂ)‖ = 1 ∧ (i ∈ l → x i j = 2 * (a : ℂ).re) := by
      by_cases hi : i ∈ l
      · obtain ⟨a,ha,he⟩ := ww_trace_unit_exists (x i j)
          ((ww_first_shell_norm P h ⟨i,hi⟩ j) ▸ hb ⟨i,hi⟩ j)
        exact ⟨a,ha,fun _ => he⟩
      · exact ⟨1,by simp,fun hi' => (hi hi').elim⟩
    choose a ha he using hex
    refine ⟨fun i => Function.extend goodPlace (a i) (fun _ => 1),?_,?_⟩
    · intro i w
      dsimp only
      by_cases hw : ∃ j : Places S K, goodPlace j = w
      · obtain ⟨j,rfl⟩ := hw
        rw [good_inj.extend_apply]
        exact ha i j
      · rw [Function.extend_apply' _ _ _ hw]
        simp
    · intro i hi j
      dsimp only
      rw [good_inj.extend_apply]
      exact he i j hi
  · rintro ⟨α,ha,he⟩ i j
    rw [ww_first_shell_norm P h,he i.val i.property j,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have ht := Complex.abs_re_le_norm (α i.val (goodPlace j) : ℂ)
    rw [ha] at ht
    linarith

set_option maxHeartbeats 1500000 in
theorem ww_common_vector (h : P.AllPowers)
    (hb : ∀ i : l, ∀ j, ‖klGoodAction (P.good i j) 1‖ ≤ 2)
    (bad : ∀ w : FinitePlace F, w ∈ E ↔ w.maximalIdeal.asIdeal ∈ S) :
    ∃ α : ι → FinitePlace F → ℂˣ, (∀ i w, ‖(α i w : ℂ)‖ = 1) ∧
      (∀ i ∈ l, ∀ j, x i j = 2 * (α i (goodPlace j) : ℂ).re) ∧
      ∀ (i : l) (u : BadVectors E τ L component i.val)
        (I : Ideal (𝓞 F)), 1 ≤ (Ideal.absNorm I : ℝ) → (Ideal.absNorm I : ℝ) ≤ K →
        (∀ w ∈ E, ¬ w.maximalIdeal.asIdeal ∣ I) →
        P.pure i u (fun j => klGoodAction (P.good i j) (heckeExponents I j))
          (fun j => (P.arch i j).v) =
          wwEulerCoeff E (fun w => (α i.val w : ℂ)) I • P.vector i u := by
  obtain ⟨α,ha,he⟩ := (ww_unitary_shell_iff P h).mp hb
  exact ⟨α,ha,he,fun i u => kl_packet_ideal_eigen P h i u (α i.val)
    (fun w _ => ha i.val w) (he i.val i.property) bad⟩

end QuadraticTwists.Hilbert.Hecke
