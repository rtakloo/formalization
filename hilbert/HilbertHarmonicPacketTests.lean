import HilbertHarmonicLocalLimits
import HilbertHarmonicApproximation

/-! §28, lines 6687–6705. Assemble the tests on the same exceptional
duals for all packets and weights. The fixed cutoff is itself a spectral
test. Only the second product limit uses the sign hypotheses. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset
open scoped Classical
set_option maxHeartbeats 1800000
variable {F ι : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
attribute [local instance] localMeas localBorel localProper hHaar

theorem harmonic_packet_indicator (E : Finset P) (s : Finset ι)
    (p : ∀ v ∈ E, ι → Prop) (i : ι) (hi : i ∈ s) :
    (∏ v ∈ E, if h : v ∈ E then (if p v h i then (1:ℝ) else 0) else 1) =
      if i ∈ s.filter (fun j => ∀ v, ∀ h : v ∈ E, p v h j) then 1 else 0 := by
  by_cases hp : ∀ v, ∀ h : v ∈ E, p v h i
  · rw [if_pos (mem_filter.mpr ⟨hi,hp⟩)]
    exact prod_eq_one fun v hv => by rw [dif_pos hv,if_pos (hp v hv)]
  rw [if_neg (fun h => hp (mem_filter.mp h).2)]
  push_neg at hp
  obtain ⟨v,hv,hn⟩ := hp
  exact prod_eq_zero hv (by rw [dif_pos hv,if_neg hn])

theorem harmonic_packet_cutoff (v : P) {τ : fieldAt v → ℂ} {d : ℕ}
    (L : TracePlace v τ d) (D : MixedFamily v L)
    (hc : BallConductor (F:=F) v τ d) (r c : ℕ) :
    ∃ C : SpectralTest L.D L.h, ∀ x, C.A x =
      if (D.label x).1 ≤ max 2 (c+2*r) then 1 else 0 := by
  obtain ⟨f,hf,he⟩ := family_exact v L.D L.ψ L.P L.h L.H D.label D.x D.family
    (place_normalized_character v L hc) (max 2 (c+2*r)) (by omega)
  refine ⟨⟨f,hf,fun x => if (D.label x).1 ≤ max 2 (c+2*r) then 1 else 0,?_⟩,fun _ => rfl⟩
  intro x u
  rw [he]
  by_cases hx : (D.label x).1 ≤ max 2 (c+2*r) <;> simp only [hx, if_true, if_false, Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul]

theorem harmonic_packet_tests (E : Finset P) {τ : ∀ v : P, fieldAt v → ℂ} {d : P → ℕ}
    (L : ∀ v ∈ E, TracePlace v (τ v) (d v)) (D : ∀ v hv, MixedFamily v (L v hv))
    (hc : ∀ v ∈ E, BallConductor (F:=F) v (τ v) (d v))
    (twist : ∀ v hv, (L v hv).D.Ω → (L v hv).D.Ω) (r c : P → ℕ)
    (Q : P → JointLabel → Prop) (δ : ℕ → ℝ)
    (he : ∀ n, 0 ≤ δ n) (ht : Tendsto δ atTop (𝓝 0))
    (tests : ∀ v hv n, localTestConclusion (L v hv).D (D v hv).label (L v hv).h
      (twist v hv) (r v) (c v) (Q v) (δ n))
    (s : ℕ → Finset ι) (component : ∀ v hv, ℕ → ι → (L v hv).D.Ω) :
    let S := fun v hv => {x | Q v (twistPair (D v hv).label (twist v hv) x)}
    let T := fun v hv => {x | ((D v hv).label x).1 ≤ max 2 (c v+2*r v)}
    let Ω := fun k => (s k).filter (fun i => ∀ v, ∀ hv : v ∈ E, component v hv k i ∈ S v hv)
    let Γ := fun k => (s k).filter (fun i => ∀ v, ∀ hv : v ∈ E, component v hv k i ∈ T v hv)
    let J := fun k i v => if hv : v ∈ E then
      (if component v hv k i ∈ S v hv then (1:ℝ) else 0) else 1
    let b := fun v => if hv : v ∈ E then (L v hv).pl.real (S v hv) else 1
    ∃ (B : ∀ v hv, ℕ → SpectralTest (L v hv).D (L v hv).h)
      (C : ∀ v hv, SpectralTest (L v hv).D (L v hv).h),
    let U := fun k i v => if hv : v ∈ E then (C v hv).A (component v hv k i) else 1
    let A := fun n k i v => if hv : v ∈ E then (B v hv n).A (component v hv k i) else 1
    let m := fun n v => if hv : v ∈ E then ∫ x, (B v hv n).A x ∂(L v hv).pl else 1
    let z := fun n v => if hv : v ∈ E then
      ∫ x, (B v hv n).A x * labelSign ((D v hv).label x).2 ∂(L v hv).pl else 1
    (∀ k, Ω k ⊆ s k) ∧
    (∀ k, ∀ i ∈ s k, (∏ v ∈ E, J k i v) = if i ∈ Ω k then 1 else 0) ∧
    (∀ k, ∀ i ∈ s k, (∏ v ∈ E, U k i v) = if i ∈ Γ k then 1 else 0) ∧
    (∀ n k, ∀ i ∈ s k, ∀ v ∈ E,
      (0 ≤ A n k i v ∧ A n k i v ≤ 1) ∧ |J k i v| ≤ 1 ∧
      (U k i v = 0 ∨ U k i v = 1) ∧
      (U k i v = 0 → A n k i v = 0 ∧ J k i v = 0) ∧ |A n k i v - J k i v| ≤ δ n) ∧
    (∀ v ∈ E, Tendsto (fun n => m n v) atTop (𝓝 (b v))) ∧
    Tendsto (fun n => ∏ v ∈ E, m n v) atTop (𝓝 (∏ v ∈ E, b v)) ∧
    ∀ (ε : ℝ) (σ : P → ℝ),
    (∀ v hv, ∀ x ∈ S v hv, labelSign ((D v hv).label x).2 = σ v) →
    (∀ v ∈ E, Tendsto (fun n => z n v) atTop (𝓝 (σ v * b v))) ∧
    (ε * (∏ v ∈ E, σ v) = 1 →
      Tendsto (fun n => (∏ v ∈ E, m n v) + ε * (∏ v ∈ E, z n v))
        atTop (𝓝 (2 * ∏ v ∈ E, b v))) := by
  intro S T Ω Γ J b
  choose B hB using fun v hv => harmonic_local_limits v (L v hv) (D v hv) (hc v hv)
    (twist v hv) (r v) (c v) (Q v) δ he ht (tests v hv)
  choose C hC using fun v hv => harmonic_packet_cutoff v (L v hv) (D v hv) (hc v hv) (r v) (c v)
  refine ⟨B,C,?_⟩
  intro U A m z
  have hm : ∀ v ∈ E, Tendsto (fun n => m n v) atTop (𝓝 (b v)) := by
    intro v hv
    simpa only [m,b,dif_pos hv] using (hB v hv).2.2.2.2.1
  have lim := tendsto_finset_prod E hm
  refine ⟨fun k => filter_subset _ _,?_,?_,?_,hm,lim,?_⟩
  · intro k i hi
    exact harmonic_packet_indicator E (s k) (fun v hv j => component v hv k j ∈ S v hv) i hi
  · intro k i hi
    by_cases h : ∀ v, ∀ hv : v ∈ E, component v hv k i ∈ T v hv
    · rw [if_pos (show i ∈ Γ k from mem_filter.mpr ⟨hi,h⟩)]
      refine prod_eq_one fun v hv => ?_
      simp only [U,dif_pos hv,hC]
      exact if_pos (h v hv)
    rw [if_neg (show i ∉ Γ k from fun h' => h (mem_filter.mp h').2)]
    push_neg at h
    obtain ⟨v,hv,hn⟩ := h
    apply prod_eq_zero hv
    simp only [U,dif_pos hv,hC]
    exact if_neg hn
  · intro n k i _ v hv
    let x := component v hv k i
    have h := (hB v hv).2.2.2.1 n x
    have sub : S v hv ⊆ T v hv := (hB v hv).2.1
    simp only [U,A,J,dif_pos hv,hC]
    refine ⟨h.1,?_,?_,?_,h.2.2⟩
    · split <;> simp
    · split <;> simp
    · intro hz
      have hx : x ∉ T v hv := by
        intro hx
        change ((D v hv).label (component v hv k i)).1 ≤ max 2 (c v+2*r v) at hx
        rw [if_pos hx] at hz
        exact one_ne_zero hz
      exact ⟨h.2.1 hx,if_neg (fun hs => hx (sub hs))⟩
  intro ε σ hs
  have hz : ∀ v ∈ E, Tendsto (fun n => z n v) atTop (𝓝 (σ v * b v)) := by
    intro v hv
    simpa only [z,b,dif_pos hv] using (hB v hv).2.2.2.2.2 (σ v) (hs v hv)
  refine ⟨hz,fun sign => ?_⟩
  have hp := lim.add ((tendsto_finset_prod E hz).const_mul ε)
  rw [prod_mul_distrib,← mul_assoc,sign,one_mul] at hp
  simpa only [two_mul] using hp

end QuadraticTwists.Hilbert.Hecke
