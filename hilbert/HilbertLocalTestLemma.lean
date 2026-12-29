import HilbertLocalFamily

/-! §23, Lemma localtest. In the relative tempered family we prove
the existence of one common compactly supported smooth test, its
uniform error, support bound and the exact conductor cutoffs.
The relative newform and Kirillov data come from Schmidt §2.4 and
§3.2 and Michel–Venkatesh (3.8). For the conductor bound we use
Corbett, arXiv:1706.04988v3, Cor. 2.9 (10), at n=2. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
attribute [local instance] localMeas localBorel localProper hHaar
variable (D : TestDual) (ψ : fieldAt w → ℂ) (P : KirillovAction w D ψ)
  (h : ∀ σ, D.X σ) (H : AmbientModel w D ψ P h)
  (label : D.Ω → LocalLabel) (x : D.Ω → ℝ)
  (L : LocalFamily w D ψ P h H label x)

theorem family_radius (σ : D.Ω)
    (unram : (label σ).1 = 0 → ∃ α β : ℂ, ‖α‖ = 1 ∧ α*β = 1 ∧
      (L.table σ).table.b = (α+β) * (Real.sqrt q:ℂ)⁻¹)
    (unused : (label σ).1 ≠ 0 → x σ = 0) : |x σ| ≤ satakeRadius q := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  by_cases hc : (label σ).1 = 0
  · obtain ⟨α,β,ha,hm,hb⟩ := unram hc
    obtain ⟨z,hz,he⟩ := real_satake_parameter hq α β ha hm
    have ht := L.satake σ hc
    rw [(L.table σ).residue,hb,he] at ht
    have hp : 0 < q := zero_lt_one.trans hq
    have hn : 1+(q:ℂ)⁻¹ ≠ 0 := by
      exact_mod_cast (show 1+q⁻¹ ≠ 0 by positivity)
    rwa [← Complex.ofReal_injective (mul_left_cancel₀ hn ht)]
  rw [unused hc,abs_zero]
  exact (satake_radius hq).1

include L in
theorem family_exact (hψ : BallConductor (F:=F) w ψ 0) (r : ℕ) (hr : 1 ≤ r) :
    ∃ f : D.G → ℂ, SmoothTest D f ∧ ∀ σ v,
      (∫ g, f g • D.ρ σ g v ∂D.μ) =
        if (label σ).1 ≤ r then inner (𝕜:=ℂ) (h σ) v • h σ else 0 := by
  obtain ⟨U,hu⟩ := realize_unit w D ψ P hψ
  exact common_exact_cutoff D label x h _ (family_common w D ψ P h H label x L hu) r hr

/-- The chosen label criterion may prescribe a conductor for either
member of the twist pair. The cutoff does not depend on δ. -/
theorem local_test_lemma
    (hψ : BallConductor (F:=F) w ψ 0)
    (unram : ∀ σ, (label σ).1 = 0 → ∃ α β : ℂ, ‖α‖ = 1 ∧ α*β = 1 ∧
      (L.table σ).table.b = (α+β) * (Real.sqrt q:ℂ)⁻¹)
    (unused : ∀ σ, (label σ).1 ≠ 0 → x σ = 0)
    (χ : K → ℂ) (hc : IsLocallyConstant ((unitShell w).indicator χ))
    (hr : ∀ y ∈ unitShell w, conj (χ y) = χ y)
    (twist : D.Ω → D.Ω) (V : ∀ σ, D.X σ ≃ₗᵢ[ℂ] D.X (twist σ))
    (hw : ∀ σ v, ∀ᵐ y ∂P.ν, P.W (twist σ) (V σ v) y = χ y * P.W σ v y)
    (detχ : D.G → ℂ) (hd : IsLocallyConstant detχ)
    (hv : ∀ σ g v, D.ρ (twist σ) g (V σ v) = detχ g • V σ (D.ρ σ g v))
    {r : ℕ} (inv : Function.Involutive twist)
    (corbett : ∀ σ, ∃ s : ℕ, (label (twist σ)).1 ≤ (label σ).1 + r*(2-s))
    (c : ℕ) (J : JointLabel → Prop) (fixed : ∀ p, J p → p.1.1 = c ∨ p.2.1 = c)
    {δ : ℝ} (hδ : 0 < δ) : localTestConclusion D label h twist r c J δ := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  obtain ⟨U,hu⟩ := realize_unit w D ψ P hψ
  obtain ⟨M,hM,hs,hm⟩ := realize_twist w D ψ P hψ χ hc hr h
    (fun σ => (family_sample w D ψ P h H label x L σ).shell) twist V hw
  have hx := fun σ => family_radius w D ψ P h H label x L σ (unram σ) (unused σ)
  exact local_test D label x h _ twist V M (family_common w D ψ P h H label x L hu)
    detχ hd hv hM hs hm hq hx (family_admissible w D ψ P h H label x L)
    inv corbett c J fixed hδ

/-- The same single-test statement from Booker–Lee–Strömbergsson,
Lemma 1.4 (1.1), for representations with trivial central character. -/
theorem local_test_bls
    (hψ : BallConductor (F:=F) w ψ 0)
    (unram : ∀ σ, (label σ).1 = 0 → ∃ α β : ℂ, ‖α‖ = 1 ∧ α*β = 1 ∧
      (L.table σ).table.b = (α+β) * (Real.sqrt q:ℂ)⁻¹)
    (unused : ∀ σ, (label σ).1 ≠ 0 → x σ = 0)
    (χ : K → ℂ) (hc : IsLocallyConstant ((unitShell w).indicator χ))
    (hr : ∀ y ∈ unitShell w, conj (χ y) = χ y)
    (twist : D.Ω → D.Ω) (V : ∀ σ, D.X σ ≃ₗᵢ[ℂ] D.X (twist σ))
    (hw : ∀ σ v, ∀ᵐ y ∂P.ν, P.W (twist σ) (V σ v) y = χ y * P.W σ v y)
    (detχ : D.G → ℂ) (hd : IsLocallyConstant detχ)
    (hv : ∀ σ g v, D.ρ (twist σ) g (V σ v) = detχ g • V σ (D.ρ σ g v))
    {r : ℕ} (inv : Function.Involutive twist)
    (bls : ∀ σ, (label (twist σ)).1 ≤ max (label σ).1 (2*r))
    (c : ℕ) (J : JointLabel → Prop) (fixed : ∀ p, J p → p.1.1 = c ∨ p.2.1 = c)
    {δ : ℝ} (hδ : 0 < δ) : localTestConclusion D label h twist r c J δ := by
  exact local_test_lemma w D ψ P h H label x L hψ unram unused χ hc hr twist V hw
    detχ hd hv inv (conductor_witness label twist bls) c J fixed hδ

end QuadraticTwists.Hilbert.Hecke
