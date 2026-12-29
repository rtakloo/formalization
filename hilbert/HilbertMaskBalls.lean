import HilbertConductorCharacter
import Mathlib.Topology.LocallyConstant.Basic

/-! §23. Reciprocal radii at a finite place. The additive character
has conductor O, and the unit ball has additive mass one. The compact
tube lemma supplies one translation radius for the whole mask. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open scoped Classical Topology
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "μv" => localHaar w.maximalIdeal
attribute [local instance] localMeas localBorel localProper hHaar
variable {ψ : fieldAt w → ℂ}

theorem normalized_conductor {τ : fieldAt w → ℂ} {d : ℕ}
    (h : BallConductor (F:=F) w τ d) (Δ : K) (hΔ : ‖Δ‖ = q^d) :
    BallConductor (F:=F) w (fun x => τ (Δ*x)) 0 := by
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hp : Δ ≠ 0 := norm_pos_iff.mp (hΔ.symm ▸ (pow_pos hq d))
  constructor
  · intro x y
    rw [mul_add,h.add]
  · intro x hx
    rw [pow_zero] at hx
    apply h.trivial
    rw [norm_mul,hΔ]
    exact mul_le_of_le_one_right (pow_pos hq d).le hx
  obtain ⟨x,hx,hne⟩ := h.witness
  refine ⟨x/Δ,?_,?_⟩
  · rw [norm_div,hΔ,div_le_iff₀ (pow_pos hq d),pow_one,mul_comm,← pow_succ]
    exact hx
  rwa [mul_div_cancel₀ _ hp]

theorem tiny_radius (r : ℕ) : (μv).real (Metric.closedBall (0:K) (q^r)⁻¹) = (q^r)⁻¹ := by
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  induction r with
  | zero => rw [pow_zero,inv_one,unit_radius]
  | succ r ih =>
    obtain ⟨p,hp⟩ := completion_generator w.maximalIdeal
    have he : ‖(p:K)^r‖ = (q^r)⁻¹ := by rw [norm_pow,prime_norm _ _ hp,inv_pow]
    have hn : (p:K)^r ≠ 0 := norm_ne_zero_iff.mp (he.symm ▸ (inv_pos.mpr (pow_pos hq r)).ne')
    have hh := residue_volume w _ hn
    rw [he,ih] at hh
    rw [pow_succ,mul_inv]
    apply mul_left_cancel₀ hq.ne'
    rw [← hh,mul_left_comm,mul_inv_cancel₀ hq.ne',mul_one]

theorem inverse_ball (h : BallConductor (F:=F) w ψ 0) (x : K) (r : ℕ) :
    (∫ y in Metric.closedBall (0:K) (q^r), ψ (x*y) ∂μv) =
      if ‖x‖ ≤ (q^r)⁻¹ then (↑(q^r):ℂ) else 0 := by
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hj : q^0 < ‖x‖ * q^r → q^(0+1) ≤ ‖x‖*q^r := by
    obtain ⟨p,hp⟩ := completion_generator w.maximalIdeal
    simpa only [norm_mul,norm_pow,norm_inv,prime_norm _ _ hp,inv_inv] using
      radius_jump w (x*((p:K)⁻¹)^r) 0
  rw [ball_fourier w h x _ hj,large_radius,pow_zero,← one_div (q^r)]
  simp only [le_div_iff₀ (pow_pos hq r)]

theorem uniform_mask (f : K → ℂ) (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    ∃ r : ℕ, ∀ x y : K, ‖y‖ ≤ (q^r)⁻¹ → f (x+y) = f x := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  let A := {p : K × K | f (p.1+p.2) = f p.1}
  have ha : IsOpen A := by
    have h1 := hf.comp_continuous (continuous_fst.add continuous_snd)
    have h2 := hf.comp_continuous (continuous_fst (Y:=K))
    simpa only [Pi.sub_apply,Function.comp_apply,sub_eq_zero,A] using (h1.sub h2).isOpen_fiber 0
  have hsub : tsupport f ×ˢ ({0} : Set K) ⊆ A := by
    rintro ⟨x,y⟩ ⟨_,hy⟩
    change y = 0 at hy
    simp [A,hy]
  obtain ⟨U,V,_,hv,hu,h0,hA⟩ := generalized_tube_lemma hc.isCompact isCompact_singleton ha hsub
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (Set.singleton_subset_iff.mp h0))
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hq)
  rw [inv_pow] at hr
  refine ⟨r,fun x y hy => ?_⟩
  have hv' (z : K) (hz : ‖z‖ ≤ (q^r)⁻¹) : z ∈ V :=
    he (by rw [Metric.mem_ball,dist_zero_right]; exact hz.trans_lt hr)
  by_cases hx : f x = 0
  · by_cases hxy : f (x+y) = 0
    · exact hxy.trans hx.symm
    have e : f ((x+y)+(-y)) = f (x+y) :=
      hA (a:=(x+y,-y)) ⟨hu (subset_tsupport f hxy),hv' _ (by rwa [norm_neg])⟩
    simpa only [add_neg_cancel_right] using e.symm
  exact hA (a:=(x,y)) ⟨hu (subset_tsupport f hx),hv' _ hy⟩

end QuadraticTwists.Hilbert.Hecke
