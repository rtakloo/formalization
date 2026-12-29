import HilbertOpenSummable
import HilbertEulerWW

/-! §§24–25. Almost-everywhere absolute convergence of the ungrouped
rational kernel on the two additive axes. This is a geometric result
and is independent of any spectral expansion. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "G" => (F × F)
local notation "V" => InfinitePlace F
local notation "P" => FinitePlace F
attribute [local instance] adelicMeas adelicBorel fieldMeas planeAction localMeas localBorel
  localProper hHaar pairSigma pairInv

theorem bruhat_absolute (ψ : U → ℂ) (unitψ : ∀ x, ‖ψ x‖ = 1)
    (test : Matrix (Fin 2) (Fin 2) U → ℂ) (scalar : scalarFixed test)
    (D : ℂ) (hD : D ≠ 0) (z : U × U)
    (hu : Summable fun p : Fˣ × F => upperOrbital test 1 p.1
      (algebraMap F U p.2 + z.1 - algebraMap F U (p.1:F) * z.2))
    (ho : Summable fun p : Fˣ × G =>
      openOrbital ψ test D p.1 (reflectPlane (p.2 +ᵥ z))) :
    Summable (geometricTerm test scalar z) := by
  apply bruhatEquiv.summable_iff.mp
  apply Summable.sum
  · refine hu.congr ?_
    rintro ⟨r,b⟩
    change upperOrbital test 1 r _ = test (shiftMatrix z (upperRep r b))
    rw [upperOrbital,div_one,shift_upper]
  refine Summable.of_norm_bounded _ ((summable_norm_iff.mpr ho).mul_right ‖D‖) ?_
  rintro ⟨d,x,y⟩
  change ‖test (shiftMatrix z (cell (-x) y (d:F)))‖ ≤
    ‖openOrbital ψ test D d (reflectPlane ((x,y) +ᵥ z))‖ * ‖D‖
  rw [shift_open,openOrbital,norm_div,norm_mul,unitψ,one_mul,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hD)]
  exact le_rfl

variable [IsTotallyReal F] [Countable F]
attribute [local instance] addA addAA rationalInv rationalConst rationalMeas axisAction axisConst axisMeas axisInv

set_option maxHeartbeats 2500000 in
theorem geometric_absolute (v : V) (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    {S : Set (Ideal (𝓞 F))} {K : ℝ} (r : Places S K → ℕ)
    (bad : Finset P) (bad_eq : ∀ w ∈ bad, w.maximalIdeal.asIdeal ∈ S)
    (μ : Measure U) [SFinite μ] [μ.IsAddHaarMeasure] [μ.Regular]
    (s : Set U) (hdom : IsAddFundamentalDomain G (s ×ˢ s) (μ.prod μ))
    (axis : IsAddFundamentalDomain F s μ) [IsFiniteMeasure (μ.restrict s)]
    (t : LocalTests F) (τ : ∀ w : P, fieldAt w → ℂ)
    (hτ : ∀ w, Continuous (τ w) ∧ ∀ z, ‖τ w z‖ = 1)
    (hτ0 : ∀ w ∉ bad, ∀ z ∈ w.maximalIdeal.adicCompletionIntegers F, τ w z = 1)
    (hbad : ∀ w ∉ bad, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (hm : μ (stdBox F) = ∏ w ∈ bad, differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w)
    (ψ : U → ℂ) (unitψ : ∀ z, ‖ψ z‖ = 1)
    (productψ : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) * ∏ j, charOne (archCoord j (y.1 j)))
    (scalar : scalarFixed (eulerTest n r bad t)) :
    ∀ᵐ z ∂(μ.restrict s).prod (μ.restrict s), Summable (geometricTerm (eulerTest n r bad t) scalar z) := by
  let test := eulerTest n r bad t
  let Z := Real.sqrt (absDiscWW F) * zetaWW bad * ∏ j, projMass (n j)
  let E := Real.exp (-2*Real.pi*Fintype.card V)
  let D := (↑(Z*E*E):ℂ)
  let u := openOrbital ψ test D
  let L := coverIdeal bad t.fixed
  let d := fun w => coverCost w (t.fixed w).indices (t.fixed w).B
  have hz : 0 < Z := ww_den_pos bad n hn
  have hD : D ≠ 0 := by unfold D E; exact_mod_cast (by positivity : Z * Real.exp (-2*Real.pi*Fintype.card V) * Real.exp (-2*Real.pi*Fintype.card V) ≠ 0)
  let scale := differentScale (localExponent (differentIdeal ℤ (𝓞 F)))
  have hu' (w) (hw : w ∉ bad) : scale w = 1 := by simp [scale,differentScale,hbad w hw]
  have hc (w) : scale w ≤ 1 := (different_range _ w).2
  have hp (w) : scale w ≠ 0 := (different_range _ w).1
  letI : ∀ w : FinitePlace F, MeasureSpace (pairAt w) := planeSpace scale
  letI : ∀ w : FinitePlace F, SigmaFinite (volume : Measure (pairAt w)) :=
    fun w => scaled_sigma scale (fun j => ((hc j).trans_lt ENNReal.one_lt_top).ne) w
  have hR := plane_reflect μ
  have packet (x : Fˣ) (hx : ¬ ((u x ∘ reflectPlane) =ᵐ[μ.prod μ] fun _ => 0)) :
      (∀ j, 0 < coords x j) ∧ detSupport L r x ∧
      localPacket pairAt (μ.prod μ) n r bad d x (u x ∘ reflectPlane) := by
    have hnz : ¬ (u x =ᵐ[μ.prod μ] fun _ => 0) :=
      fun h => hx (hR.quasiMeasurePreserving.ae h)
    obtain ⟨pos,pr⟩ := raw_to_matrix μ n hn r bad t bad_eq
      (phasePair τ) (fun w => ⟨(hτ w).1.comp (continuous_fst.add continuous_snd),fun z => (hτ w).2 _⟩)
      (fun w hw z hz => hτ0 w hw _ (add_mem hz.1 hz.2)) ψ test (disc_bound F) (zeta_bound bad) x (Filter.Eventually.of_forall
        (euler_open n r bad t ψ τ hτ0 productψ x)) hnz
    obtain ⟨det,loc⟩ := adelic_packet hu' hc hp hm hnz (matrix_packet scale hnz pr)
    exact ⟨pos,det,packet_pullback pairAt loc hR⟩
  have ho := open_summable hdom v n hn r L (cover_positive bad t.fixed)
    pairAt bad d (fun x => u x ∘ reflectPlane) packet
  rw [← Measure.prod_restrict] at ho
  filter_upwards [upper_summable μ axis v n hn r bad t,ho] with z hu h
  exact bruhat_absolute ψ unitψ test scalar D hD z hu h

end QuadraticTwists.Hilbert.Hecke
