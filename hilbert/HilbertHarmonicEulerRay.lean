import HilbertMixedEulerContinuation
import HilbertMollifierFullEvent
import HilbertTTWhittakerPeriod

/-!
# §28, TeX lines 6682–6686. Restoring the missing Euler factors

The full and partial standard L-functions are specified on a right
real ray. Multiply by the finite Euler polynomial before continuing
the equality. At no point is convergence of the Euler product required
on the critical line. A missing root is represented by zero.
-/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Finset MeasureTheory
open scoped Classical Topology
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

def harmonicFullRay (a d : P → ℂ) (Z : ℂ → ℂ) : Prop :=
  ∃ B : ℝ, ∀ x : ℝ, B < x → Z x = ∏' w, goodEuler w (a w) (d w) x

def harmonicEulerPoly (w : P) (a d s : ℂ) :=
  let t := (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) ^ (-s)
  1 - (a+d)*t + (a*d)*t^2

theorem harmonic_poly_inv (w : P) (a d s : ℂ) :
    harmonicEulerPoly w a d s = (goodEuler w a d s)⁻¹ := by
  simp only [harmonicEulerPoly,goodEuler,mul_inv,inv_inv]
  ring

theorem harmonic_euler_roots (w : P) {a d b c : ℂ} (ht : a+d = b+c)
    (hp : a*d = b*c) (s : ℂ) : goodEuler w a d s = goodEuler w b c s := by
  apply inv_injective
  rw [← harmonic_poly_inv,← harmonic_poly_inv]
  simp only [harmonicEulerPoly,ht,hp]

theorem harmonic_root_nonzero (w : P) (a : ℂ) (ha : ‖a‖ ≤ 1)
    (s : ℂ) (hs : 0 < s.re) :
    1 - a * (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) ^ (-s) ≠ 0 := by
  have hq : 1 < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have h : ‖a * (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul,← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq),Complex.neg_re]
    exact (mul_le_of_le_one_left (by positivity) ha).trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hs))
  intro he
  rw [← sub_eq_zero.mp he,norm_one] at h
  exact lt_irrefl _ h

theorem harmonic_poly_entire (w : P) (a d : ℂ) :
    Differentiable ℂ (harmonicEulerPoly w a d) := by
  have hn : (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans
      (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)).ne'
  have hp : Differentiable ℂ (fun s : ℂ => (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)^(-s)) :=
    fun _ => differentiableAt_id.neg.const_cpow (Or.inl hn)
  exact (differentiable_const (1:ℂ) |>.sub (hp.const_mul _)).add ((hp.pow 2).const_mul _)

variable (E : Finset (FinitePlace F)) {a d : FinitePlace F → ℂ}
    {α : FinitePlace F → ℂˣ} {L Z : ℂ → ℂ}

theorem harmonic_local_euler_ne (ht : ∀ w ∈ E, ‖a w‖ ≤ 1 ∧ ‖d w‖ ≤ 1)
    (s : ℂ) (hs : 0 < s.re) :
    (∏ w ∈ E, goodEuler w (a w) (d w) s) ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun w hw => ?_
  exact mul_ne_zero (inv_ne_zero (harmonic_root_nonzero _ _ (ht w hw).1 _ hs))
    (inv_ne_zero (harmonic_root_nonzero _ _ (ht w hw).2 _ hs))

theorem harmonic_clear_euler
    (ha : ∀ w ∉ E, ‖(α w:ℂ)‖ = 1)
    (hg : ∀ w ∉ E, a w+d w = (α w:ℂ)+(α w:ℂ)⁻¹ ∧ a w*d w = 1)
    (ht : ∀ w ∈ E, ‖a w‖ ≤ 1 ∧ ‖d w‖ ≤ 1)
    (hl : Differentiable ℂ L) (rl : MixedEulerRay E α L)
    (hz : Differentiable ℂ Z) (rz : harmonicFullRay a d Z) (s : ℂ) :
    Z s * (∏ w ∈ E, harmonicEulerPoly w (a w) (d w) s) = L s := by
  let M := fun z => Z z * ∏ w ∈ E, harmonicEulerPoly w (a w) (d w) z
  have hm : Differentiable ℂ M :=
    hz.mul (Differentiable.finset_prod (fun w _ => harmonic_poly_entire w _ _))
  obtain ⟨B,hB⟩ := rz
  have ray : MixedEulerRay E α M := by
    refine ⟨max B 1,?_⟩
    intro x hx
    obtain ⟨h1,h2⟩ := max_lt_iff.mp hx
    have hp := mixed_ray_product E α ha L hl rl (x:ℂ) h2
    let f := fun w : P => goodEuler w (a w) (d w) x
    have hc : HasProd (fun w : {w : P // w ∉ E} => f w.val) (L x) := by
      refine hp.congr_fun fun w => ?_
      exact harmonic_euler_roots w.val (hg _ w.property).1
        ((hg _ w.property).2.trans (mul_inv_cancel₀ (α w.val).ne_zero).symm) (x:ℂ)
    have h := HasProd.compl_mul (s:=(E : Set P)) (f:=f) hc (E.hasProd f)
    dsimp only [M]
    rw [hB x h1,hp.tprod_eq]
    change (∏' w, f w) * _ = _
    rw [h.tprod_eq]
    dsimp only [f]
    simp_rw [harmonic_poly_inv]
    rw [prod_inv_distrib,mul_assoc,mul_inv_cancel₀
      (harmonic_local_euler_ne E ht x (zero_lt_one.trans h2)),mul_one]
  exact congrFun (mixed_ray_unique E α hm hl ray rl) s


theorem harmonic_restore_euler
    (ha : ∀ w ∉ E, ‖(α w:ℂ)‖ = 1)
    (hg : ∀ w ∉ E, a w+d w = (α w:ℂ)+(α w:ℂ)⁻¹ ∧ a w*d w = 1)
    (ht : ∀ w ∈ E, ‖a w‖ ≤ 1 ∧ ‖d w‖ ≤ 1)
    (hl : Differentiable ℂ L) (rl : MixedEulerRay E α L)
    (hz : Differentiable ℂ Z) (rz : harmonicFullRay a d Z)
    (s : ℂ) (hs : 0 < s.re) :
    Z s = L s * ∏ w ∈ E, goodEuler w (a w) (d w) s := by
  have h := harmonic_clear_euler E ha hg ht hl rl hz rz s
  simp_rw [harmonic_poly_inv] at h
  rw [prod_inv_distrib,← div_eq_mul_inv,div_eq_iff (harmonic_local_euler_ne E ht s hs)] at h
  exact h

theorem harmonic_full_ray_match {b c : P → ℂ}
    (hs : ∀ w, a w + d w = b w + c w) (hp : ∀ w, a w * d w = b w * c w)
    (hl : Differentiable ℂ L) (rl : harmonicFullRay a d L)
    (hz : Differentiable ℂ Z) (rz : harmonicFullRay b c Z) : L = Z := by
  obtain ⟨B,h⟩ := rl
  obtain ⟨C,g⟩ := rz
  funext z
  refine (hl.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq
    (hz.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ _)
    (mixed_real_ray_freq (max B C) ?_) (Set.mem_univ z)
  intro y hy
  rw [h y (max_lt_iff.mp hy).1,g y (max_lt_iff.mp hy).2]
  exact tprod_congr fun w => harmonic_euler_roots w (hs w) (hp w) y

theorem harmonic_quadratic_ray_center {b c : P → ℂ} (χ : P → ℂ)
    (hχ : ∀ w, χ w ^ 2 = 1)
    (hs : ∀ w, χ w * (a w + d w) = b w + c w) (hp : ∀ w, a w * d w = b w * c w)
    (hl : Differentiable ℂ L) (rl : harmonicFullRay (χ*a) (χ*d) L)
    (hz : Differentiable ℂ Z) (rz : harmonicFullRay b c Z) : L (1/2) = Z (1/2) := by
  refine congrFun (harmonic_full_ray_match ?_ ?_ hl rl hz rz) _
  · intro w
    rw [Pi.mul_apply,Pi.mul_apply,← mul_add,hs]
  · intro w
    simp only [Pi.mul_apply]
    rw [mul_mul_mul_comm,← sq,hχ,one_mul,hp]

theorem harmonic_packet_local_euler {ι : Type} (Ω : ℕ → Finset ι)
    (u : ℕ → ι → P → ℂˣ) (Lfin : ℕ → ι → ℂ → ℂ) (W : ℕ → ι → ℂ)
    (partialRay : ∀ᶠ k in atTop, ∀ i ∈ Ω k,
      Differentiable ℂ (Lfin k i) ∧ MixedEulerRay E (u k i) (Lfin k i) ∧
      ∀ w ∉ E, ‖(u k i w:ℂ)‖ = 1)
    (fullRay : ∀ᶠ k in atTop, ∀ i ∈ Ω k, ∃ (M : ℂ → ℂ) (b c : P → ℂ),
      Differentiable ℂ M ∧ harmonicFullRay b c M ∧ W k i = M (1/2) ∧
      (∀ w ∉ E, b w + c w = (u k i w:ℂ)+(u k i w:ℂ)⁻¹ ∧ b w * c w = 1) ∧
      (∀ w ∈ E, ‖b w‖ ≤ 1 ∧ ‖c w‖ ≤ 1)) :
    ∀ᶠ k in atTop, ∀ i ∈ Ω k, ∃ b c : P → ℂ,
      (∀ w ∈ E, ‖b w‖ ≤ 1 ∧ ‖c w‖ ≤ 1) ∧
      W k i = Lfin k i (1/2) * ∏ w ∈ E, goodEuler w (b w) (c w) (1/2) := by
  filter_upwards [partialRay,fullRay] with k hu hv
  intro i hi
  obtain ⟨hl,rl,ha⟩ := hu i hi
  obtain ⟨M,b,c,hm,rm,hw,hg,ht⟩ := hv i hi
  exact ⟨b,c,ht,hw.trans (harmonic_restore_euler E ha hg ht hl rl hm rm _ (by norm_num))⟩


attribute [local instance] adelicMeas adelicBorel finiteGroupTop

/-- On a selected Whittaker line the incomplete center is real. Restore
the full center with explicit two-sided bounds even when it vanishes. -/
theorem harmonic_selected_euler [IsTotallyReal F]
    (N : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (σ : ∀ w (hw : w ∈ E), (N w hw).D.Ω)
    (ξ : Measure (AdeleRing (𝓞 F) F)) (s : Set (AdeleRing (𝓞 F) F))
    (φ : TraceQuotient F → ℂ) (h : InfinitePlace F → ℕ)
    (data : TTSelectedWhittaker E N σ α ξ s φ h L)
    (hg : ∀ w ∉ E, a w+d w = (α w:ℂ)+(α w:ℂ)⁻¹ ∧ a w*d w = 1)
    (ht : ∀ w ∈ E, ‖a w‖ ≤ 1 ∧ ‖d w‖ ≤ 1)
    (hz : Differentiable ℂ Z) (rz : harmonicFullRay a d Z) :
    omittedEulerLaw E (L (1/2)).re (Z (1/2)) ∧
    ‖L (1/2)‖ ≤ ‖Z (1/2)‖ * 4 ^ E.card ∧
    ‖Z (1/2)‖ ≤ ‖L (1/2)‖ *
      ∏ w ∈ E, ((1-(Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^(-(1/2:ℝ)))⁻¹)^2 := by
  have hr : ((L (1/2)).re : ℂ) = L (1/2) := by
    apply Complex.conj_eq_iff_re.mp
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
      mixed_ray_real E α data.2.2.1 L data.1 data.2.1 (1/2)
  have hc := harmonic_restore_euler E data.2.2.1 hg ht data.1 data.2.1 hz rz (1/2) (by norm_num)
  obtain ⟨hne,hu,hv⟩ := central_tempered_product E a d ht
  refine ⟨⟨a,d,ht,by rw [hr,hc]⟩,?_,?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (norm_nonneg (Z (1/2))))
    rw [← norm_mul,hc,mul_assoc,mul_inv_cancel₀ hne,mul_one]
  · rw [hc,norm_mul]
    exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)

end QuadraticTwists.Hilbert.Hecke
