import HilbertHarmonicDeterminantCharacter
import HilbertLocalTestLemma
import HilbertHarmonicSmoothIrreducible
import HilbertTTSmoothKirillov

noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
attribute [local instance] localMeas localBorel localProper hHaar

variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)

theorem harmonic_test_dense (A : MixedFamily w L) (σ : L.D.Ω)
    (irr : harmonicHilbertIrred L.D σ) :
    Dense {v : L.D.X σ | IsLocallyConstant (fun g => L.D.ρ σ g v)} := by
  let c := (A.label σ).1
  let U := A.family.levels c
  letI := A.family.finite c σ
  have hp : 0 < Module.finrank ℂ (invariantSpace L.D U σ) := by
    unfold U
    rw [A.family.dim]
    unfold c
    omega
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  have hn : (v : L.D.X σ) ≠ 0 := fun h => hv (Subtype.ext h)
  let M := Submodule.span ℂ (Set.range (fun g => L.D.ρ σ g v))
  have hM : M.topologicalClosure = ⊤ := harmonic_local_cyclic L.D σ irr v hn
  intro x
  have hx : x ∈ M.topologicalClosure := by rw [hM]; trivial
  refine closure_mono ?_ (show x ∈ closure (M : Set (L.D.X σ)) from hx)
  intro y hy
  change y ∈ Submodule.span ℂ _ at hy
  change IsLocallyConstant (fun g => L.D.ρ σ g y)
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨g,rfl⟩ := h
    exact harmonic_open_translate L.D σ U (A.family.opn c) v.prop g
  | zero => simp only [map_zero]; exact IsLocallyConstant.const 0
  | add a b _ _ ha hb =>
    simp only [map_add]
    exact ha.add hb
  | smul a b _ hb =>
    simp only [map_smul]
    exact hb.comp (fun z => a • z)

theorem harmonic_kirillov_distance (σ : L.D.Ω) (a b : L.D.X σ) :
    Integrable (fun x => ‖L.P.W σ a x - L.P.W σ b x‖ ^ 2) L.P.ν ∧
    (∫ x, ‖L.P.W σ a x - L.P.W σ b x‖ ^ 2 ∂L.P.ν) = ‖a-b‖ ^ 2 := by
  let G (u v : L.D.X σ) (x : K) := conj (L.P.W σ u x) * L.P.W σ v x
  have h (u v) : Integrable (G u v) L.P.ν := L.P.product σ u v
  have hh := ((h a a).sub (h a b)).sub ((h b a).sub (h b b))
  have he : (fun x => ‖L.P.W σ a x - L.P.W σ b x‖ ^ 2) =
      fun x => RCLike.re ((G a a - G a b - (G b a - G b b)) x) := by
    funext x
    simp only [Pi.sub_apply,G,← mul_sub,← sub_mul,← map_sub]
    rw [mul_comm,Complex.mul_conj,← Complex.normSq_eq_norm_sq]
    simp
  rw [he]
  refine ⟨hh.re, ?_⟩
  rw [integral_re hh,integral_sub' ((h a a).sub (h a b)) ((h b a).sub (h b b)),
    integral_sub' (h a a) (h a b), integral_sub' (h b a) (h b b)]
  unfold G
  rw [← L.P.iso,← L.P.iso,← L.P.iso,← L.P.iso,← inner_sub_right,← inner_sub_right,
    ← inner_sub_left, inner_self_eq_norm_sq_to_K]
  simp [sq]

theorem harmonic_kirillov_limit (σ : L.D.Ω) (a : ℕ → L.D.X σ) (b : L.D.X σ)
    (ha : Tendsto a atTop (𝓝 b)) :
    TendstoInMeasure L.P.ν (fun n => L.P.W σ (a n)) atTop (L.P.W σ b) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have he := (ENNReal.ofReal_pos.mpr (pow_pos hε 2)).ne'
  have ht : Tendsto (fun n => ENNReal.ofReal (‖a n - b‖ ^ 2)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((ha.sub (tendsto_const_nhds (x := b))).norm.pow 2)
  have hd := ENNReal.Tendsto.div_const ht (.inr he)
  rw [ENNReal.zero_div] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd (fun _ => bot_le) ?_
  intro n
  obtain ⟨hi,hi'⟩ := harmonic_kirillov_distance w L σ (a n) b
  dsimp
  rw [← hi',ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
  refine le_trans (measure_mono ?_) (meas_ge_le_lintegral_div
    hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal he ENNReal.ofReal_ne_top)
  exact fun _ hx => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le hx 2)


theorem harmonic_sign_lc {X : Type} [TopologicalSpace X] (f : X → ℂ) (hf : Continuous f)
    (sq : ∀ x, f x ^ 2 = 1) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  rcases sq_eq_one_iff.mp (sq x) with hx|hx
  · filter_upwards [(hf.continuousAt.eventually_ne
      (show f x ≠ -1 by rw [hx]; norm_num))] with y hy
    exact ((sq_eq_one_iff.mp (sq y)).resolve_right hy).trans hx.symm
  · filter_upwards [(hf.continuousAt.eventually_ne
      (show f x ≠ 1 by rw [hx]; norm_num))] with y hy
    exact ((sq_eq_one_iff.mp (sq y)).resolve_left hy).trans hx.symm

variable (χ : (fieldAt w)ˣ →* ℂ) (sq : ∀ x, χ x ^ 2 = 1)

include sq in
theorem harmonic_shell_character_lc (hc : Continuous χ) :
    IsLocallyConstant ((unitShell w).indicator (harmonicExtend χ : K → ℂ)) := by
  have hn (x : unitShell w) : (x : K) ≠ 0 :=
    norm_ne_zero_iff.mp ((show ‖(x : K)‖ = 1 from x.prop).trans_ne one_ne_zero)
  let u : unitShell w → Kˣ := fun x => Units.mk0 x.val (hn x)
  have hu : Continuous u := Units.continuous_iff.mpr
    ⟨continuous_subtype_val, continuous_subtype_val.inv₀ hn⟩
  have hl := (harmonic_sign_lc χ hc sq).comp_continuous hu
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases h : x ∈ unitShell w
  · let a : unitShell w := ⟨x,h⟩
    have ho := (tt_unit_open w).isOpenMap_subtype_val _ (hl.isOpen_fiber ((χ ∘ u) a))
    filter_upwards [ho.mem_nhds (show x ∈ _ from ⟨a,rfl,rfl⟩)] with y hy
    obtain ⟨b,hb,rfl⟩ := hy
    rw [Set.indicator_of_mem b.prop, Set.indicator_of_mem h]
    exact (harmonic_extend_eval χ (u b)).trans
      ((show χ (u b) = χ (u a) from hb).trans (harmonic_extend_eval χ (u a)).symm)
  · have hs : IsClosed (unitShell w) := isClosed_eq continuous_norm continuous_const
    filter_upwards [hs.isOpen_compl.mem_nhds h] with y hy
    rw [Set.indicator_of_not_mem hy, Set.indicator_of_not_mem h]

variable (twist : L.D.Ω → L.D.Ω) (V : ∀ σ, L.D.X σ ≃ₗᵢ[ℂ] L.D.X (twist σ))

include sq in
theorem harmonic_kirillov_twist
    (dense : ∀ σ, Dense {v : L.D.X σ | IsLocallyConstant (fun g => L.D.ρ σ g v)})
    (smooth : ∀ σ v, IsLocallyConstant (fun g => L.D.ρ σ g v) →
      ∀ᵐ y ∂L.P.ν, L.P.W (twist σ) (V σ v) y = harmonicExtend χ y * L.P.W σ v y)
    (σ : L.D.Ω) (v : L.D.X σ) :
    ∀ᵐ y ∂L.P.ν, L.P.W (twist σ) (V σ v) y = harmonicExtend χ y * L.P.W σ v y := by
  obtain ⟨a,hs,ht⟩ := mem_closure_iff_seq_limit.mp (dense σ v)
  have hm := harmonic_kirillov_limit w L σ a v ht
  have hu := harmonic_kirillov_limit w L (twist σ) (fun n => V σ (a n)) (V σ v)
    (((V σ).continuous.tendsto v).comp ht)
  apply tendstoInMeasure_ae_unique (hu.congr_left (fun n => smooth σ _ (hs n)))
  rw [tendstoInMeasure_iff_norm] at hm ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hm ε hε)
    (fun _ => bot_le) (fun n => measure_mono ?_)
  intro y hy
  have hh : ‖harmonicExtend χ y‖ ≤ 1 := by
    by_cases h : y = 0
    · simp [h]
    have he := harmonic_extend_eval χ (Units.mk0 y h)
    change harmonicExtend χ y = _ at he
    rw [he]
    rcases sq_eq_one_iff.mp (sq (Units.mk0 y h)) with e|e <;> simp [e]
  simp only [Set.mem_setOf_eq,← mul_sub,norm_mul] at hy
  exact hy.trans (mul_le_of_le_one_left (norm_nonneg _) hh)

/- §23, lines 5274–5286. TracePlace and MixedFamily carry the normalized Kirillov
isometry (Michel–Venkatesh (3.8)) and relative newform data (Schmidt Theorem
1.2.1(ii), §2.4 and Theorem 3.2.2). The conductor inequality is Booker–Lee–
Strömbergsson Lemma 1.4 (1.1). -/
include sq in
theorem harmonic_concrete_test (A : MixedFamily w L) (hτ : BallConductor w τ d)
    (unused : ∀ σ, (A.label σ).1 ≠ 0 → A.x σ = 0)
    (hc : Continuous χ)
    (irr : ∀ σ, harmonicHilbertIrred L.D σ)
    (smooth : ∀ σ v, IsLocallyConstant (fun g => L.D.ρ σ g v) →
      ∀ᵐ y ∂L.P.ν, L.P.W (twist σ) (V σ v) y = harmonicExtend χ y * L.P.W σ v y)
    (hv : ∀ σ g v, L.D.ρ (twist σ) (originalEquiv w L g) (V σ v) =
      harmonicLocalDet χ sq g • V σ (L.D.ρ σ (originalEquiv w L g) v))
    {r : ℕ} (inv : Function.Involutive twist)
    (bls : ∀ σ, (A.label (twist σ)).1 ≤ max (A.label σ).1 (2*r))
    (c : ℕ) (J : JointLabel → Prop) (fixed : ∀ p, J p → p.1.1 = c ∨ p.2.1 = c)
    {δ : ℝ} (hδ : 0 < δ) : localTestConclusion L.D A.label L.h twist r c J δ := by
  have hd := (harmonic_sign_lc _ (harmonic_local_cont_det χ sq hc)
    (harmonic_local_square χ sq)).comp_continuous (originalEquiv w L).symm.continuous
  refine local_test_bls w L.D L.ψ L.P L.h L.H A.label A.x A.family
    (place_normalized_character w L hτ) A.unram unused (harmonicExtend χ)
    (harmonic_shell_character_lc w χ sq hc) ?_ twist V
    (harmonic_kirillov_twist w L χ sq twist V (fun σ => harmonic_test_dense w L A σ (irr σ)) smooth) _ hd ?_ inv bls c J fixed hδ
  · intro y hy
    have h : y ≠ 0 := norm_ne_zero_iff.mp ((show ‖y‖ = 1 from hy).trans_ne one_ne_zero)
    have he := harmonic_extend_eval χ (Units.mk0 y h)
    change harmonicExtend χ y = _ at he
    rw [he]
    rcases sq_eq_one_iff.mp (sq (Units.mk0 y h)) with e|e <;> simp [e]
  · intro σ g v
    simpa using hv σ ((originalEquiv w L).symm g) v

end QuadraticTwists.Hilbert.Hecke
