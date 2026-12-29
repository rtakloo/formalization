import HilbertHarmonicAxisHalfPlane
import HilbertHarmonicAxisNormalize
import HilbertHarmonicRationalIndex

/-! §30, lines 7036–7046. Identify the standard completion of the
classical twist using only real arguments of its Dirichlet series.
A nonzero evaluation on the chosen component allows us to cancel
the unnormalized first Fourier coefficient in the functional equation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

theorem harmonic_standard_cancel {W V : Type} [Fintype V] {Δ : ℝ} {q : W → ℕ}
    {k : V → ℕ} {b : W → LocalLabel} {L H : ℂ → ℂ} {A : ℂ}
    (h : harmonicStandardFE Δ q k b H) (ha : A ≠ 0)
    (eq : H = fun z => A * L z) : harmonicStandardFE Δ q k b L := by
  subst H
  intro z hz
  apply mul_left_cancel₀ ha
  simpa only [mul_left_comm A, mul_assoc] using h z hz

/-- Away from the twisting modulus allow either the ordinary T law or
the U law of a level prime. At primes of the twisting modulus use only
the zero U law, even if the level is also divisible by that prime. -/
theorem harmonic_pattern_coeff {f : ℂ → ℂ} {d r : ℕ}
    {χ : DirichletCharacter ℂ d} {c eig : ℕ → ℂ}
    (per : Function.Periodic f 1) (hol : DifferentiableOn ℂ f {z | 0 < z.im})
    (hz : ZeroAtFilter (Filter.comap Complex.im Filter.atTop) f)
    (hχ : χ.IsQuadratic) (hc : c 1 = 1)
    (good : ∀ p : ℕ, p.Prime → ¬ p ∣ d →
      (harmonicClassicalT (2*r-1) p c (eig p) ∧
       harmonicTranslateLaw f p ((p:ℂ)^(2*r-1)) (χ p * eig p)) ∨
      ((∀ m : ℕ, 0 < m → c (p*m) = eig p * c m) ∧
       harmonicTranslateLaw f p 0 (χ p * eig p)))
    (bad : ∀ p : ℕ, p.Prime → p ∣ d → harmonicTranslateLaw f p 0 0)
    (n : ℕ) (hn : 0 < n) :
    harmonicAxisPositive f n = harmonicQCoefficient f 0 * χ n * c n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 1
    · simp [h, harmonicAxisPositive, hc]
    obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd h
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn
    have lt : m < p*m := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm
    by_cases hd : p ∣ d
    · have hzero : χ p = 0 := χ.map_nonunit
        (fun hu => (ZMod.isUnit_prime_iff_not_dvd hp).mp hu hd)
      rw [harmonic_translate_U_zero f per hol hz p hp.pos (bad p hp hd) m hm]
      simp [Nat.cast_mul, map_mul, hzero]
    rcases good p hp hd with ⟨ht,hl⟩ | ⟨hu,hl⟩
    · have ta := harmonic_translate_T f per hol hz p hp.pos _ _ hl m hm
      have tb := harmonic_classical_twist_T hχ hp hd ht (harmonicQCoefficient f 0) m hm
      rw [ih m lt hm] at ta
      by_cases hm' : p ∣ m
      · rw [if_pos hm', ih _ (lt_of_le_of_lt (Nat.div_le_self m p) lt)
          (Nat.div_pos (Nat.le_of_dvd hm hm') hp.pos)] at ta
        rw [if_pos hm'] at tb
        exact add_right_cancel (ta.trans tb.symm)
      · rw [if_neg hm', add_zero] at ta tb
        exact ta.trans tb.symm
    · have ta := harmonic_translate_equation f per hol hz p hp.pos _ _ hl m hm
      rw [zero_mul, add_zero, ih m lt hm] at ta
      rw [ta, hu m hm, Nat.cast_mul, map_mul]
      ring

theorem harmonic_axis_twist_ray {f L H : ℂ → ℂ} {F : ℝ → ℂ}
    {d r : ℕ} {χ : DirichletCharacter ℂ d} {c eig : ℕ → ℂ}
    (per : Function.Periodic f 1) (hol : DifferentiableOn ℂ f {z | 0 < z.im})
    (hz : ZeroAtFilter (Filter.comap Complex.im Filter.atTop) f)
    (ev : ∃ z : ℂ, 0 < z.im ∧ f z ≠ 0)
    (hχ : χ.IsQuadratic) (hc : c 1 = 1)
    (good : ∀ p : ℕ, p.Prime → ¬ p ∣ d →
      (harmonicClassicalT (2*r-1) p c (eig p) ∧
       harmonicTranslateLaw f p ((p:ℂ)^(2*r-1)) (χ p * eig p)) ∨
      ((∀ m : ℕ, 0 < m → c (p*m) = eig p * c m) ∧
       harmonicTranslateLaw f p 0 (χ p * eig p)))
    (bad : ∀ p : ℕ, p.Prime → p ∣ d → harmonicTranslateLaw f p 0 0)
    (data : harmonicAxisData F r H)
    (series : ∀ z : ℂ, 5/2 < z.re → HasSum
      (fun i : ℕ => harmonicQCoefficient f i / (↑((i:ℝ)+1):ℂ)^(z+((r:ℂ)-1/2))) (H z))
    (hL : Differentiable ℂ L) (B : ℝ)
    (ray : ∀ x : ℝ, B < x → HasSum
      (fun i : ℕ => χ (↑(i+1:ℕ)) * c (i+1) / (↑((i:ℝ)+1):ℂ)^(x:ℂ)) (L x)) :
    harmonicQCoefficient f 0 ≠ 0 ∧
      H = fun z => harmonicQCoefficient f 0 * L (z+((r:ℂ)-1/2)) := by
  have coeff := harmonic_pattern_coeff per hol hz hχ hc good bad
  constructor
  · intro h
    have hall (m : ℕ) (hm : 0 < m) : harmonicAxisPositive f m = 0 := by
      rw [coeff m hm, h, zero_mul, zero_mul]
    have hzero (m : ℕ) : harmonicTaylor f m = 0 := by
      cases m with
      | zero => simp [harmonicTaylor,Function.Periodic.cuspFunction_zero_of_zero_at_inf one_pos hz]
      | succ i => exact (harmonic_taylor_positive f (Nat.succ_pos i)).trans (hall _ (Nat.succ_pos i))
    obtain ⟨z,hz',hne⟩ := ev
    have hs := harmonic_taylor_expansion f per hol hz z hz'
    simp only [hzero,zero_mul] at hs
    exact hne (hs.unique hasSum_zero)
  refine harmonic_axis_real_unique data _ series _ (G':=fun z => L (z+((r:ℂ)-1/2)))
    (hL.comp (differentiable_id.add_const _)) (B+1) ?_
  intro x hx
  have ht : B < x + ((r:ℝ)-1/2) := by linarith [Nat.cast_nonneg (α:=ℝ) r]
  have h := (ray _ ht).mul_left (harmonicQCoefficient f 0)
  push_cast at h
  convert h using 1
  funext i
  have hi := coeff (i+1) (Nat.succ_pos i)
  simp only [harmonicAxisPositive, Nat.add_sub_cancel] at hi
  simp [hi, mul_div_assoc, mul_assoc]
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  finitePGLHaar_isHaar
local notation "P" => FinitePlace ℚ
local notation "G" => TraceGroup ℚ
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))

variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "Q" => TraceQuotient ℚ

variable {τ : ∀ v : P, fieldAt v → ℂ} {d : P → ℕ}
    (M : ∀ v, TracePlace v (τ v) (d v)) (J : ∀ v, MixedFamily v (M v))
    (σ : ∀ v, (M v).D.Ω) (E : Finset P)
local notation "u₀" => (fun v : E => harmonicAxisNew M J σ v)
variable (Φ : TraceQuotient ℚ → MultilinearMap ℂ (fun v : E => (M v).D.X (σ v)) ℂ)
theorem harmonic_axis_pattern
    (outside : ∀ g : G, ∀ y ∈ omittedUnits E, Φ (q (g*(y,1))) u₀ = Φ (q g) u₀)
    (act : ∀ (g : G) (v : E) (m : InvertibleAt v.val),
      Φ (q (g * harmonicInsert v.val m)) u₀ =
      Φ (q g) (Function.update (β := fun v : E => (M v).D.X (σ v)) u₀ v
        ((M v).D.ρ (σ v) ((M v).H.e (projAt v.val m))
        (harmonicAxisNew M J σ v))))
    (n : ℕ)
    (unram : ∀ v ∉ E, ((J v).label (σ v)).1 = 0)
    (N : Ideal (𝓞 ℚ)) (hn : N ≠ 0)
    (v : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) N)
    (hc : Continuous (fun y => Φ y u₀))
    (rep : ⇑v.val =ᵐ[traceVolume (finitePGLHaar ℚ) ν] fun y => Φ y u₀)
    (ev : ∃ z : ℂ, 0 < z.im ∧ Φ (q (harmonicRealLift (z-Complex.I))) u₀ ≠ 0)
    {d' : ℕ} {χ : DirichletCharacter ℂ d'} {c eig : ℕ → ℂ}
    (hχ : χ.IsQuadratic) (h1 : c 1 = 1)
    (good : ∀ p : ℕ, p.Prime → ¬ p ∣ d' →
      (harmonicClassicalT (2*(n+1)-1) p c (eig p) ∧
      harmonicTranslateLaw (harmonicUpperAxis n (fun y => Φ y u₀)) p
        ((p:ℂ)^(2*(n+1)-1)) (χ p * eig p)) ∨
      ((∀ m : ℕ, 0 < m → c (p*m) = eig p * c m) ∧
       harmonicTranslateLaw (harmonicUpperAxis n (fun y => Φ y u₀)) p 0 (χ p * eig p)))
    (bad : ∀ p : ℕ, p.Prime → p ∣ d' →
      harmonicTranslateLaw (harmonicUpperAxis n (fun y => Φ y u₀)) p 0 0)
    {L : ℂ → ℂ} (hL : Differentiable ℂ L) (B : ℝ)
    (ray : ∀ x : ℝ, B < x → HasSum
      (fun i : ℕ => χ (↑(i+1:ℕ)) * c (i+1) / (↑((i:ℝ)+1):ℂ)^(x:ℂ)) (L x)) :
    let k := fun _ : Unit => 2*(n+1)
    let b := fun w => (J w).label (σ w)
    harmonicStandardFE 1 harmonicRatNorm k b (fun z => L (z+((↑(n+1:ℕ):ℂ)-1/2))) ∧
    (harmonicStandardRoot k b = -1 → L (n+1:ℕ) = 0) := by
  intro k b
  let w : harmonicFiniteSmooth ν (fun _ => 2*n+1) :=
    ⟨v.val,harmonic_level_incl ν (fun _ => 2*n+1) N hn v.property⟩
  have he : ⇑(harmonicRealization ν (fun _ => 2*n+1) w) = (fun y => Φ y u₀) :=
    Measure.eq_of_ae_eq ((harmonic_realization_ae ν (fun _ => 2*n+1) w).symm.trans rep)
      (harmonicRealization ν (fun _ => 2*n+1) w).continuous hc
  have per := harmonic_axis_period n _ N
    ((harmonic_realization_level ν (fun _ => 2*n+1) N w).mp v.property)
  have hol := harmonic_upper_hol n _ (harmonic_realization_point ν (fun _ => 2*n+1) w)
  have hz := harmonic_strip_zero _ per (harmonic_upper_strip ν n w)
  rw [he] at per hol hz
  obtain ⟨z,hz',hne⟩ := ev
  have h := harmonic_axis_half_plane ν M J σ E Φ outside act n unram N hn v hc rep
  obtain ⟨ha,eq⟩ := harmonic_axis_twist_ray per hol hz
    ⟨z,hz',harmonic_upper_eval_ne n (fun y => Φ y u₀) z hz' hne⟩
    hχ h1 good bad h.1 (fun s hs => (h.2.2 s hs).2) hL B ray
  have fe := harmonic_standard_cancel ((harmonic_rat_fe n b _).mp h.2.1) ha eq
  refine ⟨fe,fun neg => ?_⟩
  have pos : 0 < harmonicStandardConductor 1 harmonicRatNorm b := by
    unfold harmonicStandardConductor
    rw [tprod_eq_prod (s:=E) (fun u hu => by dsimp [b]; rw [unram u hu,pow_zero])]
    exact mul_pos (by norm_num) (Finset.prod_pos fun u _ =>
      pow_pos (by exact_mod_cast (harmonic_rat_prime u).pos) _)
  have van := central_sign_vanishing k (fun _ => by dsimp [k]; omega) _ pos
    (fun s => L (s+((↑(n+1:ℕ):ℂ)-1/2))) _ neg fe
  dsimp only at van
  rw [show (1:ℂ)/2 + ((↑(n+1:ℕ):ℂ)-1/2) = (↑(n+1:ℕ):ℂ) by ring] at van
  exact van

end QuadraticTwists.Hilbert.Hecke
