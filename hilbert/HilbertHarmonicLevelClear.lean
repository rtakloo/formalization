import HilbertHarmonicLevelCRT
import HilbertTTPrincipalAction
import HilbertLevelIdeal

/-! §30, lines 7022–7025. Rational class number one at integral level
by clearing one finite affine coordinate at a time. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
local notation "P" => FinitePlace ℚ
local notation "q" => harmonicRatNorm
local notation "N" => (fun {K : Type} [Field K] (x : K) => localClass (axisUnit x))
local notation "D" => (fun {K : Type} [Field K] (y : Kˣ) => localClass (mellinUnit y))

theorem harmonic_clear_scale (w : P) (y : (fieldAt w)ˣ) :
    ∃ b : ℚˣ, ‖finiteEmbedding w b.val * y.val‖ = 1 ∧
      ∀ j : P, j ≠ w → ‖finiteEmbedding j b.val‖ = 1 := by
  have h : ∀ p : ℕ, p.Prime → ∀ x : fieldAt (harmonicRatPlace p), x ≠ 0 →
      ∃ n : ℤ, ‖x‖ = (p:ℝ)^(-n) := by
    intro p hp x hx
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨e,he⟩ := harmonic_completion (p:=p)
    refine ⟨(e x).valuation,?_⟩
    rw [← he,Padic.norm_eq_zpow_neg_valuation (by rw [← norm_ne_zero_iff,he]; exact norm_ne_zero_iff.mpr hx)]
  have hs := h (q w) (harmonic_rat_prime w)
  rw [harmonic_rat_inverse] at hs
  obtain ⟨n,hn⟩ := hs _ y.ne_zero
  have hp : 0 < (q w:ℝ) := by exact_mod_cast (harmonic_rat_prime w).pos
  let r : ℚˣ := Units.mk0 (q w:ℚ) (by exact_mod_cast (harmonic_rat_prime w).ne_zero)
  refine ⟨r^(-n),?_,?_⟩
  · change ‖finiteEmbedding w (r^(-n)).val * y.val‖ = 1
    rw [Units.val_zpow_eq_zpow_val,norm_mul,map_zpow₀,norm_zpow,hn]
    change ‖finiteEmbedding w (q w:ℚ)‖ ^ (-n) * _ = _
    rw [map_natCast,harmonic_local_generator,inv_zpow,inv_mul_cancel₀ (zpow_ne_zero _ hp.ne')]
  intro j hj
  have ne : q j ≠ q w := fun e => hj ((harmonic_rat_inverse j).symm.trans
    ((congrArg harmonicRatPlace e).trans (harmonic_rat_inverse w)))
  rw [Units.val_zpow_eq_zpow_val,map_zpow₀,norm_zpow]
  change ‖finiteEmbedding j (q w:ℚ)‖ ^ (-n) = _
  rw [map_natCast,harmonic_local_other j _ (harmonic_rat_prime w) ne,one_zpow]

theorem harmonic_clear_shift (w : P) (x : fieldAt w) :
    ∃ a : ℚ, ‖finiteEmbedding w a + x‖ ≤ 1 ∧
      ∀ j : P, j ≠ w → ‖finiteEmbedding j a‖ ≤ 1 := by
  have hp : 1 < (q w:ℝ) := by exact_mod_cast (harmonic_rat_prime w).one_lt
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ‖x‖ hp
  have hpos : 0 < (q w:ℝ)^m := pow_pos (zero_lt_one.trans hp) _
  have hn : (q w:fieldAt w)^m ≠ 0 := by
    rw [← norm_ne_zero_iff,norm_pow,harmonic_local_generator,inv_pow]
    exact (inv_pos.mpr hpos).ne'
  have h : ‖(q w:fieldAt w)^m * x‖ ≤ 1 := by
    rw [norm_mul,norm_pow,harmonic_local_generator,inv_pow,inv_mul_le_iff₀ hpos,mul_one]
    exact hm.le
  obtain ⟨a,ha⟩ := harmonic_crt_local w m _ h
  refine ⟨-(a:ℚ)/(q w:ℚ)^m,?_,?_⟩
  · rw [map_div₀,map_neg,map_pow,map_natCast,map_natCast,
        show -(a:fieldAt w)/(q w:fieldAt w)^m+x =
          -(a-(q w:fieldAt w)^m*x)/(q w:fieldAt w)^m by field_simp; ring,
        norm_div,norm_neg,norm_pow,harmonic_local_generator,inv_pow,
        div_le_iff₀ (inv_pos.mpr hpos),one_mul]
    exact ha a (Nat.ModEq.refl _)
  intro j hj
  have ne : q j ≠ q w := fun e => hj ((harmonic_rat_inverse j).symm.trans
    ((congrArg harmonicRatPlace e).trans (harmonic_rat_inverse w)))
  rw [map_div₀,map_neg,map_pow,map_natCast,map_natCast,norm_div,norm_neg,norm_pow,
    harmonic_local_other j _ (harmonic_rat_prime w) ne,one_pow,div_one]
  exact harmonic_crt_nat j a

theorem harmonic_clear_diag (w : P) (y : (fieldAt w)ˣ) (hy : ‖y.val‖ = 1) :
    D y ∈ unitAt w := by
  refine ⟨mellinUnit y,⟨?_,?_⟩,rfl⟩
  · change ∀ i j, ‖(!![y.val,0;0,1] : LocalMat (fieldAt w)) i j‖ ≤ 1
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hy]
  change ‖(!![y.val,0;0,1] : LocalMat (fieldAt w)).det‖ = 1
  simp [Matrix.det_fin_two,hy]

theorem harmonic_clear_one (w : P) (g : LocalPGL (fieldAt w)) :
    ∃ γ : LocalPGL ℚ, finiteDiagonal ℚ γ w * g ∈ unitAt w ∧
      ∀ j : P, j ≠ w → finiteDiagonal ℚ γ j ∈ unitAt j := by
  obtain ⟨_,k,hk,t,y,h,_⟩ := tt_principal_cell w g
  obtain ⟨b,hb,hb'⟩ := harmonic_clear_scale w y
  obtain ⟨a,ha,ha'⟩ := harmonic_clear_shift w (finiteEmbedding w b.val * t)
  let u := fun j : P => Units.map (finiteEmbedding j).toMonoidHom b
  have he (j : P) : finiteDiagonal ℚ (N a * D b) j =
      N (finiteEmbedding j a) * D (u j) := by
    rw [map_mul]
    change localClass (mapUnits₂ (finiteEmbedding j) (axisUnit a)) *
      localClass (mapUnits₂ (finiteEmbedding j) (mellinUnit b)) = _
    rw [axisUnit_map,mellinUnit_map]
  refine ⟨N a * D b,?_,?_⟩
  · rw [he]
    let H := integralPGL (fieldAt w)
    suffices h' : N (finiteEmbedding w a) * D (u w) * g * k ∈ H by
      simpa only [mul_inv_cancel_right] using H.mul_mem h' (H.inv_mem hk)
    rw [mul_assoc _ g k,h,tt_principal_mul]
    exact H.mul_mem (tt_spherical_unip w _ ha) (harmonic_clear_diag w _ hb)
  intro j hj
  rw [he]
  exact (integralPGL _).mul_mem (tt_spherical_unip j _ (ha' j hj))
    (harmonic_clear_diag j _ (hb' j hj))

theorem harmonic_clear_finite (a : FinitePGL ℚ) :
    ∃ γ : LocalPGL ℚ, ∀ w : P, (finiteDiagonal ℚ γ * a) w ∈ kOneImage w 0 := by
  simp_rw [kOneImage_zero]
  suffices h : ∀ s : Finset P, ∀ g : FinitePGL ℚ, (∀ w ∉ s, g w ∈ unitAt w) →
      ∃ γ : LocalPGL ℚ, ∀ w : P, (finiteDiagonal ℚ γ * g) w ∈ unitAt w by
    let t := Filter.eventually_cofinite.mp a.property
    exact h t.toFinset a (fun w hw => Classical.byContradiction fun h' => hw (t.mem_toFinset.mpr h'))
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g hg
    refine ⟨1,?_⟩
    rw [map_one,one_mul]
    exact fun w => hg w (by simp)
  | @insert w s _ ih =>
    intro g hg
    obtain ⟨δ,hδ,haway⟩ := harmonic_clear_one w (g w)
    have hs : ∀ j ∉ s, (finiteDiagonal ℚ δ * g) j ∈ unitAt j := by
      intro j hj
      by_cases e : j = w
      · subst j; exact hδ
      exact (integralPGL _).mul_mem (haway j e) (hg j (by simp [e,hj]))
    obtain ⟨γ,hγ⟩ := ih _ hs
    exact ⟨γ * δ,by rw [map_mul,mul_assoc]; exact hγ⟩

theorem harmonic_component_dense (B : Ideal (𝓞 ℚ)) (hB : B ≠ 0) :
    harmonicComponentDense B := by
  refine harmonic_crt_cover B ((Ideal.absNorm B).primeFactors.image harmonicRatPlace)
    ?_ harmonic_clear_finite
  intro w hw
  by_contra he
  have hd := (Associates.count_ne_zero_iff_dvd hB w.maximalIdeal.irreducible).mp he
  have hn : Ideal.absNorm B ≠ 0 := fun h => hB (Ideal.absNorm_eq_zero_iff.mp h)
  exact hw (mem_image.mpr ⟨q w,Nat.mem_primeFactors.mpr
    ⟨harmonic_rat_prime w,map_dvd Ideal.absNorm hd,hn⟩,harmonic_rat_inverse w⟩)

end QuadraticTwists.Hilbert.Hecke
