import HilbertHarmonicSphericalInsertion
import HilbertTTPrincipalAction

/-! §24, lines 5439–5440 and 5495–5503. Cartan reduction for a spherical
coefficient and occurrence on the given global Hilbert summand. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset ContinuousLinearMap
open scoped Classical InnerProductSpace
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "G" => LocalPGL K
local notation "D" => (fun y : Kˣ => localClass (mellinUnit y))
local notation "N" => (fun x : K => localClass (axisUnit x))
local notation "U" => unitAt w

/-- When the upper right entry dominates both diagonal entries, elementary
operations over the integers pivot on that entry. -/
theorem harmonic_cartan_pivot (t : K) (y : Kˣ) (ht : 1 < ‖t‖) (hy : ‖y.val‖ < ‖t‖) :
    ∃ l ∈ U, ∃ r ∈ U, ∃ z : Kˣ, l * (N t * D y) * r = D z := by
  have hn : t ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans ht)
  have hi : ‖1/t‖ ≤ 1 := by rw [norm_div,norm_one,div_le_one (zero_lt_one.trans ht)]; exact ht.le
  have hj : ‖y.val/t‖ ≤ 1 := by rw [norm_div,div_le_one (zero_lt_one.trans ht)]; exact hy.le
  simp only [one_div,norm_inv] at hi
  let l : InvertibleAt w := ⟨!![1,0;-(1/t),1],by simp [Matrix.det_fin_two]⟩
  let r : InvertibleAt w := ⟨!![0,1;1,-(y.val/t)],by simp [Matrix.det_fin_two]⟩
  let a := -(y.val/t)
  have ha : a ≠ 0 := neg_ne_zero.mpr (div_ne_zero y.ne_zero hn)
  let z := Units.mk0 (t/a) (div_ne_zero hn ha)
  refine ⟨localClass (detUnit l),⟨detUnit l,⟨?_,?_⟩,rfl⟩,
    localClass (detUnit r),⟨detUnit r,⟨?_,?_⟩,rfl⟩,z,?_⟩
  · change ∀ i j, ‖l.val i j‖ ≤ 1
    intro i j
    fin_cases i <;> fin_cases j <;> simp [l,hi,-norm_div]
  · change ‖l.val.det‖ = 1
    simp [l,Matrix.det_fin_two]
  · change ∀ i j, ‖r.val i j‖ ≤ 1
    intro i j
    fin_cases i <;> fin_cases j <;> simp [r,hj,-norm_div]
  · change ‖r.val.det‖ = 1
    simp [r,Matrix.det_fin_two]
  rw [← map_mul,← map_mul,← map_mul,local_class_iff]
  refine ⟨(Units.mk0 a ha)⁻¹,?_⟩
  change a⁻¹ • (l.val * ((!![1,t;0,1] : LocalMat K) * !![y.val,0;0,1]) * r.val) =
    !![t/a,0;0,1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [l,r,Matrix.mul_apply,Fin.sum_univ_two,div_eq_mul_inv,a,hn,y.ne_zero] <;>
    field_simp

theorem harmonic_cartan (g : G) :
    ∃ l ∈ U, ∃ r ∈ U, ∃ z : Kˣ, l * g * r = D z := by
  obtain ⟨k,hk,t,y,e⟩ := tt_spherical_reduce w g
  by_cases ht : ‖t‖ ≤ 1
  · refine ⟨(N t)⁻¹, (integralPGL K).inv_mem (tt_spherical_unip w t ht), k,hk,y,?_⟩
    rw [mul_assoc,e,inv_mul_cancel_left]
  by_cases hy : ‖t‖ ≤ ‖y.val‖
  · have hu := tt_spherical_unip w (t/y.val)
      (by rw [norm_div,div_le_one (norm_pos_iff.mpr y.ne_zero)]; exact hy)
    have he := tt_fourier_local y (t/y.val)
    rw [mul_div_cancel₀ _ y.ne_zero] at he
    refine ⟨1,(integralPGL K).one_mem,k*(N (t/y.val))⁻¹,(integralPGL K).mul_mem hk ((integralPGL K).inv_mem hu),y,?_⟩
    rw [one_mul,← mul_assoc,e,he,mul_inv_cancel_right]
  obtain ⟨l,hl,r,hr,z,hz⟩ := harmonic_cartan_pivot w t y (lt_of_not_ge ht) (lt_of_not_ge hy)
  exact ⟨l,hl,k*r,(integralPGL K).mul_mem hk hr,z,by rw [← mul_assoc,mul_assoc l g,e,hz]⟩

open Multiplicative IsLocalRing NumberField.RingOfIntegers.HeightOneSpectrum
local notation "O" => w.maximalIdeal.adicCompletionIntegers F
local notation "κ" => (O ⧸ maximalIdeal O)
local notation "π₀" => Ideal.Quotient.mk (maximalIdeal O)
local notation "v₀" => (Valued.v : Valuation K ℤₘ₀)

theorem harmonic_cartan_even (f : G → ℂ)
    (left : ∀ g k, k ∈ U → f (k*g) = f g) (right : ∀ g k, k ∈ U → f (g*k) = f g)
    (y : Kˣ) : f (D y⁻¹) = f (D y) := by
  let a : InvertibleAt w := ⟨!![0,1;1,0],by simp [Matrix.det_fin_two]⟩
  let k := localClass (detUnit a)
  have hk : k ∈ U := by
    refine ⟨detUnit a,⟨?_,?_⟩,rfl⟩
    · change ∀ i j, ‖a.val i j‖ ≤ 1
      intro i j
      fin_cases i <;> fin_cases j <;> simp [a]
    · change ‖a.val.det‖ = 1
      simp [a,Matrix.det_fin_two]
  have e : k * D y * k = D y⁻¹ := by
    unfold k
    rw [← map_mul,← map_mul,local_class_iff]
    refine ⟨y⁻¹,?_⟩
    change ((y⁻¹ : Kˣ) : K) • (a.val * !![y.val,0;0,1] * a.val) = !![((y⁻¹ : Kˣ) : K),0;0,1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a,Matrix.mul_apply,Fin.sum_univ_two,y.ne_zero]
  rw [← e,right _ _ hk,left _ _ hk]

theorem harmonic_cartan_unique [Fintype κ] (p : Kˣ) (hp : p ∈ ttLayer v₀ 1)
    (lift : κ → O) (f : G → ℂ)
    (left : ∀ g k, k ∈ U → f (k*g) = f g) (right : ∀ g k, k ∈ U → f (g*k) = f g)
    (one : f 1 = 0) (c : ℂ)
    (step : ∀ g, f (g * D p⁻¹) + ∑ b : κ, f (g * (N (lift b : K) * D p)) = c * f g) :
    ∀ g, f g = 0 := by
  have pos : 0 < (Fintype.card κ : ℂ).re := by simp [Fintype.card_pos]
  have recu (n : ℕ) :
      f (D (p^n * p⁻¹)) + (Fintype.card κ : ℂ) * f (D (p^(n+1))) = c * f (D (p^n)) := by
    have small : ‖((p^n : Kˣ) : K)‖ ≤ 1 := by
      rw [completion_le w.maximalIdeal]
      simpa only [zpow_natCast] using (show v₀ ((p^(n:ℤ):Kˣ) : K) ≤ 1 from
        (show v₀ ((p^(n:ℤ):Kˣ) : K) = ttVal n from tt_spherical_power w p hp n).le.trans
          ((ttVal_le _).mpr (by omega)))
    have h (b : κ) : f (D (p^n) * (N (lift b : K) * D p)) = f (D (p^(n+1))) := by
      have hb := (completion_le w.maximalIdeal (lift b : K)).mpr (lift b).property
      rw [← mul_assoc,← tt_fourier_local,mul_assoc,tt_spherical_mul,← pow_succ]
      exact left _ _ (tt_spherical_unip w _ (by rw [norm_mul]; exact mul_le_one₀ small (norm_nonneg _) hb))
    simpa only [h,sum_const,card_univ,nsmul_eq_mul,tt_spherical_mul] using step (D (p^n))
  have all (n : ℕ) : f (D (p^n)) = 0 := by
    induction n using Nat.twoStepInduction with
    | zero => simp [mixed_mellin_one,one]
    | one =>
      have e := recu 0
      simp only [pow_zero,one_mul,Nat.zero_add,pow_one,harmonic_cartan_even w f left right,
        mixed_mellin_one,map_one,one,mul_zero] at e
      rw [pow_one]
      apply (mul_eq_zero.mp (show (1 + (Fintype.card κ : ℂ)) * f (D p) = 0 by
        rw [add_mul,one_mul,e])).resolve_left
      intro hz
      have hr := congrArg Complex.re hz
      simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at hr
      linarith
    | more n hn hm =>
      have e := recu (n+1)
      rw [pow_succ p n,mul_inv_cancel_right,hn,zero_add,← pow_succ,hm,mul_zero] at e
      exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
  intro g
  obtain ⟨l,hl,r,hr,z,hz⟩ := harmonic_cartan w g
  obtain ⟨i,hi⟩ := tt_layer_cover v₀ z
  have e : f (D z) = f (D (p^i)) :=
    mixed_shift_same w f right i z _ hi (tt_spherical_power w p hp i)
  rw [← left g _ hl,← right _ _ hr,hz,e]
  cases i with
  | ofNat n => simpa using all n
  | negSucc n =>
    rw [Int.negSucc_eq,zpow_neg,harmonic_cartan_even w f left right]
    simpa using all (n+1)


attribute [local instance] localMeas localBorel localProper projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
local notation "C" => sphericalSet w 1

theorem harmonic_cartan_step {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] (ρ : G → X ≃ₗᵢ[ℂ] X) (rep : ∀ a b x, ρ (a*b) x = ρ a (ρ b x))
    (u : X) (fix : ∀ k ∈ U, ρ k u = u) (c : ℂ)
    (eigen : (∫ y in C, ρ (pglAtHomeo w y) u ∂sphericalHaar w) = c • u)
    [Fintype κ] (p : Kˣ) (hp : p ∈ ttLayer v₀ 1) (lift : κ → O) (hl : ∀ y, π₀ (lift y) = y) :
    let f := fun g => ⟪u,ρ g u⟫_ℂ
    (∀ g k, k ∈ U → f (k*g) = f g) ∧ (∀ g k, k ∈ U → f (g*k) = f g) ∧
    f 1 = (‖u‖:ℂ)^2 ∧
    ∀ g, f (g * D p⁻¹) + ∑ b : κ, f (g * (N (lift b : K) * D p)) = c * f g := by
  intro f
  have right (g k) (hk : k ∈ U) : ρ (g*k) u = ρ g u := by rw [rep,fix k hk]
  refine ⟨?_,fun g k hk => congrArg (fun t => ⟪u,t⟫_ℂ) (right g k hk),?_,?_⟩
  · intro g k hk
    simpa only [f,rep,fix k hk] using (ρ k).inner_map_map u (ρ g u)
  · simp only [f,fix 1 (integralPGL K).one_mem,inner_self_eq_norm_sq_to_K]
    rfl
  rw [sphericalHaar,(pglAtHomeo w).symm.measurableEmbedding.setIntegral_map] at eigen
  simp only [Homeomorph.apply_symm_apply] at eigen
  rw [tt_principal_sum w p hp lift hl _ right] at eigen
  intro g
  have e := congrArg (fun z => ⟪u,ρ g z⟫_ℂ) eigen
  simpa only [f,rep,map_add,map_sum,map_smul,inner_add_right,inner_sum,inner_smul_right] using e


theorem harmonic_cartan_match {X Y : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (ρ : G → X ≃ₗᵢ[ℂ] X) (σ : G → Y ≃ₗᵢ[ℂ] Y)
    (rep : ∀ a b x, ρ (a*b) x = ρ a (ρ b x)) (act : ∀ a b y, σ (a*b) y = σ a (σ b y))
    (u : X) (v : Y) (norm : ‖u‖ = ‖v‖) (fix : ∀ k ∈ U, ρ k u = u)
    (fix' : ∀ k ∈ U, σ k v = v) (c : ℂ)
    (eigen : (∫ y in C, ρ (pglAtHomeo w y) u ∂sphericalHaar w) = c • u)
    (eigen' : (∫ y in C, σ (pglAtHomeo w y) v ∂sphericalHaar w) = c • v) :
    ∀ g, ⟪u,ρ g u⟫_ℂ = ⟪v,σ g v⟫_ℂ := by
  haveI : Finite κ := Nat.finite_of_card_ne_zero (by
    rw [completion_card]
    exact (zero_lt_one.trans (one_lt_absNorm w.maximalIdeal)).ne')
  letI := Fintype.ofFinite κ
  choose lift hl using (show Function.Surjective π₀ from Ideal.Quotient.mk_surjective)
  obtain ⟨a,ha⟩ := completion_generator w.maximalIdeal
  let p := Units.mk0 (a:K) ((Valuation.ne_zero_iff _).mp (ha.trans_ne WithZero.coe_ne_zero))
  have hp : p ∈ ttLayer v₀ 1 := ha
  obtain ⟨l,r,e,s⟩ := harmonic_cartan_step w ρ rep u fix c eigen p hp lift hl
  obtain ⟨l',r',e',s'⟩ := harmonic_cartan_step w σ act v fix' c eigen' p hp lift hl
  let f := fun g => ⟪u,ρ g u⟫_ℂ - ⟪v,σ g v⟫_ℂ
  intro g
  apply sub_eq_zero.mp
  refine harmonic_cartan_unique w p hp lift f (fun b k h => congrArg₂ (· - ·) (l b k h) (l' b k h))
    (fun b k h => congrArg₂ (· - ·) (r b k h) (r' b k h)) ?_ c ?_ g
  · simp only [f,e,e',norm,sub_self]
  intro b
  simp only [f,sum_sub_distrib,mul_sub,← s b,← s' b]
  ring


attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right
  trace_product_haar
variable [Countable F] [IsTotallyReal F]
variable (η : InfinitePlace F → Measure RealPGL) [∀ v, (η v).IsHaarMeasure]
local notation "H₀" => Lp ℂ 2 (traceVolume (finitePGLHaar F) η)
local notation "R" => traceRight (finitePGLHaar F) η
local notation "J" => (fun g => ((ttFiniteInsert w g,1) : TraceGroup F))
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

/-- One spherical vector with the specified degree-one action yields an
occurrence of the precise local model. Neither irreducibility nor any
higher Hecke law is assumed. -/
theorem harmonic_cartan_slice
    (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (M : MixedFamily w L) (σ : L.D.Ω) (hs : (M.label σ).1 = 0)
    (v : H₀) (fix : v ∈ harmonicUnitSpace w η)
    (eigen : (∫ y in C, R (J (pglAtHomeo w y)) v ∂sphericalHaar w) =
      (((q:ℂ)+1)*(M.x σ:ℂ)) • v) :
    ∃ b : L.D.X σ →L[ℂ] H₀,
      (∀ m z, b (L.D.ρ σ (L.H.e (projAt w m)) z) = R (harmonicInsert w m) (b z)) ∧
      ∃ u ∈ invariantSpace L.D (M.family.levels 0) σ, b u = v := by
  let V := invariantSpace L.D (M.family.levels 0) σ
  letI := M.family.finite 0 σ
  have dim : Module.finrank ℂ V = 1-(M.label σ).1 := M.family.dim 0 σ
  obtain ⟨a,ha⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ V by rw [dim,hs]; decide)
  have hn := norm_pos_iff.mpr (show a.val ≠ 0 from fun e => ha (Subtype.ext e))
  let u := ((‖v‖ / ‖a.val‖ : ℝ):ℂ) • a.val
  have hu : u ∈ V := V.smul_mem _ a.property
  have norm : ‖u‖ = ‖v‖ := by
    unfold u
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ hn.ne']
  let S : G → L.D.X σ ≃ₗᵢ[ℂ] L.D.X σ := fun g =>
    { toLinearEquiv := (L.D.ρ σ (originalEquiv w L g)).toLinearEquiv
      norm_map' := L.D.norm σ (originalEquiv w L g) }
  have rep (g h : G) (z : L.D.X σ) : S (g*h) z = S g (S h z) := by
    change L.D.ρ σ (originalEquiv w L (g*h)) z = _
    rw [map_mul,L.D.rep]
    rfl
  have act (g h : G) (z : H₀) : R (J (g*h)) z = R (J g) (R (J h) z) := by
    rw [← traceRight_mul]
    apply congrArg (fun b => R b z)
    refine Prod.ext (Subtype.ext (funext fun j => ?_)) (one_mul _).symm
    change ttFiniteInsert w (g*h) j = ttFiniteInsert w g j * ttFiniteInsert w h j
    by_cases e : j = w
    · subst j; simp only [tt_finsert_same]
    simp only [tt_finsert_other _ _ e,one_mul]
  have ev (y : ProjectiveAt w) : S (pglAtHomeo w y) u = L.D.ρ σ (L.H.e y) u := by
    change L.D.ρ σ (L.H.e ((pglAtHomeo w).symm (pglAtHomeo w y))) u = _
    rw [Homeomorph.symm_apply_apply]
  have localfix (k : G) (hk : k ∈ U) : S k u = u := by
    rw [← level_zero_unit,Set.mem_preimage] at hk
    obtain ⟨m,hm,he⟩ := hk
    rw [← (pglAtHomeo w).apply_symm_apply k,ev,← he]
    exact hu _ ((M.family.member 0 _).mpr ⟨m,hm,rfl⟩)
  have e := harmonic_cartan_match w S (fun g => R (J g)) rep act u v norm localfix fix
    (((q:ℂ)+1)*(M.x σ:ℂ)) (by simp_rw [ev]; exact tt_mixed_local w L M σ (mixed_trace_exact w) u hu)
    eigen
  obtain ⟨b,hb,h⟩ := tt_mixed_slice_coeff w L η σ u v (fun m => by
    rw [← ev]; exact e (pglAtHomeo w (projAt w m)))
  exact ⟨b,hb,u,hu,h⟩


/-- The scalar parameter of the unramified model determines both the
occurrence required for density and the degree-one action throughout
the spherical part of the irreducible summand. -/
theorem harmonic_cartan_occurrence
    (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (M : MixedFamily w L) (σ : L.D.Ω) (hs : (M.label σ).1 = 0)
    (Q : Submodule ℂ H₀) (v : H₀) (hv : v ∈ Q) (ne : v ≠ 0)
    (fix : v ∈ harmonicUnitSpace w η)
    (eigen : (∫ y in C, R (J (pglAtHomeo w y)) v ∂sphericalHaar w) =
      (((q:ℂ)+1)*(M.x σ:ℂ)) • v) :
    harmonicMixedOccurrence w η Q ∧
    (IsClosed (Q : Set H₀) → (∀ g, ∀ z ∈ Q, R g z ∈ Q) →
      (∀ W : Submodule ℂ H₀, W ≤ Q → W ≠ ⊥ → IsClosed (W : Set H₀) →
        (∀ g, ∀ z ∈ W, R g z ∈ W) → W = Q) →
      ∀ z ∈ Q, z ∈ harmonicUnitSpace w η →
        (∫ y in C, R (J (pglAtHomeo w y)) z ∂sphericalHaar w) =
          (((q:ℂ)+1)*(M.x σ:ℂ)) • z) := by
  obtain ⟨b,hb,u,_,rfl⟩ := harmonic_cartan_slice w η L M σ hs v fix eigen
  refine ⟨⟨L,M,σ,b,hb,u,hv,ne⟩,?_⟩
  intro hq iq irr z hz fz
  exact tt_mixed_summand w L M η (mixed_trace_exact w) σ Q hq iq irr b hb u hv ne z hz fz

end QuadraticTwists.Hilbert.Hecke
