import HilbertTTQuarterDivisorBoxes
import HilbertMollifierQuarterError
import HilbertWWDivision
import HilbertMixedPrimeSet

/-! §27, v1 lines 5990–6033, 6150–6217 and 6459–6463.
Sum both discarded errors over the fixed ideal representatives and
dyadic scales. The phase in each block was chosen before truncation.
The prime indexing cutoff X is removed by proving equality with the
unrestricted product at each regular orbit before summing. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation Boxes Real MeasureTheory FractionalIdeal
open scoped Classical nonZeroDivisors ENNReal
attribute [local instance] localMeas localBorel localProper
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 150000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "R₀" => Ideal (𝓞 F)
local notation "D₀" => (Ideal (𝓞 F))⁰

theorem tt_quarter_discarded {ι : Type} (H : Finset ι) (M N : ι → ℝ)
    (hm : ∀ c ∈ H, 0 < M c) (hn : ∀ c ∈ H, 0 < N c)
    {K η : ℝ} (hk : 1 ≤ K) (he : 0 < η) (n : ℕ) :
    (∑ _i ∈ range (n+1), ∑ c ∈ H, (M c/K + N c*K^(-(1:ℝ)))) ≤
      ((∑ c ∈ H, (M c+N c))*(2+(2:ℝ)^((1:ℝ)/2))) *
        (K^(-(1:ℝ)/3+η)*((2:ℝ)^n)^((1:ℝ)/2)) := by
  let P := ∑ c ∈ H, (M c+N c)
  have hp : 0 ≤ P := sum_nonneg fun c hc => (add_pos (hm c hc) (hn c hc)).le
  have hk0 := zero_lt_one.trans_le hk
  calc
    _ ≤ ∑ i ∈ range (n+1), (P*K^(-(1:ℝ)/3+η))*((2:ℝ)^i)^((1:ℝ)/2) := by
      refine sum_le_sum fun i _ => le_trans ?_ (le_mul_of_one_le_right
        (by positivity) (Real.one_le_rpow (one_le_pow₀ one_le_two) (by norm_num)))
      unfold P
      rw [sum_mul]
      refine sum_le_sum fun c hc => ?_
      rw [div_eq_mul_inv,← Real.rpow_neg_one K,← add_mul]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk (by linarith))
        (add_pos (hm c hc) (hn c hc)).le
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (tt_dyadic_sqrt_sum n)
        (by positivity : 0 ≤ P*K^(-(1:ℝ)/3+η))).trans_eq ?_
      unfold P
      ring

variable (E : Finset (FinitePlace F)) (S : Set (Ideal (𝓞 F))) (μ : Measure ℝˣ)
    (f : LocalTests F) (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ)
    [∀ w, (ν w).IsHaarMeasure] (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    [μ.IsHaarMeasure] (hm : μ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hf : ∀ w : E, IsLocallyConstant (f.test w.val))
    (hS : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∈ S ↔ w ∈ E)

def ttClassTotal (C : D₀ → R₀) (c : R₀) (T X : ℝ) (h : V → ℕ) : ℂ :=
  ∑' m : {m : D₀ // ttInBlock C c E T X m},
    Complex.ofReal (‖ttRegularE E S μ f ν X h m.val‖ / Real.sqrt (Ideal.absNorm m.val.val:ℝ))

include mass hm hf hS in
theorem tt_quarter_regular_classes {η : ℝ} (he : 0 < η) :
    ∃ (H : Finset R₀) (C : D₀ → R₀) (D : ℝ), (∀ m, C m ∈ H) ∧ 0 ≤ D ∧
    ∀ (h : V → ℕ) (X : ℝ) (n : ℕ), let K := ∏ v, 2*(h v:ℝ)
    (∀ v, 2 ≤ h v) → (2:ℝ)^n ≤ K^(2/3:ℝ) →
    (∑ i ∈ range (n+1), ∑ c ∈ H, ‖(ttClassTotal E S μ f ν C c (2^i) X h : ℂ)‖) ≤
      D*(K^(-(1:ℝ)/3+η)*((2:ℝ)^n)^((1:ℝ)/2)) := by
  obtain ⟨H,B,C,α,L,hB,hL,hH,hC,hg,hdata⟩ := tt_orbit_truncation E S μ f ν mass hm hS
  choose! M hM hnext using hdata
  choose! N hN htr using fun c hc => hnext c hc 1
  obtain ⟨P,hP,hret⟩ := tt_quarter_strata_boxes S L hL H hH μ hm E f
    (fun w => ν w.val) hf (fun w => mass w.val) hB he
  have hsum : 0 ≤ ∑ c ∈ H, (M c+N c) :=
    sum_nonneg fun c hc => (add_pos (hM c hc) (hN c hc)).le
  refine ⟨H,C,P+(∑ c ∈ H, (M c+N c))*(2+(2:ℝ)^((1:ℝ)/2)),hC,by positivity,?_⟩
  intro h X n K hh hn
  have hk : 1 ≤ K := by
    simpa only [prod_const_one] using prod_le_prod (s:=univ)
      (f:=fun _ : V => (1:ℝ)) (g:=fun j => 2*(h j:ℝ))
      (fun _ _ => zero_le_one) (fun j _ => by
        have hj : 2 ≤ (h j:ℝ) := by exact_mod_cast hh j
        change (1:ℝ) ≤ 2*(h j:ℝ)
        linarith)
  have ht (i : ℕ) (hi : i ≤ n) (c : R₀) (hc : c ∈ H) :=
    htr c hc ((2:ℝ)^i) X h (one_le_pow₀ one_le_two) hh
      ((pow_le_pow_right₀ one_le_two hi).trans hn)
  choose! r A hr using fun i hi c hc => (ht i hi c hc).2.2
  have hb := hret h ((2:ℝ)^n) n C α X r A hh le_rfl hn hg
    (fun i hi c hc => (hr i hi c hc).2.2.1)
    (fun i hi c hc m hm' => (ht i hi c hc).1 ⟨m,hm'⟩)
    (fun i hi c hc => (hr i hi c hc).1)
  rw [add_mul]
  refine le_trans ?_ (add_le_add hb (tt_quarter_discarded H M N hM hN hk he n))
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun c hc => ?_
  have hd := (hr i (Nat.le_of_lt_succ (mem_range.mp hi)) c hc).2.2.2.2.2
  exact sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans hd)

local notation "Reg" => {t : F // t ≠ 0 ∧ t ≠ 1}
local notation "P₀" => FinitePlace F

omit [IsTotallyReal F] in
include mass in
theorem tt_orbit_good_unrestricted (X : ℝ) (m : D₀) (hx : (Ideal.absNorm m.val:ℝ) ≤ X)
    (t : Reg) :
    ttOrbitGood X S ν m t =
      ∏ᶠ w : P₀, if w.maximalIdeal.asIdeal ∉ S then
        ttGoodIntegral w (ν w) t.val (localExponent m.val w) else 1 := by
  let g := fun w : P₀ => ttGoodIntegral w (ν w) t.val (localExponent m.val w)
  let T := (univ : Finset (Places S X)).image goodPlace
  let a := fun w : P₀ => if w ∈ T then g w else 1
  let b := fun w : P₀ => if ttOmitted S X w then g w else 1
  have ha : Function.mulSupport a ⊆ (T : Set P₀) := by
    intro w h
    by_contra hn
    exact h (if_neg hn)
  have hi : (∏ᶠ w, a w) = ∏ j : Places S X, g (goodPlace j) := by
    rw [finprod_eq_prod_of_mulSupport_subset _ ha]
    unfold T
    rw [prod_image good_inj.injOn]
    exact prod_congr rfl fun j hj => if_pos (mem_image.mpr ⟨j,hj,rfl⟩)
  let u := t.val/(1-t.val)
  have hd := sub_ne_zero.mpr t.property.2.symm
  have hu : u ≠ 0 := div_ne_zero t.property.1 hd
  have hy : 1+u ≠ 0 := by
    rw [show 1+u = (1-t.val)⁻¹ by unfold u; field_simp]
    exact inv_ne_zero hd
  have hb : (Function.mulSupport b).Finite := by
    apply ((FinitePlace.mulSupport_finite hu).union (FinitePlace.mulSupport_finite hy)).subset
    intro w hw
    by_contra hn
    apply hw
    by_cases h : ttOmitted S X w
    · let e := FinitePlace.embedding w.maximalIdeal
      have he : e t.val ≠ 1 := fun h' => t.property.2 (e.injective (h'.trans (map_one e).symm))
      have h₁ : w u = 1 := not_not.mp fun hn' => hn (Or.inl hn')
      have h₂ : w (1+u : F) = 1 := not_not.mp fun hn' => hn (Or.inr hn')
      have hz (z : F) (hz' : w z = 1) : Valued.v (e z) = ttVal 0 := by
        apply (tt_norm_val w _ 0).mp
        simp [e,FinitePlace.norm_embedding_eq,hz']
      have hv₁ := hz _ h₁
      have hv₂ := hz _ h₂
      have hv := tt_spherical_mass w _ (mass w) _ he 0 0
        (by simpa only [u,e,map_div₀,map_sub,map_one] using hv₁)
        (by simpa only [u,e,map_add,map_div₀,map_sub,map_one] using hv₂) 0
      unfold b g
      rw [if_pos h,tt_omitted_degree S X _ (nonZeroDivisors.coe_ne_zero m) hx w h,
        ttGoodIntegral,hv]
      simp [shellWeight]
    · exact if_neg h
  change (∏ j : Places S X, g (goodPlace j)) * (∏ᶠ w, b w) =
    ∏ᶠ w : P₀, if w.maximalIdeal.asIdeal ∉ S then g w else 1
  rw [← hi,← finprod_mul_distrib (T.finite_toSet.subset ha) hb]
  apply finprod_congr
  intro w
  by_cases h : w ∈ T
  · have hn : w.maximalIdeal.asIdeal ∉ S := by
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      rw [goodPlace,FinitePlace.maximalIdeal_mk]
      exact j.property.2.2.1
    have ho : ¬ ttOmitted S X w := fun hh => hh.2 h
    simp [a,b,h,ho,hn]
  · by_cases hn : w.maximalIdeal.asIdeal ∈ S
    · simp [a,b,h,hn,ttOmitted]
    have ho : ttOmitted S X w := ⟨hn,h⟩
    simp [a,b,h,hn,ho]

def ttUnrestrictedE (h : V → ℕ) (m : D₀) : ℂ :=
  ∑' t : Reg, (∏ᶠ w : P₀, if w.maximalIdeal.asIdeal ∉ S then
    ttGoodIntegral w (ν w) t.val (localExponent m.val w) else 1) *
      ttOrbitBad E f ν t * ttRegularReal μ h t.val

omit [μ.IsHaarMeasure] in
include mass in
theorem tt_regular_unrestricted (X : ℝ) (m : D₀) (hx : (Ideal.absNorm m.val:ℝ) ≤ X)
    (h : V → ℕ) :
    ttRegularE E S μ f ν X h m = ttUnrestrictedE E S μ f ν h m := by
  unfold ttRegularE ttUnrestrictedE
  refine tsum_congr fun t => ?_
  rw [tt_orbit_good_unrestricted S ν mass X m hx t]

/-- Regular remainder at nonzero ideals, extended by zero at the zero ideal.
The parameters Δ and Z are D and Z_S of the manuscript. -/
def ttRegularRemainder (Δ Z : ℝ) (h : V → ℕ) (m : R₀) : ℂ :=
  if h₀ : m ≠ ⊥ then
    ttUnrestrictedE E S μ f ν h ⟨m,mem_nonZeroDivisors_iff_ne_zero.mpr h₀⟩ /
      Complex.ofReal (√Δ*Z)
  else 0

omit [μ.IsHaarMeasure] in
include hS mass in
theorem tt_quarter_class_cover (H : Finset R₀) (C : D₀ → R₀) (hC : ∀ m, C m ∈ H)
    (T X Δ Z : ℝ) (hΔ : 0 < Δ) (hZ : 0 < Z) (h : V → ℕ) (s : Finset R₀)
    (hs : ∀ m ∈ s, m ∈ awayIdeals S X ∧ T ≤ (Ideal.absNorm m:ℝ) ∧
      (Ideal.absNorm m:ℝ) < 2*T) :
    (∑ m ∈ s, ‖ttRegularRemainder E S μ f ν Δ Z h m‖ / √(Ideal.absNorm m:ℝ)) ≤
      (∑ c ∈ H, ‖ttClassTotal E S μ f ν C c T X h‖)/(√Δ*Z) := by
  let mk : ∀ m : R₀, m ≠ ⊥ → D₀ :=
    fun m h₀ => ⟨m,mem_nonZeroDivisors_iff_ne_zero.mpr h₀⟩
  let g := fun m : R₀ => if h₀ : m ≠ ⊥ then C (mk m h₀) else 0
  have hg (m : R₀) (hm' : m ∈ s) : g m ∈ H := by
    have h₀ := ((awayIdeals_mem _).mp (hs m hm').1).1
    exact (show g m = C (mk m h₀) from dif_pos h₀).symm ▸ hC _
  rw [← sum_fiberwise_of_maps_to hg,Finset.sum_div]
  refine sum_le_sum fun c _ => ?_
  let Q := {m : D₀ // ttInBlock C c E T X m}
  let j : Q → R₀ := fun m => m.val.val
  have hj : Function.Injective j := fun _ _ e => Subtype.ext (Subtype.ext e)
  let u : Q → ↥(awayIdeals (F:=F) ∅ X) := fun m => ⟨j m,(awayIdeals_mem _).mpr
    ⟨nonZeroDivisors.coe_ne_zero m.val,m.property.2.2.2.1,by simp⟩⟩
  have hu : Function.Injective u := fun _ _ e => hj (congrArg (fun a : ↥(awayIdeals (F:=F) ∅ X) => a.val) e)
  letI : Finite Q := Finite.of_injective u hu
  letI : Fintype Q := Fintype.ofFinite Q
  have hsub : s.filter (fun m => g m = c) ⊆ univ.image j := by
    intro m hm'
    obtain ⟨hms,hmc⟩ := mem_filter.mp hm'
    obtain ⟨ha,hl,hu'⟩ := hs m hms
    obtain ⟨h₀,hx,hcop⟩ := (awayIdeals_mem m).mp ha
    have hmem : ttInBlock C c E T X (mk m h₀) :=
      ⟨(show g m = C (mk m h₀) from dif_pos h₀).symm.trans hmc,hl,hu',hx,
        fun w hw => hcop _ ((hS w).mpr hw)⟩
    exact mem_image.mpr ⟨⟨mk m h₀,hmem⟩,mem_univ _,rfl⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)).trans_eq ?_
  unfold ttClassTotal
  rw [sum_image hj.injOn,tsum_fintype,← Complex.ofReal_sum,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun _ _ => by positivity),Finset.sum_div]
  refine sum_congr rfl fun m _ => ?_
  have h₀ : j m ≠ ⊥ := nonZeroDivisors.coe_ne_zero m.val
  rw [tt_regular_unrestricted E S μ f ν mass X m.val m.property.2.2.2.1 h,
    ttRegularRemainder,dif_pos h₀,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < √Δ*Z),div_right_comm]

include mass hm hf hS in
theorem tt_quarter_regular_blocks {η Δ Z : ℝ} (he : 0 < η) (hΔ : 0 < Δ) (hZ : 0 < Z) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ h : V → ℕ, let K := ∏ v, 2*(h v:ℝ)
    (∀ v, 2 ≤ h v) →
    quarterBlocks S K D η (fun m => ‖ttRegularRemainder E S μ f ν Δ Z h m‖) := by
  obtain ⟨H,C,D,hC,hD,hcl⟩ := tt_quarter_regular_classes E S μ f ν mass hm hf hS he
  refine ⟨D/(√Δ*Z),by positivity,?_⟩
  intro h K hh R _ hR n hn
  let s := (awayIdeals S R).filter (fun m => (2:ℝ)^n ≤ (Ideal.absNorm m:ℝ) ∧
    (Ideal.absNorm m:ℝ) < 2*2^n)
  have hu := tt_quarter_class_cover E S μ f ν mass hS H C hC (2^n) R Δ Z hΔ hZ h s
    (fun _ ha => mem_filter.mp ha)
  have ha := hcl h R n hh (hn.trans hR)
  have hb := (single_le_sum (f:=fun i : ℕ =>
    ∑ c ∈ H, ‖ttClassTotal E S μ f ν C c (2^i) R h‖)
    (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
    (mem_range.mpr (Nat.lt_succ_self n))).trans ha
  simp only [abs_norm]
  refine (hu.trans (div_le_div_of_nonneg_right hb (by positivity))).trans_eq ?_
  rw [Real.sqrt_eq_rpow ((2:ℝ)^n)]
  ring

include mass hm hf in
/-- Proposition quarter with the actual deleted local zeta factors,
absolute discriminant and excluded prime ideals. -/
theorem tt_quarter_regular {η : ℝ} (he : 0 < η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ h : V → ℕ, let K := ∏ v, 2*(h v:ℝ)
    let A := ttRegularRemainder E (mixedPrimeSet E) μ f ν (absDiscWW F) (zetaWW E) h
    (∀ v, 2 ≤ h v) →
    quarterBlocks (mixedPrimeSet E) K D η (fun m => ‖A m‖) ∧
    ∀ R : ℝ, 1 ≤ R → R ≤ K^(2/3:ℝ) →
    (∑ m ∈ awayIdeals (mixedPrimeSet E) R, ‖A m‖ / √(Ideal.absNorm m:ℝ)) ≤
      4*(D*K^(-(1:ℝ)/3+η))*√R := by
  obtain ⟨D,hD,hblk⟩ := tt_quarter_regular_blocks E (mixedPrimeSet E) μ f ν mass hm hf
    (mixed_prime_mem E) he (zero_lt_one.trans_le (disc_bound F)) (zero_lt_one.trans_le (zeta_bound E))
  refine ⟨D,hD,?_⟩
  intro h K A hh
  have hb := hblk h hh
  refine ⟨hb,?_⟩
  intro R hr hu
  have hk : 1 ≤ K := by
    simpa only [prod_const_one] using prod_le_prod (s:=univ)
      (f:=fun _ : V => (1:ℝ)) (g:=fun j => 2*(h j:ℝ))
      (fun _ _ => zero_le_one) (fun j _ => by
        have hj : 2 ≤ (h j:ℝ) := by exact_mod_cast hh j
        change (1:ℝ) ≤ 2*(h j:ℝ)
        linarith)
  simpa only [abs_norm] using quarter_prefix hD hk hb hr hu

end QuadraticTwists.Hilbert.Hecke
