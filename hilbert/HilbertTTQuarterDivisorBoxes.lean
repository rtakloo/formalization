import HilbertTTQuarterBoxCount
import HilbertTTOrbitTruncation

/-! §27, lines 6096–6149 and 6218–6273. Insert both outside-S divisor
functions into the signed-box sum. Their size bound holds only on retained
pairs, so the normalizations of the three separated factors are truncated
off that support before applying the uniform trilinear estimate. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation Boxes Real MeasureTheory FractionalIdeal
open scoped Classical nonZeroDivisors ENNReal
set_option maxHeartbeats 2800000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "d" => Fintype.card (InfinitePlace F)
local notation "a₀" => arch IsTotallyReal.isReal
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
local notation "R₀" => Ideal (𝓞 F)

theorem tt_retained_divisors (S : Set R₀) (L : R₀) (hl : L ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ (K T : ℝ) (c : R₀) (p : F × F),
      1 ≤ K → 1 ≤ T → T ≤ K → c ≠ 0 →
      p.1 ∈ groupOf ((1:J)/(L:J)) → p.2 ∈ groupOf ((1:J)/(L:J)) →
      p.1 ≠ 0 → p.2 ≠ 0 → 2^(ttPartitionKey T p).1 ≤ K^6 →
      let τ := fun x : F => ttDivisorAway S (spanSingleton (𝓞 F)⁰ x/(c:J))
      ‖τ p.1‖ ≤ Q*K^δ ∧ ‖τ p.2‖ ≤ Q*K^δ := by
  let ε := δ/7
  have he : 0 < ε := by unfold ε; positivity
  let A := 2^d * (Ideal.absNorm L:ℝ)
  have ha : 0 ≤ A := by unfold A; positivity
  let Q := divisorCost F ε * (A*2)^ε
  refine ⟨max 1 Q,le_max_left _ _,?_⟩
  intro K T c p hk ht htk hc hz hw hz0 hw0 hd τ
  have hk0 := zero_lt_one.trans_le hk
  let U := fun j => side ((ttSignedIndex p.1).1 j)
  let W := fun j => side ((ttSignedIndex p.2).1 j)
  have hs : ttBoxStretch T U W ≤ 2*K^6 := (tt_retained_stretch K T p hd).le
  have hs0 : 0 ≤ ttBoxStretch T U W := prod_nonneg fun _ _ => zero_le_one.trans (le_max_left _ _)
  have hv : A*(T*ttBoxStretch T U W) ≤ A*2*K^7 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul htk hs hs0 hk0.le) ha).trans_eq (by ring)
  have hbound (x : F) (hm : x ∈ groupOf ((1:J)/(L:J))) (hx : x ≠ 0)
      (hx' : ∀ j, |a₀ x j| < 2*max (U j) (W j)) : ‖τ x‖ ≤ max 1 Q*K^δ := by
    refine (tt_divisor_box S c L hc hl x hx hm he T U W ht hx').trans ?_
    have hD : 0 ≤ divisorCost F ε := by unfold divisorCost lossBase; positivity
    calc
      _ ≤ divisorCost F ε * (A*2*K^7)^ε :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow
          (mul_nonneg ha (mul_nonneg (zero_le_one.trans ht) hs0)) hv he.le) hD
      _ = Q*K^δ := by
        rw [mul_rpow (by positivity) (by positivity),← mul_assoc,← rpow_natCast_mul hk0.le,
          show (↑(7:ℕ):ℝ)*ε = δ by unfold ε; push_cast; ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  exact ⟨hbound _ hz hz0 (fun j => (((tt_signed_index_iff _ hz0 _).mp rfl j).1.2).trans_le
    (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two)),
    hbound _ hw hw0 (fun j => (((tt_signed_index_iff _ hw0 _).mp rfl j).1.2).trans_le
    (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two))⟩

theorem tt_quarter_divisor_boxes (S : Set R₀) (L : R₀) (hl : L ≠ 0)
    (H : Finset R₀) (hH : ∀ c ∈ H, c ≠ 0)
    (μ : Measure ℝˣ) [μ.IsHaarMeasure]
    (hm : μ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    {B η A : ℝ} (hB : 1 ≤ B) (hη : 0 < η) (hA : 1 ≤ A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (h : V → ℕ) (R : ℝ) (n : ℕ)
      (s : ℕ → R₀ → Finset (F × F)) (P : ℕ → R₀ → F → Prop)
      (u v w : ℕ → R₀ → F → ℂ),
    let K := ∏ j, 2*(h j:ℝ)
    let T := fun i : ℕ => (2:ℝ)^i
    let I := (1:J)/(L:J)
    (∀ j, 2 ≤ h j) → (2:ℝ)^n ≤ R → R ≤ K^((2:ℝ)/3) →
    (∀ i ≤ n, ∀ c ∈ H, ∀ x, x ∈ s i c ↔
      x.1 ∈ groupOf I ∧ x.2 ∈ groupOf I ∧ x.1 ≠ 0 ∧ x.2 ≠ 0 ∧
      P i c (x.1+x.2) ∧ 2^(ttPartitionKey (T i) x).1 ≤ K^6 ∧ ¬ttBadInactive h K x) →
    (∀ i ≤ n, ∀ c ∈ H, ∀ x ∈ s i c, ∀ j,
      let Y := (T i)^(1/(d:ℝ))
      Y/B ≤ a₀ (x.1+x.2) j ∧ a₀ (x.1+x.2) j ≤ B*Y) →
    (∀ i ≤ n, ∀ c ∈ H, ∀ x ∈ s i c,
      ‖u i c x.1‖ ≤ A ∧ ‖v i c x.2‖ ≤ A ∧ ‖w i c (x.1+x.2)‖ ≤ A) →
    (∑ i ∈ range (n+1), ∑ c ∈ H, ‖∑ x ∈ s i c,
      ttRegularWeighted S c μ h (T i)
        (fun y => u i c y.1 * v i c y.2 * w i c (y.1+y.2)) x‖) ≤
      M*(K^(-(1:ℝ)/3+η)*R^((1:ℝ)/2)) := by
  let I : J := (1:J)/(L:J)
  have hI : I ≠ 0 := div_ne_zero one_ne_zero (coeIdeal_ne_zero.mpr hl)
  let δ := η/4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨Q,hQ,hdiv⟩ := tt_retained_divisors S L hl hδ
  obtain ⟨M,hM,hbox⟩ := tt_quarter_bounded_boxes (Units.mk0 I hI) H μ hm hB
    (show 0 < η/2 by positivity)
  have hQ0 := zero_lt_one.trans_le hQ
  have hA0 := zero_lt_one.trans_le hA
  refine ⟨(A*Q)^2*A*M,by positivity,?_⟩
  intro h R n s P u v w K T _ hh hn hR hs ha hu
  have hk : 1 ≤ K := by
    simpa only [prod_const_one] using prod_le_prod (s:=univ)
      (f:=fun _ : V => (1:ℝ)) (g:=fun j => 2*(h j:ℝ))
      (fun _ _ => zero_le_one) (fun j _ => by
        have hj : 2 ≤ (h j:ℝ) := by exact_mod_cast hh j
        change (1:ℝ) ≤ 2*(h j:ℝ)
        linarith)
  have hk0 := zero_lt_one.trans_le hk
  have htk (i : ℕ) (hi : i ≤ n) : T i ≤ K :=
    (pow_le_pow_right₀ one_le_two hi).trans ((hn.trans hR).trans (by
      simpa using rpow_le_rpow_of_exponent_le hk (by norm_num : (2:ℝ)/3 ≤ 1)))
  let D := A*Q*K^δ
  have hd : 0 < D := by unfold D; positivity
  let clip := fun (r : ℝ) (z : ℂ) => if ‖z‖ ≤ r then z/(r:ℂ) else 0
  have hclip (r : ℝ) (hr : 0 < r) (z : ℂ) : ‖clip r z‖ ≤ 1 := by
    unfold clip
    split
    · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,div_le_one hr]
      assumption
    · simp
  let τ := fun (c : R₀) (x : F) => ttDivisorAway S (spanSingleton (𝓞 F)⁰ x/(c:J))
  let f := fun i c z => clip D (u i c z * τ c z)
  let g := fun i c z => clip D (v i c z * τ c z)
  let l := fun i c z => clip A (w i c z)
  let t := fun i c (x : F × F) => f i c x.1 * g i c x.2 * l i c (x.1+x.2) *
    ttRegularReal μ h (-x.1/x.2) / (T i:ℂ)
  have hb := hbox h R n s P f g l hh hn hR hs ha
    (fun _ _ _ _ _ => ⟨hclip _ hd _,hclip _ hd _,hclip _ hA0 _⟩)
  have hfactor (i : ℕ) (hi : i ≤ n) (c : R₀) (hc : c ∈ H) (x : F × F) (hx : x ∈ s i c) :
      ttRegularWeighted S c μ h (T i)
        (fun y => u i c y.1 * v i c y.2 * w i c (y.1+y.2)) x =
        ((D^2*A:ℝ):ℂ) * t i c x := by
    obtain ⟨hz,hw,hz0,hw0,_,hc',_⟩ := (hs i hi c hc x).mp hx
    obtain ⟨h1,h2⟩ := hdiv K (T i) c x hk (one_le_pow₀ one_le_two) (htk i hi)
      (hH c hc) hz hw hz0 hw0 hc'
    obtain ⟨hu',hv',hw'⟩ := hu i hi c hc x hx
    have h1' : ‖u i c x.1 * τ c x.1‖ ≤ D := by
      rw [norm_mul]
      exact (mul_le_mul hu' h1 (norm_nonneg _) hA0.le).trans_eq (mul_assoc _ _ _).symm
    have h2' : ‖v i c x.2 * τ c x.2‖ ≤ D := by
      rw [norm_mul]
      exact (mul_le_mul hv' h2 (norm_nonneg _) hA0.le).trans_eq (mul_assoc _ _ _).symm
    have hd' : (D:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
    have ha' : (A:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA0.ne'
    simp only [t,f,g,l,clip,if_pos h1',if_pos h2',if_pos hw',Complex.ofReal_mul,
      Complex.ofReal_pow,ttRegularWeighted]
    unfold τ
    rw [← mul_div_assoc]
    congr 1
    field_simp
    ring
  calc
    _ = D^2*A * (∑ i ∈ range (n+1), ∑ c ∈ H, ‖∑ x ∈ s i c, t i c x‖) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [mul_sum]
      refine sum_congr rfl fun c hc => ?_
      rw [sum_congr rfl (hfactor i (Nat.le_of_lt_succ (mem_range.mp hi)) c hc),
        ← mul_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    _ ≤ D^2*A * (M*(K^(-(1:ℝ)/3+η/2)*R^((1:ℝ)/2))) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by
      unfold D
      rw [mul_pow,← rpow_mul_natCast hk0.le,
        show -(1:ℝ)/3+η = δ*(↑(2:ℕ):ℝ)+(-(1:ℝ)/3+η/2) by unfold δ; push_cast; ring,
        rpow_add hk0 (δ*(↑(2:ℕ):ℝ))]
      ring

attribute [local instance] localMeas localBorel localProper
set_option synthInstance.maxHeartbeats 150000
local notation "D₀" => (Ideal (𝓞 F))⁰

/-- Maximize over the exceptional-place colors separately at every scale
and representative, then use one family of separated factors for all maxima.
Enlarging the weight parameter only in the strata count covers bounded K. -/
theorem tt_quarter_strata_boxes (S : Set R₀) (L : R₀) (hl : L ≠ 0)
    (H : Finset R₀) (hH : ∀ c ∈ H, c ≠ 0)
    (μ : Measure ℝˣ) [μ.IsHaarMeasure]
    (hm : μ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (E : Finset (FinitePlace F)) (f : LocalTests F) (ν : ∀ w : E, Measure (fieldAt w.val)ˣ)
    (hf : ∀ w : E, IsLocallyConstant (f.test w.val)) [∀ w : E, (ν w).IsHaarMeasure]
    (mass : ∀ w : E, ν w (Units.val ⁻¹' unitShell w.val) = 1)
    {B η : ℝ} (hB : 1 ≤ B) (hη : 0 < η) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (h : V → ℕ) (R : ℝ) (n : ℕ)
      (C : D₀ → R₀) (α : D₀ → F) (X : ℝ)
      (r : ℕ → R₀ → Finset (F × F)) (A : ℕ → R₀ → F → ℂ),
    let K := ∏ j, 2*(h j:ℝ)
    let T := fun i : ℕ => (2:ℝ)^i
    let I := (1:J)/(L:J)
    (∀ j, 2 ≤ h j) → (2:ℝ)^n ≤ R → R ≤ K^((2:ℝ)/3) →
    (∀ m, spanSingleton (𝓞 F)⁰ (α m) = (↑(C m * m.val):J)) →
    (∀ i ≤ n, ∀ c ∈ H, ∀ x, x ∈ r i c ↔ ttOrbitSupport C α c E (T i) X I x ∧
      2^(ttPartitionKey (T i) x).1 ≤ K^6) →
    (∀ i ≤ n, ∀ c ∈ H, ∀ m, ttInBlock C c E (T i) X m → ∀ j,
      let Y := (T i)^(1/(d:ℝ))
      Y/B ≤ a₀ (α m) j ∧ a₀ (α m) j ≤ B*Y) →
    (∀ i ≤ n, ∀ c ∈ H, ∀ z, ‖A i c z‖ ≤ 1) →
    (∑ i ∈ range (n+1), ∑ c ∈ H, ‖∑ x ∈ (r i c).filter (fun y => ¬ttBadInactive h K y),
      ttRegularWeighted S c μ h (T i)
        (fun y => A i c (y.1+y.2) * ttStrataValue E f ν y.1 y.2) x‖) ≤
      M*(K^(-(1:ℝ)/3+η)*R^((1:ℝ)/2)) := by
  let I := (1:J)/(L:J)
  have he : 0 < η/2 := by positivity
  obtain ⟨M,hM,hbox⟩ := tt_quarter_divisor_boxes S L hl H hH μ hm hB he (le_refl 1)
  obtain ⟨Q,P,l,hQ,_,_,hfinite,hstr⟩ := tt_strata_uniform I E f ν hf mass
  obtain ⟨D,hD,hcolors⟩ := hstr 8 _ (by norm_num) he
  let J₀ : ℝ := 1 + Q*2^d*2^7
  have hj : 1 ≤ J₀ := le_add_of_nonneg_right (by positivity)
  have hj0 := zero_lt_one.trans_le hj
  refine ⟨D*J₀^(η/2)*M,by positivity,?_⟩
  intro h R n C α X r A K T _ hh hn hR hg hr ha hA
  have hk : 1 ≤ K := by
    simpa only [prod_const_one] using prod_le_prod (s:=univ)
      (f:=fun _ : V => (1:ℝ)) (g:=fun j => 2*(h j:ℝ))
      (fun _ _ => zero_le_one) (fun j _ => by
        have hj' : 2 ≤ (h j:ℝ) := by exact_mod_cast hh j
        change (1:ℝ) ≤ 2*(h j:ℝ)
        linarith)
  have hk0 := zero_lt_one.trans_le hk
  have hk' := le_mul_of_one_le_right hj0.le hk
  obtain ⟨b,hb,hcut⟩ := tt_retained_cutoff I Q (J₀*K) hQ hk'
  obtain ⟨col,hcol⟩ := hcolors b
  let s := fun i c => (r i c).filter (fun y => ¬ttBadInactive h K y)
  let cond := fun i c z => ∃ m, ttInBlock C c E (T i) X m ∧ α m = z
  have hs (i : ℕ) (hi : i ≤ n) (c : R₀) (hc : c ∈ H) (x : F × F) :
      x ∈ s i c ↔
      x.1 ∈ groupOf I ∧ x.2 ∈ groupOf I ∧ x.1 ≠ 0 ∧ x.2 ≠ 0 ∧
      cond i c (x.1+x.2) ∧ 2^(ttPartitionKey (T i) x).1 ≤ K^6 ∧ ¬ttBadInactive h K x := by
    simp only [s,mem_filter,hr i hi c hc,ttOrbitSupport,and_assoc,cond]
    rfl
  have hal (i : ℕ) (hi : i ≤ n) (c : R₀) (hc : c ∈ H) (x : F × F) (hx : x ∈ s i c) :=
    ((hs i hi c hc x).mp hx).2.2.2.2.1
  let g := fun i c => ttRegularWeighted S c μ h (T i) (fun _ => 1)
  let Z := ttColors E b l
  letI : Finite (ttLabels E l) := hfinite
  letI : Fintype Z := Fintype.ofFinite _
  letI : Nonempty Z := ⟨col 0⟩
  let V₀ := fun i c (p : Z × Z) =>
    ‖∑ x ∈ (s i c).filter (fun y => col y.1 = p.1 ∧ col y.2 = p.2),
      A i c (x.1+x.2) * g i c x‖
  have hmax (i : ℕ) (c : R₀) : ∃ p : Z × Z, ∀ q, V₀ i c q ≤ V₀ i c p := by
    obtain ⟨p,_,h⟩ := exists_max_image univ (V₀ i c) univ_nonempty
    exact ⟨p,fun q => h q (mem_univ q)⟩
  choose p hp using hmax
  let u := fun i c z => if col z = (p i c).1 then (1:ℂ) else 0
  let v := fun i c z => if col z = (p i c).2 then (1:ℂ) else 0
  have hv := hbox h R n s cond u v A hh hn hR hs (by
    intro i hi c hc x hx j
    obtain ⟨m,hmm,heq⟩ := hal i hi c hc x hx
    rw [← heq]
    exact ha i hi c hc m hmm j) (by
    intro i hi c hc x _
    refine ⟨?_,?_,hA i hi c hc _⟩
    · unfold u
      split <;> simp
    · unfold v
      split <;> simp)
  have htot : (∑ i ∈ range (n+1), ∑ c ∈ H, V₀ i c (p i c)) ≤
      M*(K^(-(1:ℝ)/3+η/2)*R^((1:ℝ)/2)) := by
    refine le_trans (le_of_eq ?_) hv
    refine sum_congr rfl fun i _ => sum_congr rfl fun c _ => ?_
    unfold V₀
    rw [sum_filter]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : col x.1 = (p i c).1 <;> by_cases hy : col x.2 = (p i c).2 <;>
      simp [u,v,hx,hy,g,T,ttRegularWeighted,mul_div_assoc]
  calc
    _ ≤ ∑ i ∈ range (n+1), ∑ c ∈ H, D*(J₀*K)^(η/2)*V₀ i c (p i c) := by
      apply sum_le_sum
      intro i hi
      have hin := Nat.le_of_lt_succ (mem_range.mp hi)
      have hti : T i ≤ K^((2:ℝ)/3) :=
        (pow_le_pow_right₀ one_le_two hin).trans (hn.trans hR)
      apply sum_le_sum
      intro c hc
      let a := fun w : E => (Ideal.absNorm w.val.maximalIdeal.asIdeal:ℝ)^
        (-(localExponent c w.val:ℝ))
      have htr := hcol (J₀*K) a (s i c) (A i c) (g i c) (V₀ i c (p i c))
        (hj.trans hk') hb (norm_nonneg _) (by
          intro x hx _
          obtain ⟨hz,hw,hz0,hw0,⟨m,hm',heq⟩,hd,_⟩ := (hs i hin c hc x).mp hx
          have hkk := le_mul_of_one_le_left hk0.le hj
          obtain ⟨hz',hw'⟩ := hcut (T i) x (one_le_pow₀ one_le_two)
            (hti.trans (rpow_le_rpow hk0.le hkk (by norm_num)))
            hz hw hz0 hw0 (hd.trans (pow_le_pow_left₀ hk0.le hkk 6))
          refine ⟨hz',hw',?_,?_⟩
          · intro he'
            have hne := tt_block_gen_ne C α c E (T i) X (hH c hc) hg
              (⟨m,hm'⟩ : {m // ttInBlock C c E (T i) X m})
            apply hne
            change α m = 0
            rw [heq,← (div_eq_one_iff_eq hw0).mp he',add_neg_cancel]
          · intro w
            rw [← heq]
            exact tt_generator_norm c (hH c hc) m _ (by rw [hg,hm'.1]) w.val
              (hm'.2.2.2.2 w.val w.property))
        (fun i' j' => hp i c (i',j'))
      refine le_trans (le_of_eq ?_) (htr.1.trans htr.2)
      congr 1
      refine sum_congr rfl fun x _ => ?_
      simp [g,ttRegularWeighted,mul_div_assoc,mul_assoc]
    _ = D*(J₀*K)^(η/2)*(∑ i ∈ range (n+1), ∑ c ∈ H, V₀ i c (p i c)) := by
      simp only [mul_sum]
    _ ≤ D*(J₀*K)^(η/2)*(M*(K^(-(1:ℝ)/3+η/2)*R^((1:ℝ)/2))) :=
      mul_le_mul_of_nonneg_left htot (by positivity)
    _ = _ := by
      rw [mul_rpow hj0.le hk0.le,
        show -(1:ℝ)/3+η = η/2+(-(1:ℝ)/3+η/2) by ring,
        rpow_add hk0 (η/2)]
      ring

end QuadraticTwists.Hilbert.Hecke
