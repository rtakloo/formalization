import HilbertMollifierBoundaryStrip

/-! §28 lines 6573–6592. Estimate the spectral second moment of the
difference using the strip mass and the quarter bound. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real Filter Topology
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X : ℝ}
local notation "I" => Ideal (𝓞 F)
local notation "N" => Ideal.absNorm
set_option maxHeartbeats 1300000

theorem weighted_square_expand (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    (s : Finset ι) (w L : ι → ℝ) (f : ι → I → ℝ)
    (x : I → ℝ) (law : ∀ i ∈ s, ∀ u : Places S X → ℕ, f i (idealIndex u) = Primes.basis u (fun q => f i q.val)) :
    (∑ i ∈ s, w i * L i ^ 2 * (∑ a ∈ eligible S X, x a * f i a / √(N a:ℝ))^2) =
    squareTraceError S X x (fun m => ∑ i ∈ s, w i * L i ^ 2 * f i m) := by
  unfold squareTraceError
  simp_rw [mul_sum]
  simp_rw [sum_comm (t:=s)]
  refine sum_congr rfl fun i hi => ?_
  rw [sq (∑ a ∈ eligible S X, _),sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  have ht : (awayIdeals S X).filter (fun d => d ∣ a ∧ d ∣ b) =
      (eligible S X).filter (fun d => d ∣ a ∧ d ∣ b) := by
    ext d
    simp only [mem_filter]
    exact ⟨fun h => ⟨eligible_of_dvd ha h.2.1,h.2⟩, fun h => ⟨eligible_away hs h.1,h.2⟩⟩
  have hh := ww_ideal_product (f i) (law i hi) (eligible_away hs ha) (eligible_away hs hb)
  rw [ht] at hh
  calc
    _ = x a * x b / (√(N a:ℝ)*√(N b:ℝ)) * (w i * L i ^ 2 * (f i a * f i b)) := by ring
    _ = _ := by rw [hh,mul_sum,mul_sum]

theorem weighted_square_tt (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    (s : Finset ι) (w L : ι → ℝ) (f : ι → I → ℝ) (x : I → ℝ)
    (K k B C : ℝ) (E : I → ℝ)
    (law : ∀ i ∈ s, ∀ u : Places S X → ℕ, f i (idealIndex u) = Primes.basis u (fun q => f i q.val))
    (tt : sharpTTHyp S X K k B C s w L f E) :
    (∑ i ∈ s, w i * L i ^ 2 * (∑ a ∈ eligible S X, x a * f i a / √(N a:ℝ))^2) =
      2*k*(B*(∑ a ∈ eligible S X, ∑ b ∈ eligible S X, x a*x b*signedIdealEntry S X 0 a b) +
        (B*log K+C)*(∑ a ∈ eligible S X, ∑ b ∈ eligible S X, x a*x b*ordinaryIdealKernel S X a b)) +
        squareTraceError S X x E := by
  have tt' : sharpTTHyp S X 1 k B (B*log K+C) s w L f E := by
    intro u hu
    rw [tt u hu,log_one]
    ring
  rw [weighted_square_expand hs s w L f x law]
  unfold squareTraceError
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  simp only [← mul_sum (s:=s)]
  simpa only [log_one] using sharp_second_pair hs s w L f 1 k B (B*log K+C) E tt' ha hb (x a) (x b)

theorem strip_trace_main {k B K C J r : ℝ} (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    (s : Finset ι) (w L : ι → ℝ) (f : ι → I → ℝ) (E : I → ℝ)
    (hx : 1 < X) (hu : X ≤ K) (hk : 1 ≤ log K) (hc : |C| ≤ J)
    (hr : 0 ≤ r) (hr' : r ≤ 1) {g : ℝ → ℝ} (hg : ∀ t, 0 ≤ t → t ≤ 1-r → g t = 1)
    (hb : ∀ t, 0 ≤ t → 0 ≤ g t ∧ g t ≤ 1) (hz : ∀ t, 1 ≤ t → g t = 0)
    (law : ∀ i ∈ s, ∀ u : Places S X → ℕ, f i (idealIndex u) = Primes.basis u (fun q => f i q.val))
    (tt : sharpTTHyp S X K k B C s w L f E) :
    let x := stripIdealX S X g
    let H := idealHarmonic S X - idealHarmonic S (X^(1-r))
    (∑ i ∈ s, w i * L i ^ 2 * (∑ a ∈ eligible S X, x a * f i a / √(N a:ℝ))^2) ≤
      |2*k| * (4*|B| + J) * log K * H + |squareTraceError S X x E| := by
  intro x H
  obtain ⟨h0,h1⟩ := strip_ideal_bounds S hx hr hr' hg hb hz
  have hn : 0 ≤ H := (abs_nonneg _).trans h0
  have hl := zero_le_one.trans hk
  have hC : |B*log K+C| ≤ (|B|+J)*log K := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hl,add_mul]
    exact add_le_add le_rfl (hc.trans (le_mul_of_one_le_right ((abs_nonneg _).trans hc) hk))
  have h2 := h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (log_le_log (zero_lt_one.trans hx) hu) (by norm_num : (0:ℝ) ≤ 3)) hn)
  rw [weighted_square_tt hs s w L f x K k B C E law tt]
  refine add_le_add ((le_abs_self _).trans ?_) (le_abs_self _)
  rw [abs_mul]
  trans |2*k| * (|B| * (3*log K*H) + ((|B|+J)*log K)*H)
  · refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
    rw [abs_mul,abs_mul (B*log K+C)]
    exact add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      (mul_le_mul hC h0 (abs_nonneg _) ((abs_nonneg _).trans hC))
  · apply le_of_eq
    ring

theorem strip_normalize {A c H V W r L R Y : ℝ}
    (ha : 0 ≤ A) (hc : 0 < c) (hh : 1 ≤ H) (hl : c*L ≤ H)
    (hw : 0 ≤ W) (hr : 0 ≤ R) (hu : R ≤ r*H+V)
    (hy : Y ≤ A*L*R + W) :
    Y/H^2 ≤ A/c*r + (A/c*V+W)/H := by
  have hp : 0 < H := zero_lt_one.trans_le hh
  have hv : A*L ≤ A/c*H := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    exact (show A*L*c = A*(c*L) by ring).trans_le (mul_le_mul_of_nonneg_left hl ha)
  have hb := mul_le_mul hv hu hr (by positivity)
  refine (div_le_div_of_nonneg_right (hy.trans (add_le_add hb
    (le_mul_of_one_le_right hw hh))) (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

theorem strip_normalized_identity (T : Finset (Ideal (𝓞 F))) (K θ : ℝ)
    (s : Finset ι) (w L : ι → ℝ) (f : ι → I → ℝ) (g : ℝ → ℝ) :
    let S : Set I := T
    let H := idealHarmonic S (K^θ)
    let x := stripIdealX S (K^θ) g
    (∑ i ∈ s, w i * (sharpObservable T K θ f L i - sharpSmoothValue S K θ g (f i)*L i/H)^2) =
    (∑ i ∈ s, w i * L i ^ 2 * (∑ a ∈ eligible S (K^θ), x a * f i a / √(N a:ℝ))^2) / H^2 := by
  intro S H x
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  unfold x
  rw [← strip_mollifier]
  change w i * (_*L i/H-_*L i/H)^2 = _
  rw [← sub_div,← sub_mul,div_pow,mul_pow]
  ring

theorem smooth_trace_uniform (T : Finset (Ideal (𝓞 F))) (hT : ∀ p ∈ T, p ≠ ⊥ ∧ p.IsPrime)
    {κ A δ M D ε θ B J : ℝ} (hk : 0 < excludedResidue T κ)
    (hd : 0 < δ) (hd' : δ ≤ 1) (ha : 0 ≤ A)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ A * Y ^ (1 - δ))
    (hp : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    (he : 0 < ε) (ht : 0 < θ) (hl : θ + ε < 1/3) (hD : 0 ≤ D)
    (K C : ℕ → ℝ) (hK : Tendsto K atTop atTop)
    (s : ℕ → Finset ι) (w L : ℕ → ι → ℝ) (f : ℕ → ι → I → ℝ) (E : ℕ → I → ℝ)
    (laws : ∀ᶠ n in atTop, |C n| ≤ J ∧
      (∀ i ∈ s n, ∀ u : Places (T : Set (Ideal (𝓞 F))) (K n^θ) → ℕ,
        f n i (idealIndex u) = Primes.basis u (fun q => f n i q.val)) ∧
      sharpTTHyp T (K n^θ) (K n) (excludedResidue T κ) B (C n) (s n) (w n) (L n) (f n) (E n) ∧
      quarterBlocks T (K n) D (ε/2) (E n)) :
    let S : Set I := T
    let H := fun n => idealHarmonic S (K n^θ)
    ∃ (P : ℝ) (e : ℕ → ℝ), 0 ≤ P ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ g : ℝ → ℝ,
      (∀ t, 0 ≤ t → t ≤ 1-r → g t = 1) →
      (∀ t, 0 ≤ t → 0 ≤ g t ∧ g t ≤ 1) → (∀ t, 1 ≤ t → g t = 0) →
      ∑ i ∈ s n, w n i * (sharpObservable T (K n) θ (f n) (L n) i -
        sharpSmoothValue S (K n) θ g (f n i)*L n i/H n)^2 ≤ P*r + e n := by
  intro S H
  let k := excludedResidue T κ
  let c := k*θ/2
  let U := (2:ℝ)^T.card * (A + |κ|)
  let V := 2 * (exp (14 * (max M (log 2) + T.card + 1)) * (|k| + U + U / δ))
  let P := |2*k| * (4*|B| + J)
  let W := 4*squareErrorCost S T.finite_toSet κ A δ M (ε/2)*D
  have hc : 0 < c := by unfold c k; positivity
  have hj : 0 ≤ J := by
    obtain ⟨n,hn⟩ := laws.exists
    exact (abs_nonneg _).trans hn.1
  have hP : 0 ≤ P := by unfold P; positivity
  have hlog := tendsto_log_atTop.comp hK
  have hg : ∀ᶠ n in atTop, c * log (K n) ≤ H n := by
    filter_upwards [sharp_harmonic_growth T hT hk ht hd hd' ha count hp hK,
      hK.eventually (eventually_ge_atTop 1)] with n hn hu
    rwa [sq_sqrt (log_nonneg hu)] at hn
  have hH : Tendsto H atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hg,hlog.eventually (eventually_ge_atTop (b/c))] with n hn hu
    exact ((div_le_iff₀ hc).mp hu).trans ((mul_comm _ _).trans_le hn)
  refine ⟨P/c,fun n => (P/c*V+|W|)/H n,by positivity,tendsto_const_nhds.div_atTop hH,?_⟩
  filter_upwards [laws,hg,hK.eventually (eventually_ge_atTop 1),
    hlog.eventually (eventually_ge_atTop 1),hH.eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop ht).comp hK).eventually (eventually_ge_atTop 2)]
    with n laws' hgn hkn hln hhn hxn
  intro r hr hr' g hone hb hz
  obtain ⟨hC,law,tt,quarter⟩ := laws'
  change 2 ≤ K n^θ at hxn
  have hx := one_lt_two.trans_le hxn
  have hu : K n^θ ≤ K n := by
    simpa using rpow_le_rpow_of_exponent_le hkn (show θ ≤ 1 by linarith)
  have hk' := zero_lt_one.trans_le hkn
  have hs : (K n^θ)^2 ≤ K n^(2/3:ℝ) := by
    rw [← rpow_mul_natCast hk'.le]
    apply rpow_le_rpow_of_exponent_le hkn
    norm_num
    linarith
  have herr := square_quarter_bound (S:=S) T.finite_toSet hT he hkn hxn hs hd ha hD count hp
    (fun a _ => strip_ideal_cap hx hr hone hb hz a) quarter
  have hm := strip_trace_main (S:=S) hT (s n) (w n) (L n) (f n) (E n) hx hu hln hC
    hr hr' hone hb hz law tt
  have hu' := strip_harmonic_uniform T hT hd hd' ha count hp hx.le hr hr'
  have hR := (abs_nonneg _).trans (strip_ideal_bounds S hx hr hr' hone hb hz).1
  rw [strip_normalized_identity]
  refine strip_normalize hP hc hhn hgn (abs_nonneg W) hR
    (by rw [add_comm]; exact sub_le_iff_le_add.mp (abs_le.mp hu').2) (hm.trans (add_le_add le_rfl (herr.trans ?_)))
  change W * K n^(-1/3+ε) * K n^θ ≤ |W|
  rw [mul_assoc,← rpow_add hk']
  exact (mul_le_mul_of_nonneg_right (le_abs_self W) (by positivity)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (rpow_le_one_of_one_le_of_nonpos hkn (by linarith)))

end QuadraticTwists.Hilbert.Hecke
