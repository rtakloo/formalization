import QuadraticTwists.MovingCorrelations
import QuadraticTwists.Detection
import QuadraticTwists.NormalizerGrowth

/-! # The constant Hecke component of (14.3) -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Sieve HarmonicBox Sieve.SharpDiagonal Finset Real Filter Topology
open QuadraticTwists.Squarefree Projection DetectorIndex

def marks (B : Box) (n : ℕ) : Divisor B.Place := fun j => decide (j.val ∣ n)

theorem divisor_product (B : Box) (m : Divisor B.Place) (n : ℕ) (s : Finset B.Place) :
    (∑ b ∈ ((partialNum B m s).gcd n).divisors, (b:ℝ)) =
      ∏ j ∈ s, if m j then 1 + (if marks B n j then B.p j else 0) else 1 := by
  induction s using Finset.induction_on with
  | empty => simp [partialNum]
  | @insert j s hj ih =>
    have hc := partial_coprime B m hj
    have hp := in_support B _ j.property
    rw [show partialNum B m (insert j s) =
      (if m j then j.val else 1) * partialNum B m s from prod_insert hj, prod_insert hj]
    cases h : m j
    · simpa using ih
    simp only [marks,decide_eq_true_eq,Box.p] at ih
    simp only [if_true,marks,decide_eq_true_eq,Box.p]
    by_cases hd : j.val ∣ n
    · rw [if_pos hd]
      obtain ⟨r,rfl⟩ := hd
      rw [Nat.gcd_mul_left,divisors_split_prime hp (hc.of_dvd_right (Nat.gcd_dvd_left _ _)),
        ← ih,hc.gcd_mul_left_cancel_right r,add_mul,one_mul,Finset.mul_sum]
      simp only [Nat.cast_mul]
    · rw [if_neg hd,add_zero,one_mul,Nat.gcd_comm,
        (hp.coprime_iff_not_dvd.mpr hd).gcd_mul_left_cancel_right,Nat.gcd_comm,ih]

theorem divisor_term (B : Box) (hp : ∀ q ∈ B.P, Nat.Prime q)
    (m : Divisor B.Place) {n b : ℕ} (hn : ∀ q ∈ B.P, ¬q ∣ n)
    (hb : b ∈ ((ix B m).gcd n).divisors) :
    alpha B.J.D (ix B m) * testedMain B.J.D B.P (1*(ix B m/b*(n/b))) =
      2 * alpha B.J.D n * (b:ℝ) / (ix B m:ℝ) := by
  obtain ⟨hm,hd⟩ := Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hb).1
  have hc : b.Coprime B.J.D.q := (conductor_coprime B m).of_dvd_left hm
  have hs : alpha B.J.D b ^ 2 = 1 / (b:ℝ) := by
    rw [SecondStart.square_character,if_pos ((ZMod.isUnit_iff_coprime _ _).mpr hc)]
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hb).ne'
  have ht : ∀ q ∈ B.P, ¬q ∣ ix B m/b*(n/b) := by
    intro q hq hv
    rcases (hp q hq).dvd_mul.mp hv with h|h
    · exact ix_coprime B m q hq (hp q hq) (h.trans (Nat.div_dvd_of_dvd hm))
    · exact hn q hq (h.trans (Nat.div_dvd_of_dvd hd))
  have he : alpha B.J.D (ix B m/b*(n/b)) =
      alpha B.J.D (ix B m) * alpha B.J.D n * b := by
    have e (a : ℕ) (ha : b ∣ a) : alpha B.J.D a = alpha B.J.D b * alpha B.J.D (a/b) := by
      rw [← SecondStart.alpha_mul,Nat.mul_div_cancel' ha]
    rw [SecondStart.alpha_mul,e _ hm,e n hd]
    calc
      _ = (alpha B.J.D b ^ 2 * b) * (alpha B.J.D (ix B m/b) * alpha B.J.D (n/b)) := by
        rw [hs,div_mul_cancel₀ _ hb',one_mul]
      _ = _ := by ring
  rw [one_mul,testedMain,if_pos ht,he]
  linear_combination 2 * alpha B.J.D n * (b:ℝ) * alpha_square B m

theorem box_coefficient (B : Box) (hp : ∀ q ∈ B.P, Nat.Prime q)
    {n : ℕ} (hn : ∀ q ∈ B.P, ¬q ∣ n) :
    shiftedLinear B 1 n (testedMain B.J.D B.P) / (2*B.normalizer) =
    alpha B.J.D n * Detection.detector B.p B.X (marks B n) / B.normalizer := by
  suffices h : shiftedLinear B 1 n (testedMain B.J.D B.P) =
      2 * (alpha B.J.D n * Detection.detector B.p B.X (marks B n)) by
    rw [h,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  unfold shiftedLinear Detection.detector
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  rw [sum_congr (s₁ := ((ix B m).gcd n).divisors) rfl
    (fun b hb => divisor_term B hp m hn hb),← sum_div,← mul_sum]
  have hv := divisor_product B m n univ
  rw [num_univ] at hv
  rw [hv,ix_cast]
  have hd : (∏ i, if m i then (1 + if marks B n i then B.p i else 0) / B.p i else 1) =
      (∏ i, if m i then 1 + (if marks B n i then B.p i else 0) else 1) / index B.p m := by
    rw [index,← prod_div_distrib]
    refine prod_congr rfl fun j _ => ?_
    cases e : m j <;> simp [e]
  rw [hd]
  ring

section
variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

theorem coefficient_formula (J : Instance) (P : Finset ℕ) (hp : ∀ q ∈ P, Nat.Prime q)
    {n : ℕ} (hn : ∀ q ∈ P, ¬q ∣ n) :
    let B := box J P dl.a
    coefficient J P 1 n = alpha J.D n * Detection.detector B.p B.X (marks B n) / B.normalizer := by
  exact box_coefficient (box J P dl.a) hp hn

end

theorem harmonic_shift (B : Box) (hx : 1 < B.X) {E : ℝ}
    (h : PrimeSum.Harmonic B E) {p : ℕ} (hp : 0 < p) :
    |Detection.Z B.p (B.X/p) - B.normalizer * max (1-time B.X p) 0| ≤ 2*E := by
  have hlog := log_pos hx
  have hxp := zero_lt_one.trans hx
  have hpp : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hp' := zero_lt_one.trans_le hpp
  have he := h _ hx.le le_rfl
  change |B.normalizer - B.c * log B.X| ≤ E at he
  have ht : log (B.X/p) = log B.X * (1-time B.X p) := by
    rw [log_div hxp.ne' hp'.ne',time,mul_sub,mul_one,mul_div_cancel₀ _ hlog.ne']
  by_cases hy : 1 ≤ B.X/p
  · have hz := h _ hy (div_le_self hxp.le hpp)
    have hu : 0 ≤ 1-time B.X p := nonneg_of_mul_nonneg_right (ht ▸ log_nonneg hy) hlog
    have hv : 1-time B.X p ≤ 1 := sub_le_self _ (div_nonneg (log_nonneg hpp) hlog.le)
    rw [max_eq_left hu]
    rw [ht,← mul_assoc] at hz
    simp only [Detection.Z,Detection.S,mul_one]
    change |H B.p (cut B.p (B.X/p)) - _| ≤ _
    rw [show H B.p (cut B.p (B.X/p)) - B.normalizer * (1-time B.X p) =
      (H B.p (cut B.p (B.X/p)) - B.c * log B.X * (1-time B.X p)) -
      (B.normalizer - B.c * log B.X)*(1-time B.X p) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hu,two_mul]
    exact add_le_add hz ((mul_le_of_le_one_right (abs_nonneg _) hv).trans he)
  · have hu : 1-time B.X p ≤ 0 := by
      have hh := log_nonpos (by positivity : 0 ≤ B.X/p) (le_of_not_ge hy)
      rw [ht] at hh
      exact nonpos_of_mul_nonpos_right hh hlog
    have hz : Detection.Z B.p (B.X/p) = 0 := by
      refine sum_eq_zero fun d _ => ?_
      have hi : 1 ≤ index B.p d := by
        rw [← ix_cast]
        exact_mod_cast ix_pos B d
      simp [cut,not_le.mpr ((lt_of_not_ge hy).trans_le hi)]
    rw [max_eq_right hu,hz,mul_zero,sub_zero,abs_zero]
    linarith [(abs_nonneg _).trans he]


theorem mass_eq (B : Box) : Detection.Z B.p B.X = B.normalizer := by
  simp only [Detection.Z,Detection.S,mul_one,Box.normalizer,H]

theorem mark_prime (B : Box) {p : ℕ} (hp : p.Prime) (i : B.Place) :
    marks B p i = true ↔ i.val = p := by
  simp only [marks,decide_eq_true_eq]
  exact (Nat.prime_dvd_prime_iff_eq (in_support B _ i.property) hp)

theorem placement (B : Box) (hx : 1 < B.X) {p : ℕ} (hp : p.Prime)
    (hg : p ∉ forbidden B.J B.P) (ht : time B.X p ≤ 1) : p ∈ B.support := by
  have hl := (div_le_iff₀ (log_pos hx)).mp ht
  rw [one_mul] at hl
  have hle := (log_le_log_iff (Nat.cast_pos.mpr hp.pos) (zero_lt_one.trans hx)).mp hl
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_le (Nat.le_floor hle)),hp⟩,hg⟩

theorem above (B : Box) (hx : 1 < B.X) {p : ℕ} (hp : p.Prime)
    (ht : 1 < time B.X p) (i : B.Place) : ¬i.val ∣ p := by
  intro hd
  have he := (Nat.prime_dvd_prime_iff_eq (in_support B _ i.property) hp).mp hd
  have hl := mem_range.mp (mem_filter.mp (mem_sdiff.mp i.property).1).1
  rw [he] at hl
  exact (not_le.mpr ht) ((div_le_one (log_pos hx)).mpr
    (log_le_log (Nat.cast_pos.mpr hp.pos)
      ((Nat.cast_le.mpr (Nat.le_of_lt_succ hl)).trans (Nat.floor_le (zero_lt_one.trans hx).le))))

theorem one_detector (B : Box) (hx : 1 < B.X) {E e : ℝ}
    (h : PrimeSum.Harmonic B E) (he : 2*E ≤ e)
    {p : ℕ} (hp : p.Prime) (hg : p ∉ forbidden B.J B.P)
    (hb : B.normalizer / (p-1:ℝ) ≤ e) :
    |Detection.detector B.p B.X (marks B p) - B.normalizer * b₁ (time B.X p)| ≤ 2*e := by
  by_cases ht : time B.X p ≤ 1
  · let j : B.Place := ⟨p,placement B hx hp hg ht⟩
    have hm : marks B p = Detection.single j := by
      funext i
      apply Bool.eq_iff_iff.mpr
      simp only [mark_prime B hp,Detection.single,decide_eq_true_eq,Subtype.ext_iff]
      rfl
    have hh := harmonic_shift B hx h hp.pos
    rw [← mass_eq B] at hh
    have hz := Detection.prime_profile B.p B.prime_gt j (zero_lt_one.trans hx).le hh
    rw [mass_eq] at hz
    rw [hm]
    exact hz.trans ((add_le_add hb he).trans_eq (two_mul e).symm)
  · have hn := above B hx hp (lt_of_not_ge ht)
    have hv : Detection.detector B.p B.X (marks B p) = B.normalizer := by
      rw [Detection.transform B.p B.prime_gt,← mass_eq]
      simp [Detection.response,Detection.Z,marks,hn]
    rw [hv,b₁,min_eq_right (le_of_not_ge ht),mul_one,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) ((abs_nonneg _).trans ((harmonic_shift B hx h hp.pos).trans he))

theorem two_detector (B : Box) (hx : 1 < B.X) {E e : ℝ}
    (h : PrimeSum.Harmonic B E) (he : 2*E ≤ e)
    {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hg : p ∉ forbidden B.J B.P)
    (hf : r ∉ forbidden B.J B.P) (ha : Region (time B.X p) (time B.X r))
    (hb : B.normalizer / (p-1:ℝ) ≤ e) (hc : B.normalizer / (r-1:ℝ) ≤ e) :
    |Detection.detector B.p B.X (marks B (p*r)) -
      B.normalizer * b₂ (time B.X p) (time B.X r)| ≤ 8*e := by
  obtain ⟨hl,hlt,_,_⟩ := support ha
  have h₁ : time B.X p ≤ 1 := by rcases ha with h|h|h <;> linarith
  have hm (i : B.Place) : marks B (p*r) i = true ↔ i.val = p ∨ i.val = r := by
    have hi := in_support B _ i.property
    simp only [marks,decide_eq_true_eq,hi.dvd_mul,Nat.prime_dvd_prime_iff_eq hi hp,
      Nat.prime_dvd_prime_iff_eq hi hr]
  by_cases ht : time B.X r ≤ 1
  · let j : B.Place := ⟨p,placement B hx hp hg h₁⟩
    let k : B.Place := ⟨r,placement B hx hr hf ht⟩
    have hn : j ≠ k := by
      intro heq
      have he' : p = r := congrArg Subtype.val heq
      exact hlt.ne (congrArg (time B.X) he')
    have hv : marks B (p*r) = Detection.two j k := by
      funext i
      apply Bool.eq_iff_iff.mpr
      simp only [hm,Detection.two,decide_eq_true_eq,Subtype.ext_iff]
      rfl
    have hh := harmonic_shift B hx h hp.pos
    have hi := harmonic_shift B hx h hr.pos
    have hj := harmonic_shift B hx h (Nat.mul_pos hp.pos hr.pos)
    have htime : time B.X (p*r) = time B.X p + time B.X r := by
      rw [time,Nat.cast_mul,log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hr.ne_zero),add_div]
      rfl
    rw [htime,Nat.cast_mul,← div_div,← sub_sub] at hj
    rw [← mass_eq B] at hh hi hj
    have htwo (i : B.Place) : 2 ≤ B.p i := by
      unfold Box.p
      exact_mod_cast (in_support B _ i.property).two_le
    have hz := Detection.semiprime_profile B.p htwo hn (zero_lt_one.trans hx).le hh hi hj
    rw [mass_eq,mul_div_assoc,mul_div_assoc] at hz
    rw [hv]
    refine hz.trans ?_
    change 3 * (2*E) + 3 * (B.normalizer / (p-1:ℝ)) + 2 * (B.normalizer / (r-1:ℝ)) ≤ _
    linarith
  · have hv : marks B (p*r) = marks B p := by
      funext i
      apply Bool.eq_iff_iff.mpr
      simp only [marks,decide_eq_true_eq,(in_support B _ i.property).dvd_mul,
        above B hx hr (lt_of_not_ge ht) i,or_false]
    have ht' : b₂ (time B.X p) (time B.X r) = b₁ (time B.X p) := by
      rw [b₂,b₁,min_eq_left h₁,max_eq_left (by linarith),max_eq_right (by linarith),
        max_eq_right (by linarith)]
      ring
    rw [hv,ht']
    have hz := one_detector B hx h he hp hg hb
    linarith [abs_nonneg (Detection.detector B.p B.X (marks B p) - B.normalizer * b₁ (time B.X p))]


section
variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

theorem scale_profile (B : Box) (hx : 1 < B.X) (hp : ∀ q ∈ B.P, Nat.Prime q)
    (hbox : B.X = K B.J ^ dl.a) {n : ℕ} (hn : 0 < n) (hc : ∀ q ∈ B.P, ¬q ∣ n)
    {ε b : ℝ}
    (hd : |Detection.detector B.p B.X (marks B n) - B.normalizer*b| ≤ ε*B.normalizer) :
    |coefficient B.J B.P 1 n - alpha B.J.D n * b| ≤ ε / √(n:ℝ) := by
  have hz := B.normalizer_pos hx.le
  have ha : |alpha B.J.D n| ≤ 1 / √(n:ℝ) := by
    rw [alpha,abs_div,abs_of_nonneg (sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right
      ((Complex.abs_re_le_norm _).trans (B.J.D.χ.norm_le_one _)) (sqrt_nonneg _)
  have hB : box B.J B.P dl.a = B := by cases B; simp_all [box]
  rw [coefficient_formula B.J B.P hp hc]
  rw [hB]
  generalize Detection.detector B.p B.X (marks B n) = v at *
  rw [show alpha B.J.D n * v / B.normalizer - alpha B.J.D n*b =
    alpha B.J.D n * ((v-B.normalizer*b)/B.normalizer) by field_simp; ring,
    abs_mul,abs_div,abs_of_pos hz]
  exact (mul_le_mul ha ((div_le_iff₀ hz).mpr hd) (by positivity) (by positivity)).trans_eq
    (by ring)

theorem profile_at (B : Box) (hx : 1 < B.X) (hp : ∀ q ∈ B.P, Nat.Prime q)
    (hbox : B.X = K B.J ^ dl.a) {ε E : ℝ} (he : 0 < ε)
    (h : PrimeSum.Harmonic B E) (hh : 2*E ≤ ε/8*B.normalizer)
    (hlarge : ∀ q ∈ forbidden B.J B.P, (q:ℝ) < B.X^(1/100:ℝ))
    (hs : 1+8/ε ≤ B.X^(1/100:ℝ)) :
    ∀ a ∈ active B.X, |coefficient B.J B.P 1 (idx a) - factorAt B.X B.J.D a| ≤
      ε / √(idx a:ℝ) := by
  intro a ha
  have hn := (range_bound hx ha).1
  have hc (q : ℕ) (hq : q ∈ B.P) : ¬q ∣ idx a :=
    (hp q hq).coprime_iff_not_dvd.mp (DetectorIndex.coprime hx (hp q hq).pos
      (hlarge q (mem_union_left _ hq)) ha)
  have good (p : ℕ) (hpr : p.Prime) (hl : 1/100 ≤ time B.X p) (hu : time B.X p ≤ 2) :
      p ∉ forbidden B.J B.P ∧ B.normalizer / (p-1:ℝ) ≤ ε/8*B.normalizer := by
    have hl' := (time_range hx hpr.pos hl hu).1
    refine ⟨fun hq => (not_lt.mpr hl') (hlarge _ hq),?_⟩
    have hpp : (1:ℝ) < p := by exact_mod_cast hpr.one_lt
    rw [div_le_iff₀ (sub_pos.mpr hpp)]
    have hd := (div_le_iff₀ he).mp (show 8/ε ≤ (p:ℝ)-1 by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hd (B.normalizer_pos hx.le).le]
  rcases a with p|⟨p,r⟩
  · obtain ⟨hp',hl,hu⟩ := single ha
    obtain ⟨hg,hb⟩ := good p hp' hl (by linarith)
    apply scale_profile B hx hp hbox hn hc (b := b₁ (time B.X p))
    refine (one_detector B hx h hh hp' hg hb).trans ?_
    nlinarith [mul_pos he (B.normalizer_pos hx.le)]
  · obtain ⟨hp',hr,ht⟩ := double ha
    obtain ⟨hl,hl',hu,_⟩ := support ht
    obtain ⟨hg,hb⟩ := good p hp' hl (by linarith)
    obtain ⟨hf,hc'⟩ := good r hr (by linarith) (by linarith)
    apply scale_profile B hx hp hbox hn hc (b := b₂ (time B.X p) (time B.X r))
    exact (two_detector B hx h hh hp' hr hg hf ht hb hc').trans_eq (by ring)


/-- Uniform in the entire active set, for any fixed excluded prime set. -/
theorem finite_profile (J : ℕ → Instance) (P : Finset ℕ) (hp : ∀ q ∈ P, Nat.Prime q)
    (E : PrimeEstimates) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : ∀ k, (J k).D = (J 0).D) : FiniteProfile J P := by
  intro ε he
  have ht : 0 < dl.a := by linarith only [dl.pos,dl.lt]
  have hq : (0:ℝ) < (J 0).D.q := by exact_mod_cast (J 0).D.positive
  have hg := lower_normalizer_excluding J P E hp ht (le_refl (0:ℝ)) hq
    (by norm_num : (0:ℝ)<1/2) hw (Eventually.of_forall fun k => by
      rw [hd k,rpow_zero,mul_one])
  obtain ⟨M,hm,hprod⟩ := E
  let A := forbidden (J 0) P
  let C := Harmonic.K (HarmonicBox.budget M) *
    (1+log (log (3*(∏ q ∈ A, (q:ℝ)))))^2
  have hA (k : ℕ) : forbidden (J k) P = A := by
    simp only [A,forbidden,hd k]
  have hh (k : ℕ) : PrimeSum.Harmonic (box (J k) P dl.a) C := by
    have hv := (estimate_exact (box (J k) P dl.a) hp hm hprod).1
    have hv' : Q (box (J k) P dl.a) = ∏ q ∈ A, (q:ℝ) := by
      unfold Q
      change (∏ q ∈ forbidden (J k) P, (q:ℝ)) = _
      rw [hA]
    rw [hv'] at hv
    exact hv
  have hl := (tendsto_rpow_atTop (show (0:ℝ)<1/100 by norm_num)).comp
    ((tendsto_rpow_atTop ht).comp hw)
  have hf : ∀ᶠ k in atTop, ∀ q ∈ A, (q:ℝ) < (K (J k)^dl.a)^(1/100:ℝ) := by
    apply (eventually_all_finset A).mpr
    exact fun q _ => hl.eventually (eventually_gt_atTop (q:ℝ))
  have hn := (tendsto_rpow_atTop (show (0:ℝ)<1-1/2 by norm_num)).comp
    (Real.tendsto_log_atTop.comp hw)
  filter_upwards [hg,hf,hl.eventually (eventually_ge_atTop (1+8/ε)),
    hn.eventually (eventually_ge_atTop (2*C/(ε/8)))] with k hk hf' hs hc
  have hb := (div_le_iff₀ (by positivity : 0 < ε/8)).mp (le_trans hc hk)
  refine profile_at (box (J k) P dl.a) (one_lt_rpow (weight_gt _) ht) hp rfl he (hh k) ?_ ?_ hs
  · simpa only [mul_comm] using hb
  · rw [← hA k] at hf'
    exact hf'

/-- Equation (14.3) on the local Hecke basis, including the unit. -/
theorem detector_correlations (R : ℕ → Pair) (E : PrimeEstimates)
    (H : FirstMoment.External) (hh : SecondStart.Hecke) (d : MixedInput.AdditiveDavenport)
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (h₁ : ∀ k, (R k).D₁ = (R 0).D₁) (h₂ : ∀ k, (R k).D₂ = (R 0).D₂)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) : DetectorCorrelations R P :=
  correlations_of_energy R E d hw h₁ h₂ P
    (finite_to_energy (left R) P hp E H hh hw h₁ (fun k => (R k).admissible₁)
      (finite_profile (left R) P hp E hw h₁))
    (finite_to_energy (right R) P hp E H hh hw h₂ (fun k => (R k).admissible₂)
      (finite_profile (right R) P hp E hw h₂))


end
open Transfer TraceError

theorem pair_of_powers (R : ℕ → Pair) (E : PrimeEstimates)
    (H : SquareTrace.External) (F : Active.Fourier)
    (T : Inputs (fun k => (R k).F)) (D : Ramanujan)
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (h₁ : ∀ k, (R k).D₁ = (R 0).D₁) (h₂ : ∀ k, (R k).D₂ = (R 0).D₂)
    (d : MixedInput.AdditiveDavenport)
    (hp : ∀ j : ℕ, 0 < j → DetectorPowers (left R) (jointPlaces (R 0) j) ∧
      DetectorPowers (right R) (jointPlaces (R 0) j)) :
    BothProbabilities R (fun k => (R k).simultaneous) ∧
      ∀ ε : ℝ, 0 < ε → BothProbabilities R (fun k => pairSize (R k) ε) := by
  refine pair_of_detector_bounds R E H F T D hw h₁ h₂ d ?_ hp
  intro j hj
  exact detector_correlations R E H.first H.hecke d hw h₁ h₂ _ (jointPlaces_prime _ _)

open MeasureTheory

variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

/-- The four limits of (14.3) for any fixed exponent in (0, 1/3) for every continuous local test.
The second moments suffice for passage from the Hecke basis. -/
theorem correlation_limits (R : ℕ → Pair) (E : PrimeEstimates)
    (H : SquareTrace.External) (F : Active.Fourier) (d : MixedInput.AdditiveDavenport)
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (h₁ : ∀ k, (R k).D₁ = (R 0).D₁) (h₂ : ∀ k, (R k).D₂ = (R 0).D₂)
    (D : Ramanujan) (hω : ∀ k i, 0 < weight (R k).F i)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (G : Cube P → ℝ) (hc : Continuous G) :
    let M := ∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)
    let f := fun k i => G (coords P hp D (R k).F i)
    let x := LeftV R P
    let y := RightV R P
    let u := LeftU R
    let v := RightU R
    Tendsto (fun k => mean (R k).F fun i => f k i * (x k i * u k i)) atTop (𝓝 (Projection.c*M)) ∧
    Tendsto (fun k => mean (R k).F fun i => f k i * (x k i * v k i)) atTop (𝓝 0) ∧
    Tendsto (fun k => mean (R k).F fun i => f k i * (y k i * u k i)) atTop (𝓝 0) ∧
    Tendsto (fun k => mean (R k).F fun i => f k i * (y k i * v k i)) atTop (𝓝 (Projection.c*M)) := by
  intro M f x y u v
  have ha := detector_products R E H.first.petersson H.hecke d hw h₁ h₂ P
  have hb := detector_correlations R E H.first H.hecke d hw h₁ h₂ P hp
  have hu := detected_square R P u ha.uu
  have hv := detected_square R P v ha.vv
  have hx := v_bounded (left R) P E H F D hω hp hw
    (Eventually.of_forall fun k => (R k).admissible₁) (fixed_subpower _ hw h₁)
  have hy := v_bounded (right R) P E H F D hω hp hw
    (Eventually.of_forall fun k => (R k).admissible₂) (fixed_subpower _ hw h₂)
  have ht := test_continuous (left R) H.first.petersson hw hω H.hecke D P hp
  have h₃ := ht _ 0 (product_bounded (left R) x v hω hx hv) hb.xv G hc
  have h₄ := ht _ 0 (product_bounded (left R) y u hω hy hu) hb.yu G hc
  rw [zero_mul] at h₃ h₄
  exact ⟨ht _ Projection.c (product_bounded (left R) x u hω hx hu) hb.xu G hc,
    h₃,h₄,ht _ Projection.c (product_bounded (left R) y v hω hy hv) hb.yv G hc⟩

end QuadraticTwists.Arithmetic.Joint
