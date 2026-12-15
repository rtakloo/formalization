import QuadraticTwists.MovingSize
import QuadraticTwists.RankTail

/-! §21.2. The sign-independent Gaussian estimate at length (Kq)^a.
The comparison with the quadrature model needs only the lower and upper
powers enclosing this length. It is applied with a fixed smooth profile. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve TraceError ShortGaussian Real Filter Topology Finset Typical Gaussian
open scoped ContDiff Classical

def boxAt (I : Instance) (P : Finset ℕ) (a : ℝ) : Box := ⟨I,P,(K I * I.D.q)^a⟩
def T (I : Instance) := log (K I * I.D.q)
def extension (a : ℝ) (g : ℝ → ℝ) (t : ℝ) := smoothTransition (1+t) * g (a*t)
def M (I : Instance) (P : Finset ℕ) (a : ℝ) (w : ℝ → ℝ) (i : Fin I.F.d) :=
  rawTaperOf (boxAt I P a) w i / (2*factor I P*T I)

theorem extension_eq (a : ℝ) (g : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    extension a g x = g (a*x) := by
  rw [extension,smoothTransition.one_of_one_le (by linarith : 1 ≤ 1+x),one_mul]

theorem extension_test {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hg : Rank.Test a g) :
    ContDiff ℝ ∞ (extension a g) ∧ HasCompactSupport (extension a g) ∧
    ∀ x, 1 ≤ x → extension a g x = 0 := by
  obtain ⟨hd,c,hc,hs⟩ := hg
  have he : ∀ x, 1 ≤ x → extension a g x = 0 := by
    intro x hx
    rw [extension_eq a g (zero_le_one.trans hx)]
    exact hs _ (hc.le.trans (le_mul_of_one_le_right ha.le hx))
  refine ⟨(smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)).mul
    (hd.comp (contDiff_const.mul contDiff_id)),?_,he⟩
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1))
  intro t ht
  refine ⟨le_of_not_gt fun h => ht ?_, le_of_not_gt fun h => ht (he t h.le)⟩
  rw [extension,smoothTransition.zero_of_nonpos (by linarith : 1+t ≤ 0),zero_mul]

theorem small_eq (I : Instance) (P : Finset ℕ) {x y z : ℝ} (hx : z ≤ x) (hy : z ≤ y) :
    small ⟨I,P,x⟩ z = small ⟨I,P,y⟩ z := by
  ext p
  simp only [small,Box.support,primes,mem_filter,mem_sdiff,mem_range,Nat.lt_succ_iff]
  by_cases h : (p:ℝ) ≤ z
  · simp [h,Nat.le_floor (h.trans hx),Nat.le_floor (h.trans hy)]
  · simp [h]

variable (J : ℕ → Instance) (P : Finset ℕ) {δ m a : ℝ}
    (hd : 0 ≤ δ) (hm : 0 < m) (ha : 0 < a) (ha' : a < Residue.length δ)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ m*K (J k)^δ)

include hd ha' in
theorem short : a*(1+δ) < (1-2*δ)/3 := by
  unfold Residue.length at ha'
  rw [lt_div_iff₀ (by positivity)] at ha'
  linarith

include hd ha ha' hm hw hq in
theorem envelope :
    ∀ᶠ k in atTop, K (J k)^a ≤ (boxAt (J k) P a).X ∧
      (boxAt (J k) P a).X ≤ K (J k) ∧
      (boxAt (J k) P a).X^2*Y (K (J k))^(2*degree (K (J k))) ≤ K (J k) := by
  have hs := short hd ha'
  obtain ⟨b,hb,hb'⟩ := exists_between (show a*(1+δ) < 1/3 by linarith)
  obtain ⟨U,hU,hu⟩ := conductor J hm hw hq
  have hu' := hU.const_mul a
  filter_upwards [hu,hu'.eventually_lt_const hb,
    hw.eventually (lengths (show 0 < b by nlinarith) hb')] with k hk h₁ h₂
  have hk' := weight_gt (J k)
  have hx : (boxAt (J k) P a).X ≤ K (J k)^b := by
    have hq' := zero_lt_one.trans_le (conductor_ge (J k).D)
    have hK := zero_lt_one.trans hk'
    change (K (J k) * ((J k).D.q:ℝ))^a ≤ _
    rw [← log_le_log_iff (by positivity) (by positivity), log_rpow (by positivity),log_rpow hK]
    rw [← div_le_iff₀ (log_pos hk'),mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hk ha.le).trans h₁.le
  have hp := zero_lt_one.trans hk'
  have ht := zero_lt_one.trans_le (conductor_ge (J k).D)
  refine ⟨rpow_le_rpow (zero_lt_one.trans hk').le
    (le_mul_of_one_le_right (zero_lt_one.trans hk').le (conductor_ge _)) ha.le,
    hx.trans (rpow_le_self_of_one_le hk'.le (by linarith)),?_⟩
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold boxAt; dsimp; positivity) hx 2)
    (pow_nonneg (by unfold Y; positivity) _)).trans h₂.2.2.2.2.2

theorem argument (I : Instance) (P : Finset ℕ) (g : ℝ → ℝ) {a x : ℝ}
    (h : 0 < a) (hx : 1 ≤ x) :
    extension a g (log x / log (boxAt I P a).X) = g (log x / T I) := by
  have h₁ := zero_lt_one.trans (weight_gt I)
  have h₂ := zero_lt_one.trans_le (conductor_ge I.D)
  have he : 0 < T I := log_pos ((weight_gt I).trans_le
    (le_mul_of_one_le_right h₁.le (conductor_ge I.D)))
  change extension a g (log x / log ((K I * (I.D.q:ℝ))^a)) = _
  rw [log_rpow (by positivity)]
  change extension a g (log x / (a * T I)) = _
  rw [extension_eq _ _ (div_nonneg (log_nonneg hx) (by positivity))]
  congr 1
  field_simp
  ring

def tiltedProfile (I : Instance) (P : Finset ℕ) (a : ℝ) (w : ℝ → ℝ) (i : Fin I.F.d) :=
  taperedOf (boxAt I P a) w (eigen I.F i) * amp (degree (K I)) (sumAt I P a i)

variable (E : PrimeEstimates) (w : ℝ → ℝ) (hdiff : ContDiff ℝ ∞ w)
    (hcomp : HasCompactSupport w) (hs : ∀ x, 1 ≤ x → w x = 0) (hbound : ∀ x, |w x| ≤ 1)
    (hp : ∀ p ∈ P, Nat.Prime p) (D : Transfer.Ramanujan)
    (hω : ∀ k i, 0 < weight (J k).F i)

include hd hm hw hq E

omit hd hm hw hq E in
theorem a_small {a δ : ℝ} (hd : 0 ≤ δ) (ha : 0 < a) (ha' : a < Residue.length δ) :
    a < 1/3 := by nlinarith [short hd ha']

include ha ha' hdiff hcomp hs hbound in
theorem profile_second (H : Petersson.Inputs) (hh : SecondStart.Hecke) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      mean (J k).F (fun i => tiltedProfile (J k) P a w i ^ 2) ≤
        C * exp (3*B (K (J k))+2*root (K (J k))) := by
  obtain ⟨A,hA,hb⟩ := reciprocal_bounds E
  obtain ⟨C,hC,hmodel⟩ := model_moment w hdiff hcomp hs hA
  obtain ⟨K₀,ht⟩ := compare_profile H hh
  refine ⟨1+C,by positivity,?_⟩
  filter_upwards [envelope J P hd hm ha ha' hw hq,hw.eventually (lengths ha (a_small hd ha ha')),hw.eventually (eventually_ge_atTop K₀)]
    with k ⟨hlo,hx,hlen⟩ hk hk'
  obtain ⟨hk,hR,hy,hyx,_,_⟩ := hk
  let I := J k
  let Q := boxAt I P a
  let R := B (K I)
  let t := root (K I) / R
  have hr : 2 ≤ R := hR
  have he : t * R = root (K I) := div_mul_cancel₀ _ (by linarith)
  have hx' : 1 < Q.X := (one_lt_rpow (weight_gt _) ha).trans_le hlo
  obtain ⟨M⟩ := quadrature (K I) hk
  obtain ⟨hp,hu⟩ := hb Q hk hy ((hyx.trans hlo).trans hx) hx
  obtain ⟨hd,_,hd',_⟩ := degree_bounds (K I) hR
  have hm' := hmodel Q hx' hx M (Y (K I)) t R _ (by linarith) hd hd' hp (by rw [he]; exact hu)
  rw [show (3+2*t)*R = 3*R + 2*root (K I) by rw [add_mul,mul_assoc,he]] at hm'
  have herr := (abs_le.mp (ht Q hk' _ hbound _ hd _ hy hx'.le hlen M)).2
  have eqS (i : Fin I.F.d) : sumAt I P a i = primeSum Q (Y (K I)) (eigen I.F i) := by
    unfold sumAt primeSum
    rw [small_eq I P hyx (hyx.trans hlo)]
  change mean I.F (fun i => tiltedProfile I P a w i ^ 2) ≤ _
  simp only [tiltedProfile,mul_pow,eqS]
  refine (sub_le_iff_le_add.mp herr).trans ((add_le_add le_rfl hm').trans ?_)
  rw [add_mul,one_mul]
  exact add_le_add (Real.one_le_exp (by
    have : 0 ≤ root (K I) := Real.rpow_nonneg (by unfold R at hr; linarith) _
    change 0 ≤ 3*R+2*root (K I)
    linarith)) le_rfl

include hp D

theorem profile_mass :
    ∀ᶠ k in atTop, ∀ i, |test (J k) P i / (2 * factor (J k) P * T (J k))| ≤
      4^P.card * exp (root (K (J k))) / log (K (J k)) := by
  filter_upwards [moving_factor J P E hp hd hm hw hq] with k hf
  intro i
  let I := J k
  have hl := log_pos (weight_gt I)
  have hT : log (K I) ≤ T I := log_le_log (zero_lt_one.trans (weight_gt I))
    (le_mul_of_one_le_right (zero_lt_one.trans (weight_gt I)).le (conductor_ge I.D))
  have ht := hl.trans_le hT
  have hF : 0 < factor I P := (exp_pos _).trans_le hf
  have he : exp (-root (K I)) * log (K I) ≤ 2 * factor I P * T I :=
    mul_le_mul (hf.trans (by change factor I P ≤ 2 * factor I P; linarith)) hT hl.le (by positivity)
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)] at he
  change |test I P i / (2 * factor I P * T I)| ≤ _
  rw [abs_div,abs_of_pos (by positivity : 0 < 2 * factor I P * T I),
    div_le_div_iff₀ (by positivity) hl]
  exact ((mul_le_mul_of_nonneg_right (Transfer.test_bound D I P hp i) hl.le).trans
    (mul_le_mul_of_nonneg_left he (by positivity))).trans_eq (by ring)

include ha ha' hdiff hcomp hs hbound
theorem profile_weighted (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k in atTop, (law J hω k).sq univ
      ((coord J P a).weightedM (fun l => M (J l) P a w) k) ≤
      exp (B (K (J k)) + ε*√(B (K (J k)))) := by
  let C : ℝ := 4^P.card
  have hC : 0 < C := by unfold C; positivity
  have hf := profile_mass J P hd hm hw hq E hp D
  obtain ⟨A,hA,ht⟩ := profile_second J P hd hm ha ha' hw hq E w hdiff hcomp hs hbound H hh
  filter_upwards [hf,ht,hw.eventually (absorb_four (by positivity : 0 < 2*C^2*A) he),
    (mass_limit J H hw).eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with k hk hu hb hm
  let I := J k
  let v := (coord J P a).weightedM (fun l => M (J l) P a w) k
  have hl := log_pos (weight_gt I)
  have hc : mean I.F (fun i => v i ^ 2) ≤
      (C*exp (root (K I))/log (K I))^2 * mean I.F (fun i => tiltedProfile I P a w i ^ 2) := by
    rw [mean,mean,mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hv : v i = test I P i / (2*factor I P*T I) * tiltedProfile I P a w i := by
      change M I P a w i * amp (degree (K I)) (sumAt I P a i) = _
      rw [M,rawTaperOf,tiltedProfile]
      dsimp only [boxAt]
      ring
    rw [hv,mul_pow,mul_left_comm ((C*exp (root (K I))/log (K I))^2)]
    apply mul_le_mul_of_nonneg_left _ (hω k i).le
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hk i) 2
    rw [sq_abs] at hsq
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  refine (harmonic_average_le I.F (fun i => v i ^ 2) (hω k) hm.le
    (fun _ => sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _)))
    (by norm_num : (0:ℝ) ≤ 2)).trans (le_trans (le_of_eq ?_) hb)
  change 2*((C*exp (root (K I))/log (K I))^2*(A*exp (3*B (K I)+2*root (K I)))) =
    2*C^2*A*exp (B (K I)+4*root (K I))
  rw [show 3*B (K I)+2*root (K I) = 2*B (K I)+(B (K I)+2*root (K I)) by ring,
    show B (K I)+4*root (K I) = 2*root (K I)+(B (K I)+2*root (K I)) by ring,
    exp_add,exp_add (2*root (K I)),Gaussian.exp_double,Gaussian.exp_double,
    show exp (B (K I)) = log (K I) from exp_log hl]
  field_simp
  ring


theorem profile_rare (H : SquareTrace.External) (h : ℕ → ℝ) (hh : Tendsto h atTop atTop) :
    Rare (law J hω) (fun k => univ.filter fun i => ceilingM J h k < |M (J k) P a w i|) := by
  have ha₀ := a_small hd ha ha'
  let X := coord J P a
  let μ := law J hω
  let V := fun k => M (J k) P a w
  let A : Event (fun k => (J k).F.d) := fun k => univ.filter fun i => ceilingM J h k < |V k i|
  let L : Event (fun k => (J k).F.d) := fun k =>
    univ.filter fun i => sumAt (J k) P a i < -(h k * √(B (K (J k)))/4)
  have hc := control J P E H.first.petersson H.hecke ha ha₀ hw hω
  have hl : Rare μ L := left_escape J P E H ha hw hω h hh ha₀
  have hx := (Coordinate.control_atypical hc).union hl
  have ht : Rare μ (fun k => A k \ (X.atypical k ∪ L k)) := by
    apply exp_ratio (σ := fun k => √(B (K (J k)))) (d := fun k => B (K (J k)))
      (a := fun k => (μ k).sq univ (X.weightedM V k)) hc.growth
      (profile_weighted J P hd hm ha ha' hw hq E w hdiff hcomp hs hbound hp D hω H.first.petersson H.hecke)
      zero_lt_one (exp_pos (-2)) (fun k => Law.mass_nonneg _ _)
    filter_upwards [hc.degree,hh.eventually (eventually_ge_atTop 2)] with k hj hk
    apply markov _ _ (fun i => (X.weightedM V k i)^2) (fun _ => sq_nonneg _) (by positivity)
    intro i hi
    obtain ⟨ha₁,he⟩ := mem_sdiff.mp hi
    have hn : i ∉ X.atypical k := fun h => he (mem_union_left _ h)
    have hg : i ∉ L k := fun h => he (mem_union_right _ h)
    have hf := F_lower hj.1 (s := X.S k i) (le_of_not_gt fun h =>
      hn (mem_filter.mpr ⟨mem_univ _,h⟩))
    have hb : -(h k * √(B (K (J k)))/4) ≤ X.S k i :=
      le_of_not_gt fun h => hg (mem_filter.mpr ⟨mem_univ _,h⟩)
    have ho : ceilingM J h k < |V k i| := (mem_filter.mp ha₁).2
    have hu := mul_le_mul ho.le hf (exp_pos _).le (abs_nonneg _)
    rw [← sq_abs,Coordinate.weightedM,abs_mul,abs_of_nonneg (F_nonneg hj.2 _)]
    refine le_trans ?_ (pow_le_pow_left₀ (by unfold ceilingM; positivity) hu 2)
    rw [ceilingM,← exp_add,← exp_add,← exp_nat_mul,exp_le_exp]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hk (sqrt_nonneg (B (K (J k))))]
  have result : Rare μ A := (hx.union ht).sub (Eventually.of_forall fun k i hi => by
    by_cases h : i ∈ X.atypical k ∪ L k
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩))
  exact result

omit hdiff hcomp hs hbound in
theorem typical (H : SquareTrace.External) (h : ℕ → ℝ) (hh : Tendsto h atTop atTop)
    (g : ℝ → ℝ) (hg : Rank.Test a g) :
    ∃ F : ℕ → ℝ, Tendsto (fun k => (J k).scale (h k) * F k) atTop (𝓝 0) ∧
      Rare (law J hω) (fun k => univ.filter fun i =>
        F k < |M (J k) P a (extension a g) i|) := by
  let u := extension a g
  obtain ⟨hdiff,hc,hz⟩ := extension_test ha hg
  obtain ⟨A,hA⟩ := (hc.abs.isCompact_range hdiff.continuous.abs).bddAbove
  let C := 1 + |A|
  have hC : 0 < C := by unfold C; positivity
  let v := fun x => u x / C
  have hv : ∀ x, |v x| ≤ 1 := by
    intro x
    unfold v
    rw [abs_div,abs_of_pos hC,div_le_one hC]
    have hx : |u x| ≤ A := hA (Set.mem_range_self x)
    unfold C
    linarith [le_abs_self A]
  have hvd : ContDiff ℝ ∞ v := hdiff.div_const C
  have hvc : HasCompactSupport v :=
    hc.comp_left (g := fun x => x/C) (zero_div _)
  have hvs (t : ℝ) (ht : 1 ≤ t) : v t = 0 := by simp [v,u,hz t ht]
  have hr := profile_rare J P hd hm ha ha' hw hq E v hvd hvc hvs hv hp D hω H h hh
  refine ⟨fun k => C * ceilingM J h k,?_,?_⟩
  · have ht := (size_product J hw h hh).const_mul C
    rw [mul_zero] at ht
    exact ht.congr fun k => mul_left_comm _ _ _
  apply hr.sub
  filter_upwards with k
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have he : M (J k) P a u i = C * M (J k) P a v i := by
    rw [M,M,raw_rescale _ u hC,mul_div_assoc]
  have hx : C * ceilingM J h k < |M (J k) P a u i| := (mem_filter.mp hi).2
  rw [he,abs_mul,abs_of_pos hC] at hx
  exact lt_of_mul_lt_mul_left hx hC.le

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
