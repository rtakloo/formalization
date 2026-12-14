import QuadraticTwists.WalkTrace

/-! # The two sharp mollifiers after insertion of a short monomial -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.WalkTrace
open Finset Real Filter Topology Sieve TraceError Aggregate PrimeMoment ShortGaussian
open Sieve.MixedTransport

def contract (f : ℕ → ℝ) (s m n : ℕ) :=
  ∑ b ∈ (m.gcd n).divisors, f (s*(m/b*(n/b)))

def form (A B : Sieve.Box) (S : Finset ℕ) (γ f : ℕ → ℝ) :=
  ∑ s ∈ S, γ s * paired A B (contract f s)

theorem form_sub (A B : Sieve.Box) (S : Finset ℕ) (γ f g : ℕ → ℝ) :
    form A B S γ (fun n => f n - g n) = form A B S γ f - form A B S γ g := by
  simp only [form,paired,contract,sum_sub_distrib,mul_sub]

theorem regroup_form (A B : Sieve.Box) (S : Finset ℕ) (γ f : ℕ → ℝ)
    (hx : A.X = B.X) (ha : 0 < A.X) {L : ℝ} (hs : ∀ s ∈ S, 0 < s ∧ (s:ℝ) ≤ L) :
    form A B S γ f =
    ∑ r ∈ indices (L*A.X^2), Cost.grouped S γ (sharpSeq A) (sharpSeq B) A.X r * f r := by
  simp only [form,Cost.grouped,Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s h => ?_
  rw [sharp_two,← hx]
  unfold contract
  rw [hecke_regroup ha (hs s h).1 (hs s h).2,Finset.mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have hpos : 0 < r := (mem_Icc.mp hr).1
  have hb : ∀ n, n ∉ indices A.X → sharpSeq B n = 0 := by
    rw [hx]; exact sharpSeq_support B
  rw [Cost.regroup (X := A.X) hpos (sharpSeq_support A) hb,mul_assoc]

variable (J J' : ℕ → Instance) (P : Finset ℕ) {θ L : ℝ}

theorem vanish_form (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hK : ∀ k, K (J' k) = K (J k)) (ha : 0 < θ) (ha' : θ < 1/3)
    (S : Finset ℕ) (γ : ℕ → ℕ → ℝ) (hL : 1 ≤ L)
    (hs : ∀ s ∈ S, 0 < s ∧ (s:ℝ) ≤ L)
    (hg : ∃ G : ℝ, 0 < G ∧ ∀ k, ∀ s ∈ S, |γ k s| ≤ G)
    (E : ℕ → ℕ → ℝ)
    (he : ∀ t : ℝ, 0 < t → θ+t < 1/3 → ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      Aggregate.weighted (Cost.radius L θ (K (J k))) (E k) ≤
        C * K (J k)^(-(1/3:ℝ)+θ+3*t)) :
    Tendsto (fun k => form (box (J k) P θ) (box (J' k) P θ) S (γ k) (E k)) atTop (𝓝 0) := by
  let t := (1/3-θ)/8
  have ht : 0 < t := by unfold t; linarith
  obtain ⟨C,hC,hc⟩ := he t ht (by unfold t; linarith)
  obtain ⟨M,hM,hm⟩ := sharp_growth ha ht
  obtain ⟨D,hD,hd⟩ := Cost.divisorBound _ ht
  obtain ⟨G,hG,hg⟩ := hg
  let V := ∑ s ∈ S, G * √(s:ℝ)
  have hv : 0 ≤ V := by unfold V; positivity
  have hz := Cost.zeta_nonneg t
  let W := M^2 * D * Cost.zetaBound t * V * C
  have hl := ((tendsto_rpow_neg_atTop ht).comp hw).const_mul W
  rw [mul_zero] at hl
  apply squeeze_zero_norm' _ hl
  have hf := Cost.ranges zero_lt_one hL (le_refl (0:ℝ)) ha (by linarith)
  filter_upwards [hc,hw.eventually hf] with k he' hk
  obtain ⟨_,hr,hx,_,_⟩ := hk 1 le_rfl (by simp)
  let A := box (J k) P θ
  let A' := box (J' k) P θ
  have hxx : A.X = A'.X := by simp only [A,A',box,hK]
  have hpos := zero_lt_one.trans (weight_gt (J k))
  have hX : 0 < A.X := zero_lt_one.trans_le (valid _ _ ha)
  have hy : ∀ n, |sharpSeq A' n| ≤ M*K (J k)^t := by
    rw [← hK k]
    exact sharpSeq_bound _ (hm _ P)
  have hsum : ∑ s ∈ S, |γ k s| * √(s:ℝ) ≤ V :=
    sum_le_sum fun s h => mul_le_mul_of_nonneg_right (hg k s h) (sqrt_nonneg _)
  let U := (M*K (J k)^t)^2 * (D*K (J k)^t) * (K (J k)^t*Cost.zetaBound t) * V
  have hU : 0 ≤ U := by unfold U; positivity
  have hbound (r : ℕ) (h : r ∈ indices (L*A.X^2)) :
      |Cost.grouped S (γ k) (sharpSeq A) (sharpSeq A') A.X r| ≤ U / √(r:ℝ) := by
    have hL' := zero_lt_one.trans_le hL
    have hrk : (r:ℝ) ≤ K (J k) := (le_index h (by positivity)).trans hr
    exact Cost.grouped_bound ht hD hd (mem_Icc.mp h).1 hrk hX hx (by positivity)
      (sharpSeq_bound A (hm _ P)) hy hsum
  rw [Real.norm_eq_abs,regroup_form A A' S (γ k) (E k) hxx hX hs]
  refine (insertion hbound).trans ((mul_le_mul_of_nonneg_left he' hU).trans_eq ?_)
  change U * _ = W * K (J k)^(-t)
  have hpow : K (J k)^(-t) = (K (J k)^t)^4 * K (J k)^(-(1/3:ℝ)+θ+3*t) := by
    rw [← rpow_mul_natCast hpos.le,← rpow_add hpos]
    unfold t; push_cast; ring_nf
  rw [hpow]
  unfold U W
  ring


open HarmonicBox Squarefree

def rawPoly (A : Sieve.Box) (F : Population) (t : Fin F.d) :=
  ∑ m, sharp A.p A.X m * (alpha A.J.D (ix A m) * eigen F t (ix A m))

theorem rawPoly_eq (A : Sieve.Box) (H : SecondStart.Hecke) (t : Fin A.J.F.d) :
    rawPoly A A.J.F t = mix (sharp A.p A.X) A.monomial t :=
  sum_congr rfl fun m _ => by rw [monomial_eq A m H]

theorem contract_eval (H : SecondStart.Hecke) (F : Population) (g : Fin F.d → ℝ)
    {s m n : ℕ} (hs : 0 < s) (hm : 0 < m) (hn : 0 < n)
    (hc : s.Coprime m) (hd : s.Coprime n) :
    contract (base F g) s m n =
      mean F (fun t => eigen F t s * (eigen F t m * eigen F t n) * g t) := by
  have hv : (m.divisors.filter (fun b => b ∣ n)) = (m.gcd n).divisors := by
    ext b
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,hm.ne',
      (Nat.gcd_pos_of_pos_left n hm).ne',ne_eq,not_false_eq_true,and_true]
  have he (t : Fin F.d) : eigen F t s * (eigen F t m * eigen F t n) =
      ∑ b ∈ (m.gcd n).divisors, eigen F t (s*(m/b*(n/b))) := by
    rw [H _ t m n hm hn,← sum_filter,hv,mul_sum]
    refine sum_congr rfl fun b hb => ?_
    obtain ⟨_,_,hr,hc'⟩ := SharpDiagonal.reduced hm hn hc hd hb
    exact (eigen_coprime H F t hs hr hc').symm
  simp only [contract,base,mean,he,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem form_base (A B : Sieve.Box) (S : Finset ℕ) (γ : ℕ → ℝ)
    (hP : B.P = A.P) (hs : ∀ s ∈ S, LocalIndex A.P s)
    (H : SecondStart.Hecke) (F : Population) (g : Fin F.d → ℝ) :
    form A B S γ (base F g) =
      mean F (fun t => (∑ s ∈ S, γ s * eigen F t s) *
        (rawPoly A F t * rawPoly B F t) * g t) := by
  have he (s : ℕ) (h : s ∈ S) (m : Divisor A.Place) (n : Divisor B.Place) :
      contract (base F g) s (ix A m) (ix B n) =
        mean F (fun t => eigen F t s * (eigen F t (ix A m) * eigen F t (ix B n)) * g t) :=
    contract_eval H F g (hs s h).1 (ix_pos A m) (ix_pos B n)
      (local_index_coprime A m (hs s h).2)
      (local_index_coprime B n (by rw [hP]; exact (hs s h).2))
  unfold form paired mean rawPoly
  simp only [sum_mul]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s h => ?_
  simp only [he s h,mean,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem applied_sub (I : Instance) (P : Finset ℕ) (D₁ D₂ : Twist) (i j : ℕ)
    (f g : ℕ → ℝ) : applied I P D₁ D₂ i j (fun n => f n - g n) =
      fun n => applied I P D₁ D₂ i j f n - applied I P D₁ D₂ i j g n := by
  unfold applied insertPair
  rw [act_sub,act_sub]

theorem applied_mean (I : Instance) (P : Finset ℕ) (D₁ D₂ : Twist) (i j : ℕ)
    (H : SecondStart.Hecke) (g : Fin I.F.d → ℝ) (n : ℕ) (hn : 0 < n) :
    applied I P D₁ D₂ i j (base I.F g) n =
      base I.F (fun t => g t * (poly (supportSet P (K I)) (ShortGaussian.coeff D₁ (K I)) I.F t ^ i *
        poly (supportSet P (K I)) (ShortGaussian.coeff D₂ (K I)) I.F t ^ j)) n := by
  · have hp : ∀ p ∈ supportSet P (K I), Nat.Prime p :=
      fun p h => (mem_filter.mp (mem_sdiff.mp h).1).2
    rw [applied,insert_mean hp _ _ H I.F g i j n hn]
    simp only [base,mul_assoc,mul_comm,mul_left_comm]

theorem form_congr (A B : Sieve.Box) (S : Finset ℕ) (γ : ℕ → ℝ)
    (hs : ∀ s ∈ S, 0 < s) {f g : ℕ → ℝ} (h : ∀ n, 0 < n → f n = g n) :
    form A B S γ f = form A B S γ g := by
  refine sum_congr rfl fun s h' => congrArg (γ s * ·) ?_
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  congr 2
  refine sum_congr rfl fun b hb => h _ ?_
  obtain ⟨hm,hn⟩ := Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hb).1
  have hpos := Nat.pos_of_mem_divisors hb
  exact Nat.mul_pos (hs s h') (Nat.mul_pos
    (Nat.div_pos (Nat.le_of_dvd (ix_pos A m) hm) hpos)
    (Nat.div_pos (Nat.le_of_dvd (ix_pos B n) hn) hpos))


def monI (I : Instance) (P : Finset ℕ) (D₁ D₂ : Twist) (i j : ℕ) (t : Fin I.F.d) :=
  poly (supportSet P (K I)) (ShortGaussian.coeff D₁ (K I)) I.F t ^ i *
  poly (supportSet P (K I)) (ShortGaussian.coeff D₂ (K I)) I.F t ^ j

theorem replace_trace (A B : Sieve.Box) (S : Finset ℕ) (γ : ℕ → ℝ)
    (hP : B.P = A.P) (hs : ∀ s ∈ S, LocalIndex A.P s)
    (H : SecondStart.Hecke) (g : Fin A.J.F.d → ℝ) (D₁ D₂ : Twist) (i j : ℕ)
    (main error : ℕ → ℝ) (he : error = fun n => base A.J.F g n - main n) :
    mean A.J.F (fun t => (∑ s ∈ S, γ s * eigen A.J.F t s) *
      (rawPoly A A.J.F t * rawPoly B A.J.F t) * (g t * monI A.J A.P D₁ D₂ i j t)) -
      form A B S γ (applied A.J A.P D₁ D₂ i j main) =
      form A B S γ (applied A.J A.P D₁ D₂ i j error) := by
  rw [he,applied_sub,form_sub,← form_base A B S γ hP hs H]
  exact congrArg (· - form A B S γ (applied A.J A.P D₁ D₂ i j main))
    (form_congr A B S γ (fun s h => (hs s h).1) (fun n hn =>
      (applied_mean A.J A.P D₁ D₂ i j H g n hn).symm))

def mainTerm (A B : Sieve.Box) (S : Finset ℕ) (γ : ℕ → ℝ) (D₁ D₂ : Twist)
    (i j : ℕ) (main : ℕ → ℝ) :=
  form A B S γ (applied A.J A.P D₁ D₂ i j main) / (4*A.normalizer*B.normalizer)

theorem square_identity (I : Instance) (P : Finset ℕ) (θ : ℝ)
    (D₁ D₂ : Twist) (i j r : ℕ) (S : Finset ℕ) (γ : ℕ → ℝ)
    (H : SecondStart.Hecke) (hs : ∀ s ∈ S, LocalIndex P s)
    (ht : ∀ t, eigen I.F t r * Sieve.test I P t ^ 2 = ∑ s ∈ S, γ s * eigen I.F t s) :
    let A := box I P θ
    mean I.F (fun t => eigen I.F t r * (A.value t ^ 2 * monI I P D₁ D₂ i j t)) -
      mainTerm A A S γ D₁ D₂ i j (squareMain I) =
      form A A S γ (applied I P D₁ D₂ i j (squareError I)) / (4*A.normalizer*A.normalizer) := by
  intro A
  have he : squareError I = fun n => base I.F (fun t => central I t ^ 2) n - squareMain I n := by
    funext n
    simp only [squareError,base,mul_comm]
  have hv := replace_trace A A S γ rfl hs H (fun t => central I t ^ 2) D₁ D₂ i j _ _ he
  refine Eq.trans ?_ (congrArg (fun z : ℝ => z / (4*A.normalizer*A.normalizer)) hv)
  dsimp only
  rw [sub_div]
  unfold mainTerm
  refine congrArg (fun z : ℝ => z - _) ?_
  rw [mean,mean,sum_div]
  refine sum_congr rfl fun t _ => ?_
  simp only [A,box,Sieve.Box.value,Sieve.Box.moll,central]
  simp only [rawPoly,mix,monomial_eq _ _ H,← ht t]
  ring

theorem mixed_identity (U : Pair) (P : Finset ℕ) (θ : ℝ)
    (D₁ D₂ : Twist) (i j r : ℕ) (S : Finset ℕ) (γ : ℕ → ℝ)
    (H : SecondStart.Hecke) (hs : ∀ s ∈ S, LocalIndex P s)
    (ht : ∀ t, eigen U.F t r * Sieve.test (first U) P t * Sieve.test (second U) P t =
      ∑ s ∈ S, γ s * eigen U.F t s) :
    let A := box (first U) P θ
    let B := box (second U) P θ
    mean U.F (fun t => eigen U.F t r * (A.value t * B.value t * monI (first U) P D₁ D₂ i j t)) -
      mainTerm A B S γ D₁ D₂ i j (mixedMain U) =
      form A B S γ (applied (first U) P D₁ D₂ i j (mixedError U)) /
        (4*A.normalizer*B.normalizer) := by
  intro A B
  let g := fun t => (U.X.central t).re * (U.Y.central t).re
  have he : mixedError U = fun n => base U.F g n - mixedMain U n := by
    funext n
    simp only [mixedError,base,g,mul_assoc,mul_comm,mul_left_comm]
  have hv := replace_trace A B S γ rfl hs H g D₁ D₂ i j _ _ he
  refine Eq.trans ?_ (congrArg (fun z : ℝ => z / (4*A.normalizer*B.normalizer)) hv)
  dsimp only
  rw [sub_div]
  unfold mainTerm
  refine congrArg (fun z : ℝ => z - _) ?_
  rw [mean,mean,sum_div]
  refine sum_congr rfl fun t _ => ?_
  simp only [A,B,g,box,first,second,Sieve.Box.value,Sieve.Box.moll,central]
  simp only [rawPoly,mix,monomial_eq _ _ H,← ht t,first,second]
  ring


theorem normalize_error {u v w : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hv : ∀ k, 1 ≤ v k) (hw : ∀ k, 1 ≤ w k) :
    Tendsto (fun k => u k / (4*v k*w k)) atTop (𝓝 0) := by
  have h := hu.norm
  rw [norm_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards with k
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_div]
  exact div_le_self (abs_nonneg _) ((one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (hv k)) (hw k)).trans (le_abs_self _))

end QuadraticTwists.Arithmetic.Joint.WalkTrace
