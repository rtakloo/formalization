import QuadraticTwists.PairReduction
noncomputable section

/-! # The first moment with a moving Hecke index in §14 -/
namespace QuadraticTwists.Arithmetic.Sieve
open Finset Real Squarefree TraceError HarmonicBox Filter Topology

def shiftedLinear (B : Box) (s n : ℕ) (f : ℕ → ℝ) :=
  ∑ m, sharp B.p B.X m * (alpha B.J.D (ix B m) *
    ∑ b ∈ ((ix B m).gcd n).divisors, f (s*(ix B m/b*(n/b))))

theorem linear_entry (J : Instance) (P : Finset ℕ) (H : SecondStart.Hecke)
    {s m n : ℕ} (hs : 0 < s) (hm : 0 < m) (hn : 0 < n)
    (hc : s.Coprime m) (hd : s.Coprime n) :
    mean J.F (fun i => eigen J.F i s * (eigen J.F i m * eigen J.F i n) *
      (test J P i * central J i)) =
      ∑ b ∈ (m.gcd n).divisors, (testedMain J.D P (s*(m/b*(n/b))) +
        testedError J P (s*(m/b*(n/b)))) := by
  have hv : (m.divisors.filter (fun b => b ∣ n)) = (m.gcd n).divisors := by
    ext b
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,hm.ne',
      (Nat.gcd_pos_of_pos_left n hm).ne',ne_eq,not_false_eq_true,and_true]
  have he (i : Fin J.F.d) : eigen J.F i s * (eigen J.F i m * eigen J.F i n) =
      ∑ b ∈ (m.gcd n).divisors, eigen J.F i (s*(m/b*(n/b))) := by
    rw [H _ i m n hm hn,← sum_filter,hv,mul_sum]
    refine sum_congr rfl fun b hb => ?_
    obtain ⟨_,_,hr,hc'⟩ := SharpDiagonal.reduced hm hn hc hd hb
    exact (eigen_coprime H J.F i hs hr hc').symm
  simp only [testedError,add_sub_cancel,mean,he,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem moving_identity (B : Box) (H : SecondStart.Hecke)
    {s n : ℕ} (hs : LocalIndex B.P s) (hn : 0 < n) (hc : s.Coprime n) :
    mean B.J.F (fun i => eigen B.J.F i s * (B.value i * eigen B.J.F i n)) =
      (shiftedLinear B s n (testedMain B.J.D B.P) +
        shiftedLinear B s n (testedError B.J B.P)) / (2*B.normalizer) := by
  unfold shiftedLinear
  simp only [← sum_add_distrib, ← mul_add]
  simp_rw [fun m => (linear_entry B.J B.P H hs.1 (ix_pos B m) hn
    (local_index_coprime B m hs.2) hc).symm]
  simp only [Box.raw,mix,Box.atom,mean,central,← mul_div_assoc,div_mul_eq_mul_div,
    mul_sum,sum_mul,← sum_div]
  rw [sum_comm]
  refine congrArg (fun x : ℝ => x / (2*B.normalizer)) ?_
  exact sum_congr rfl fun m _ => sum_congr rfl fun i _ => by
    rw [monomial_eq B m H i]
    ring

theorem shifted_bound (B : Box) (hx : 1 ≤ B.X) {s n : ℕ}
    (hs : 0 < s) (hn : 0 < n) (hN : (n:ℝ) ≤ B.X^2)
    (f : ℕ → ℝ) {e : ℝ} (he : 0 ≤ e)
    (hf : ∀ r : ℕ, 0 < r → (r:ℝ) ≤ s*B.X^3 → |f r| ≤ e) :
    |shiftedLinear B s n f / (2*B.normalizer)| ≤ B.X^5 * e := by
  have hp := h_one B hx
  rw [abs_div,abs_of_pos (by linarith : 0 < 2*B.normalizer)]
  refine (div_le_self (abs_nonneg _) (by linarith : 1 ≤ 2*B.normalizer)).trans ?_
  unfold shiftedLinear
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [show B.X^5*e = B.X^3*(B.X^2*e) by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sharp_cost B hx) (by positivity))
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro m _
  rw [abs_mul]
  by_cases hz : sharp B.p B.X m = 0
  · simp [hz]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (FirstMoment.character _ _)).trans ?_
  let D := ((ix B m).gcd n).divisors
  have hD : D ⊆ Icc 1 n := by
    intro b hb
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hb,
      Nat.le_of_dvd hn (Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hb).1).2⟩
  have hcard : (D.card:ℝ) ≤ B.X^2 := by
    have hb := card_le_card hD
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hb
    exact (Nat.cast_le.mpr hb).trans hN
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ _b ∈ D, e) ?_ ?_)
  · refine sum_le_sum fun b hb => hf _ ?_ ?_
    · obtain ⟨hu,hv⟩ := Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hb).1
      have h := Nat.pos_of_mem_divisors hb
      exact Nat.mul_pos hs (Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (ix_pos B m) hu) h)
        (Nat.div_pos (Nat.le_of_dvd hn hv) h))
    · push_cast
      have hm := (Nat.cast_le (α:=ℝ)).mpr (Nat.div_le_self (ix B m) b)
      have hu := (Nat.cast_le (α:=ℝ)).mpr (Nat.div_le_self n b)
      rw [show B.X^3=B.X*B.X^2 by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hm.trans (sharp_support B m hz))
        (hu.trans hN) (by positivity) (by linarith)) (by positivity)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard he


/-- The exponent loss is arbitrary. The index n may include primes
larger than the mollifier length, and can go all the way to X². -/
theorem moving_uniform (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) {s : ℕ} (hs : LocalIndex P s)
    {δ a M A : ℝ} (hm : 0 < M) (ha : 0 < a) (hd : δ + 3*a < 1) (hA : 0 < A) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J →
      sign J.F J.D = 1 → (J.D.q:ℝ) ≤ M * K J ^ δ →
      ∀ n : ℕ, 0 < n → (n:ℝ) ≤ (K J ^ a)^2 → s.Coprime n →
      let B := box J P a
      |mean J.F (fun i => eigen J.F i s * (B.value i * eigen J.F i n)) -
        shiftedLinear B s n (testedMain J.D P) / (2*B.normalizer)| ≤ C*K J^(-A) := by
  have heta : 0 < (1-δ-3*a)/2 := by linarith
  obtain ⟨C,K₁,hC,ht⟩ := uniform_tested heta (show 0 < A+5*a by positivity) H hh
  let Q : ℕ := s * ∏ p ∈ P, p
  have hQ : 1 ≤ Q := Nat.mul_pos hs.1 (prod_pos (fun p h => (hp p h).pos))
  obtain ⟨K₂,h₂⟩ := eventually_atTop.mp (Cost.fit (δ := δ) (θ := 3*a/2)
    (z := 1-(1-δ-3*a)/2) hm (show 1 ≤ (Q:ℝ) by exact_mod_cast hQ)
    (show (0:ℝ) < 1 by norm_num) (by linarith))
  refine ⟨4^P.card*C,max K₁ K₂,by positivity,?_⟩
  intro J hk had hq n hn hN hc B
  have hk' := zero_lt_one.trans (weight_gt J)
  have hf := h₂ (K J) ((le_max_right _ _).trans hk) J.D.q (by exact_mod_cast J.D.positive) hq
  unfold Cost.radius at hf
  rw [Real.rpow_one,← Real.rpow_two,← Real.rpow_mul hk'.le,div_mul_cancel₀ _ (by norm_num),
    mul_comm (Q:ℝ),mul_comm (3:ℝ) a,Real.rpow_mul hk'.le,show (K J ^ a) ^ (3:ℝ) = (K J ^ a)^3 by norm_cast] at hf
  rw [mul_comm a (3:ℝ)] at hf
  have hsave : (K J^a)^5 * ((4:ℝ)^P.card * (C*K J^(-(A+5*a)))) =
      4^P.card*C*K J^(-A) := by
    rw [← Real.rpow_mul_natCast hk'.le]
    push_cast
    rw [← mul_assoc ((4:ℝ)^P.card),mul_left_comm,← Real.rpow_add hk']
    ring_nf
  change |mean B.J.F (fun i => eigen B.J.F i s * (B.value i * eigen B.J.F i n)) -
    shiftedLinear B s n (testedMain B.J.D B.P) / (2*B.normalizer)| ≤ _
  rw [moving_identity B hh hs hn hc,add_div,add_sub_cancel_left,← hsave]
  apply shifted_bound B (valid J P ha) hs.1 hn hN _ (by positivity)
  intro r hr hR
  apply ht J ((le_max_left _ _).trans hk) had P hp r hr
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hf
  dsimp only [Q]
  rw [Nat.cast_mul,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg _)).trans_eq
    (by dsimp [B,box]; ring)

end QuadraticTwists.Arithmetic.Sieve

namespace QuadraticTwists.Arithmetic.Joint
open Filter Topology Real Finset Sieve Projection TraceError DetectorIndex

variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

def coefficient (J : Instance) (P : Finset ℕ) (s n : ℕ) :=
  let B := box J P dl.a
  shiftedLinear B s n (testedMain J.D P) / (2*B.normalizer)

theorem coefficient_zero (J : Instance) (P : Finset ℕ)
    {s : ℕ} (hs : LocalIndex P s) (hne : s ≠ 1) (n : ℕ) :
    coefficient J P s n = 0 := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hne
  have hz (r : ℕ) : testedMain J.D P (s*r) = 0 := by
    rw [testedMain,if_neg]
    exact fun h => h p (hs.2 p hp hd) (dvd_mul_of_dvd_left hd _)
  simp only [coefficient,shiftedLinear,hz,sum_const_zero,mul_zero,zero_div]

/-- Only the coefficient at the unit local index needs a calculation.
There are no averages over cusp forms in this premise. -/
def FiniteProfile (J : ℕ → Instance) (P : Finset ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ a ∈ active (K (J k) ^ dl.a),
    |coefficient (J k) P 1 (idx a) - factorAt (K (J k) ^ dl.a) (J k).D a| ≤
      ε / √(idx a:ℝ)

theorem trace_profile (J : ℕ → Instance) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : ∀ k, (J k).D = (J 0).D) (hsig : ∀ k, sign (J k).F (J k).D = 1)
    {s : ℕ} (hs : LocalIndex P s) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ a ∈ active (K (J k) ^ dl.a),
      |mean (J k).F (fun i => eigen (J k).F i s * (V (J k) P i * eigen (J k).F i (idx a))) -
        coefficient (J k) P s (idx a)| ≤ ε / √(idx a:ℝ) := by
  have ht : 0 < dl.a := by linarith only [dl.pos,dl.lt]
  have hq : 0 < ((J 0).D.q:ℝ) := Nat.cast_pos.mpr (J 0).D.positive
  obtain ⟨C,K₀,hC,h⟩ := moving_uniform H hh P hp hs hq ht
    (by norm_num; linarith only [dl.pos,dl.lt] : (0:ℝ)+3*dl.a<1) (by norm_num : (0:ℝ)<2)
  have hl := (tendsto_rpow_atTop (show (0:ℝ)<1/100 by norm_num)).comp
    ((tendsto_rpow_atTop ht).comp hw)
  filter_upwards [hw.eventually (eventually_ge_atTop K₀),
    hw.eventually (eventually_ge_atTop (C/ε)),hl.eventually (eventually_gt_atTop (s:ℝ))]
    with k hk hε hsmall
  intro a ha
  have hx := weight_gt (J k)
  have hk' := zero_lt_one.trans hx
  have hX := one_lt_rpow hx ht
  obtain ⟨hn,hn'⟩ := range_bound hX ha
  have hc := DetectorIndex.coprime hX hs.1 hsmall ha
  have hq' : ((J k).D.q:ℝ) ≤ (J 0).D.q * K (J k) ^ (0:ℝ) := by
    rw [hd k,rpow_zero,mul_one]
  refine (h _ hk (hsig k) hq' _ hn hn' hc).trans ?_
  have hb : √(idx a:ℝ) ≤ K (J k) := (sqrt_le_iff.mpr
    ⟨(by linarith : 0 ≤ K (J k)^dl.a),hn'⟩).trans (rpow_le_self_of_one_le hx.le (by linarith only [dl.pos,dl.lt]))
  rw [rpow_neg hk'.le,rpow_two,← div_eq_mul_inv]
  refine (div_le_div_iff₀ (by positivity) (sqrt_pos_of_pos (Nat.cast_pos.mpr hn))).mpr ?_
  rw [sq,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hb hC.le).trans
    (mul_le_mul_of_nonneg_right (by rw [mul_comm]; exact (div_le_iff₀ he).mp hε) hk'.le)

end QuadraticTwists.Arithmetic.Joint

/-! # Summing the moving-index comparison in §14

The support grows with the weight. The relevant norm on its errors
is the square sum, with a sufficient uniform criterion at scale 1/√n.
-/
namespace QuadraticTwists.Arithmetic.Joint
open Filter Topology Real Finset Sieve Projection TraceError DetectorIndex
open scoped Classical

def band (X : ℝ) := (primes (X^2)).filter fun p => 1/100 ≤ time X p

theorem band_mass (E : PrimeEstimates) :
    ∀ᶠ X : ℝ in atTop, (∑ p ∈ band X, 1/(p:ℝ)) ≤ 300 := by
  obtain ⟨M,hM,_⟩ := E
  filter_upwards [eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop M)] with X hx hm
  have hl := log_pos hx
  have hu := hM.2 (X^2) (one_le_pow₀ hx.le)
  rw [log_pow] at hu
  push_cast at hu
  apply le_of_mul_le_mul_right _ hl
  calc
    _ ≤ 100 * ∑ p ∈ band X, PrimeSum.a p := by
      rw [sum_mul,mul_sum]
      refine sum_le_sum fun p h => ?_
      obtain ⟨hp,ht⟩ := mem_filter.mp h
      have h₁ := (le_div_iff₀ hl).mp ht
      have hp' := (PrimeSum.prime_bounds hp).1
      have hp₀ : 0 < (p:ℝ) := by linarith
      unfold PrimeSum.a
      field_simp
      exact div_le_div_of_nonneg_right (by linarith) hp₀.le
    _ ≤ 100 * PrimeSum.A (X^2) :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) fun p hp _ => (PrimeSum.a_bounds hp).1) (by norm_num)
    _ ≤ _ := by linarith [abs_le.mp hu]

theorem active_mass (E : PrimeEstimates) :
    ∀ᶠ X : ℝ in atTop, (∑ a ∈ active X, 1/(idx a:ℝ)) ≤ 90300 := by
  filter_upwards [band_mass E] with X hX
  let S := band X
  have hsub : active X ⊆ S.disjSum (S ×ˢ S) := by
    rintro (p|⟨p,r⟩) h
    · simp only [active,inl_mem_disjSum,mem_filter] at h
      exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨h.1,h.2.1⟩)
    · simp only [active,inr_mem_disjSum,mem_filter,mem_product] at h
      obtain ⟨h₁,h₂,_⟩ := support h.2
      exact inr_mem_disjSum.mpr (mem_product.mpr
        ⟨mem_filter.mpr ⟨h.1.1,h₁⟩,mem_filter.mpr ⟨h.1.2,h₁.trans h₂.le⟩⟩)
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  have h₀ : 0 ≤ ∑ p ∈ S, 1/(p:ℝ) := sum_nonneg fun _ _ => by positivity
  have h := add_le_add hX (mul_self_le_mul_self h₀ hX)
  simp only [sum_disj_sum,sum_product,idx,Nat.cast_mul]
  simpa only [S, sum_mul,mul_sum, one_div,mul_inv_rev,mul_comm,
    show (300:ℝ)+300*300=90300 by norm_num] using h

variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

def gap (J : Instance) (P : Finset ℕ) (s : ℕ) (a : Ix) :=
  mean J.F (fun i => eigen J.F i s * (V J P i * eigen J.F i (idx a))) -
    if s = 1 then factorAt (K J ^ dl.a) J.D a else 0

def energy (J : Instance) (P : Finset ℕ) (s : ℕ) :=
  ∑ a ∈ active (K J ^ dl.a), gap J P s a ^ 2

def SmallEnergy (J : ℕ → Instance) (P : Finset ℕ) : Prop :=
  ∀ s : ℕ, LocalIndex P s → Tendsto (fun k => energy (J k) P s) atTop (𝓝 0)

def UniformProfile (J : ℕ → Instance) (P : Finset ℕ) : Prop :=
  ∀ s : ℕ, LocalIndex P s → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k in atTop, ∀ a ∈ active (K (J k) ^ dl.a),
      |gap (J k) P s a| ≤ ε / √(idx a:ℝ)

theorem energy_at (J : ℕ → Instance) (P : Finset ℕ)
    (E : PrimeEstimates) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (s : ℕ) (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ a ∈ active (K (J k) ^ dl.a),
      |gap (J k) P s a| ≤ ε / √(idx a:ℝ)) :
    Tendsto (fun k => energy (J k) P s) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_atTop (show 0 < dl.a by linarith only [dl.pos,dl.lt])).comp hw
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  let ε := √(δ / 100000)
  have he : 0 < ε := by unfold ε; positivity
  filter_upwards [h ε he,ht.eventually (active_mass E)] with k hk hm
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ energy (J k) P s from
    sum_nonneg fun _ _ => sq_nonneg _)]
  refine lt_of_le_of_lt ?_ (show ε^2 * 90300 < δ by
    rw [show ε^2 = δ / 100000 from Real.sq_sqrt (by positivity)]
    linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (sq_nonneg ε))
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  have hb := pow_le_pow_left₀ (abs_nonneg _) (hk a ha) 2
  rw [sq_abs,div_pow,Real.sq_sqrt (Nat.cast_nonneg (idx a))] at hb
  exact hb.trans_eq (by ring)

theorem energy_of_uniform (J : ℕ → Instance) (P : Finset ℕ)
    (E : PrimeEstimates) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (h : UniformProfile J P) : SmallEnergy J P :=
  fun s hs => energy_at J P E hw s (h s hs)

theorem compare_square (J : Instance) (P : Finset ℕ) (D : Twist) (s : ℕ) :
    (mean J.F (fun i => eigen J.F i s * (V J P i * UAt J D i)) -
      (if s = 1 then scalar J J.D D else 0))^2 ≤ energy J P s * scalar J D D := by
  let X := K J ^ dl.a
  have h : mean J.F (fun i => eigen J.F i s * (V J P i * UAt J D i)) -
      (if s = 1 then scalar J J.D D else 0) =
      ∑ a ∈ active X, gap J P s a * factorAt X D a := by
    simp only [detector_expansion,scalar_expansion,gap,sub_mul,sum_sub_distrib,
      mean,mul_sum,sum_mul,X]
    rw [sum_comm]
    congr 1
    · exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring
    · split <;> simp_all
  rw [h,scalar_expansion]
  simpa only [energy,X, sq] using
    (sum_mul_sq_le_sq_mul_sq (active X) (gap J P s) (factorAt X D))


theorem correlation (J : ℕ → Instance) (P : Finset ℕ) (D Y : Twist)
    (hD : ∀ k, (J k).D = D) (E : PrimeEstimates)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    {z : ℝ} (hz : z^2 = z) (hu : WindowMoments D Y z)
    (h : SmallEnergy J P) (s : ℕ) (hs : LocalIndex P s) :
    Tendsto (fun k => mean (J k).F (fun i => eigen (J k).F i s *
      (V (J k) P i * UAt (J k) Y i))) atTop (𝓝 (if s=1 then z*c else 0)) := by
  let m := fun k => if s=1 then scalar (J k) D Y else 0
  have hm : Tendsto m atTop (𝓝 (if s=1 then z*c else 0)) := by
    by_cases he : s=1
    · simpa only [m,if_pos he] using scalar_limit J D Y hw hz hu
    · simp only [m,if_neg he]
      exact tendsto_const_nhds
  have ht := ((h s hs).mul (scalar_limit J Y Y hw (by norm_num : (1:ℝ)^2=1)
    (self_windows Y E))).sqrt
  rw [zero_mul,sqrt_zero] at ht
  have hdiff : Tendsto (fun k => mean (J k).F (fun i => eigen (J k).F i s *
      (V (J k) P i * UAt (J k) Y i)) - m k) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun k => ?_) ht
    have hc := compare_square (J k) P Y s
    rw [hD k] at hc
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    exact sqrt_le_sqrt hc
  simpa only [sub_add_cancel,zero_add] using hdiff.add hm

theorem correlations_of_energy (R : ℕ → Pair) (E : PrimeEstimates)
    (d : MixedInput.AdditiveDavenport)
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (h₁ : ∀ k, (R k).D₁ = (R 0).D₁) (h₂ : ∀ k, (R k).D₂ = (R 0).D₂)
    (P : Finset ℕ) (hl : SmallEnergy (left R) P) (hr : SmallEnergy (right R) P) :
    DetectorCorrelations R P := by
  have hxy := pair_windows (R 0) d
  have hyx : WindowMoments (R 0).D₂ (R 0).D₁ 0 :=
    pair_windows (MixedTrace.swap (R 0)) d
  constructor
  · intro s hs
    have ht := correlation (left R) P (R 0).D₁ (R 0).D₁ h₁ E hw
      (by norm_num : (1:ℝ)^2=1) (self_windows _ E) hl s hs
    rw [one_mul] at ht
    exact ht.congr fun k => by
      rw [← h₁ k]
      rfl
  · intro s hs
    have ht := correlation (left R) P (R 0).D₁ (R 0).D₂ h₁ E hw
      (by norm_num : (0:ℝ)^2=0) hxy hl s hs
    rw [zero_mul] at ht
    exact ht.congr fun k => by
      rw [← h₂ k]
      rfl
  · intro s hs
    have ht := correlation (right R) P (R 0).D₂ (R 0).D₁ h₂ E hw
      (by norm_num : (0:ℝ)^2=0) hyx hr s hs
    rw [zero_mul] at ht
    exact ht.congr fun k => by
      rw [← h₁ k]
      rfl
  · intro s hs
    have ht := correlation (right R) P (R 0).D₂ (R 0).D₂ h₂ E hw
      (by norm_num : (1:ℝ)^2=1) (self_windows _ E) hr s hs
    rw [one_mul] at ht
    exact ht.congr fun k => by
      rw [← h₂ k]
      rfl

end QuadraticTwists.Arithmetic.Joint
namespace QuadraticTwists.Arithmetic.Joint
open Filter Topology Real Finset Sieve Projection TraceError DetectorIndex

variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

/-- All nonconstant local Hecke components in (14.3) vanish.
This holds for any fixed twist Y in the detector. -/
theorem nonconstant_correlation (J : ℕ → Instance) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (E : PrimeEstimates)
    (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : ∀ k, (J k).D = (J 0).D) (hsig : ∀ k, sign (J k).F (J k).D = 1)
    {s : ℕ} (hs : LocalIndex P s) (hne : s ≠ 1) (Y : Twist) :
    Tendsto (fun k => mean (J k).F (fun i => eigen (J k).F i s *
      (V (J k) P i * UAt (J k) Y i))) atTop (𝓝 0) := by
  have hu : Tendsto (fun k => energy (J k) P s) atTop (𝓝 0) := by
    refine energy_at J P E hw s ?_
    intro ε he
    filter_upwards [trace_profile J P hp H hh hw hd hsig hs ε he] with k hk
    intro a ha
    simpa only [gap,if_neg hne,coefficient_zero _ _ hs hne] using hk a ha
  have ht := (hu.mul (scalar_limit J Y Y hw (by norm_num : (1:ℝ)^2=1)
    (self_windows Y E))).sqrt
  rw [zero_mul,sqrt_zero] at ht
  refine squeeze_zero_norm' (Eventually.of_forall fun k => ?_) ht
  have hc := compare_square (J k) P Y s
  rw [if_neg hne,sub_zero] at hc
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  exact sqrt_le_sqrt hc

end QuadraticTwists.Arithmetic.Joint
namespace QuadraticTwists.Arithmetic.Joint
open Filter Topology Real Finset Sieve Projection TraceError DetectorIndex Transfer

section
variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

theorem finite_to_energy (J : ℕ → Instance) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (E : PrimeEstimates)
    (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : ∀ k, (J k).D = (J 0).D) (hsig : ∀ k, sign (J k).F (J k).D = 1)
    (h : FiniteProfile J P) : SmallEnergy J P := by
  apply energy_of_uniform J P E hw
  intro s hs ε he
  have he' : 0 < ε/2 := by positivity
  filter_upwards [trace_profile J P hp H hh hw hd hsig hs _ he',h _ he'] with k ht hf
  intro a ha
  unfold gap
  by_cases h1 : s = 1
  · subst s
    rw [if_pos rfl]
    exact (abs_sub_le _ _ _).trans ((add_le_add (ht a ha) (hf a ha)).trans_eq (by ring))
  · have hh' := ht a ha
    rw [coefficient_zero _ _ hs h1] at hh'
    rw [if_neg h1]
    exact hh'.trans (div_le_div_of_nonneg_right (by linarith) (sqrt_nonneg _))

end

/-- For the specified pair, only the unit-index finite profile and the
higher moment bounds remain beyond the general analytic inputs. -/

theorem pair_of_finite_profiles (R : ℕ → Pair) (E : PrimeEstimates)
    (H : SquareTrace.External) (F : Active.Fourier)
    (T : Inputs (fun k => (R k).F)) (D : Ramanujan)
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (h₁ : ∀ k, (R k).D₁ = (R 0).D₁) (h₂ : ∀ k, (R k).D₂ = (R 0).D₂)
    (d : MixedInput.AdditiveDavenport)
    (hf : ∀ j : ℕ, 0 < j → FiniteProfile (left R) (jointPlaces (R 0) j) ∧
      FiniteProfile (right R) (jointPlaces (R 0) j))
    (hp : ∀ j : ℕ, 0 < j → DetectorPowers (left R) (jointPlaces (R 0) j) ∧
      DetectorPowers (right R) (jointPlaces (R 0) j)) :
    BothProbabilities R (fun k => (R k).simultaneous) ∧
      ∀ ε : ℝ, 0 < ε → BothProbabilities R (fun k => pairSize (R k) ε) := by
  refine pair_of_detector_bounds R E H F T D hw h₁ h₂ d ?_ hp
  intro j hj
  exact correlations_of_energy R E d hw h₁ h₂ _
    (finite_to_energy (left R) _ (jointPlaces_prime _ _) E H.first H.hecke hw h₁
      (fun k => (R k).admissible₁) (hf j hj).1)
    (finite_to_energy (right R) _ (jointPlaces_prime _ _) E H.first H.hecke hw h₂
      (fun k => (R k).admissible₂) (hf j hj).2)

end QuadraticTwists.Arithmetic.Joint
