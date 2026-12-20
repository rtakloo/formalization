import QuadraticTwists.RankMixedAFE

/-! # The diagonal of the differentiated pair expansion

In the double series of `RankMixedAFE.pair_series` an atom contributes to
the diagonal when a reduced index equals the trace index, that is when
`m = b·u`, `n = b·v` with `u·v = r`.  Such a representation is unique:
multiplying the two equations gives `b²r`, so `b` is determined, and then
so are `u` and `v`.  The diagonal part of the series is therefore a sum
over the divisor pairs of `r` and a single free variable, which is the
shape of the manuscript's display in §21.1.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankMixed
open Real Filter Finset Sieve Aggregate TraceError Joint.LogTilt.RankProfile
open RankFirst

/-- **The diagonal representation is unique.**  Two representations of
the same pair with the same product share the free variable. -/
theorem pair_inj {r b b' u v u' v' : ℕ} (hr : 0 < r)
    (huv : u*v = r) (huv' : u'*v' = r) (h1 : b*u = b'*u') (h2 : b*v = b'*v') :
    b = b' := by
  have hsq : b*b*(u*v) = b'*b'*(u'*v') := by
    calc b*b*(u*v) = (b*u)*(b*v) := by ring
      _ = (b'*u')*(b'*v') := by rw [h1,h2]
      _ = b'*b'*(u'*v') := by ring
  rw [huv,huv'] at hsq
  exact Nat.mul_self_inj.mp (Nat.eq_of_mul_eq_mul_right hr hsq)

/-- The three parts of a diagonal representation are determined. -/
theorem pair_inj_all {r b b' u v u' v' : ℕ} (hr : 0 < r) (hb : 0 < b)
    (huv : u*v = r) (huv' : u'*v' = r) (h1 : b*u = b'*u') (h2 : b*v = b'*v') :
    b = b' ∧ u = u' ∧ v = v' := by
  have hb' := pair_inj hr huv huv' h1 h2
  subst hb'
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hb h1, Nat.eq_of_mul_eq_mul_left hb h2⟩

/-- **The diagonal condition.**  A divisor `b` of both indices reduces
them to the trace index exactly when the pair is `b` times a divisor pair
of that index. -/
theorem diagonal_mem {r b m n : ℕ} (hr : 0 < r) (hb : 0 < b) :
    (b ∣ m ∧ b ∣ n ∧ m/b*(n/b) = r)
      ↔ ∃ p ∈ r.divisorsAntidiagonal, m = b*p.1 ∧ n = b*p.2 := by
  constructor
  · rintro ⟨hm,hn,hr'⟩
    refine ⟨(m/b,n/b),Nat.mem_divisorsAntidiagonal.mpr ⟨hr',hr.ne'⟩,?_,?_⟩
    · rw [Nat.mul_div_cancel' hm]
    · rw [Nat.mul_div_cancel' hn]
  · rintro ⟨p,hp,rfl,rfl⟩
    obtain ⟨hprod,_⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    exact ⟨Dvd.intro _ rfl, Dvd.intro _ rfl, by
      rw [Nat.mul_div_cancel_left _ hb, Nat.mul_div_cancel_left _ hb]; exact hprod⟩

/-- At most one divisor of the first index reduces the pair to the trace
index. -/
theorem diagonal_subsingleton {r m n : ℕ} (hr : 0 < r) {b b' : ℕ}
    (hb : 0 < b) (hb' : 0 < b')
    (h : b ∣ m ∧ b ∣ n ∧ m/b*(n/b) = r) (h' : b' ∣ m ∧ b' ∣ n ∧ m/b'*(n/b') = r) :
    b = b' := by
  obtain ⟨p,hp,hm,hn⟩ := (diagonal_mem hr hb).mp h
  obtain ⟨p',hp',hm',hn'⟩ := (diagonal_mem hr hb').mp h'
  exact pair_inj hr (Nat.mem_divisorsAntidiagonal.mp hp).1
    (Nat.mem_divisorsAntidiagonal.mp hp').1 (hm.symm.trans hm') (hn.symm.trans hn')

/-- The diagonal weight of a pair of indices: the number of divisors of
the first index that reduce the pair to the trace index. -/
def diagWeight (r m n : ℕ) : ℝ :=
  ∑ b ∈ m.divisors, if b ∣ n ∧ m/b*(n/b) = r then (1:ℝ) else 0

/-- **The diagonal weight is an indicator.**  By uniqueness it is one
when the pair is diagonal and zero otherwise. -/
theorem diagonal_indicator {r m n : ℕ} (hr : 0 < r) :
    diagWeight r m n
      = if ∃ b ∈ m.divisors, b ∣ n ∧ m/b*(n/b) = r then (1:ℝ) else 0 := by
  classical
  rw [diagWeight, Finset.sum_boole]
  by_cases h : ∃ b ∈ m.divisors, b ∣ n ∧ m/b*(n/b) = r
  · rw [if_pos h]
    have hne : (m.divisors.filter (fun b => b ∣ n ∧ m/b*(n/b) = r)).Nonempty := by
      obtain ⟨b,hb,h2⟩ := h
      exact ⟨b, Finset.mem_filter.mpr ⟨hb,h2⟩⟩
    have hle : (m.divisors.filter (fun b => b ∣ n ∧ m/b*(n/b) = r)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun b hb b' hb' => ?_
      obtain ⟨hbm,hb2⟩ := Finset.mem_filter.mp hb
      obtain ⟨hbm',hb2'⟩ := Finset.mem_filter.mp hb'
      exact diagonal_subsingleton hr (Nat.pos_of_mem_divisors hbm)
        (Nat.pos_of_mem_divisors hbm')
        ⟨(Nat.mem_divisors.mp hbm).1, hb2.1, hb2.2⟩
        ⟨(Nat.mem_divisors.mp hbm').1, hb2'.1, hb2'.2⟩
    rw [le_antisymm hle (Finset.card_pos.mpr hne)]
    norm_num
  · rw [if_neg h]
    have hemp : (m.divisors.filter (fun b => b ∣ n ∧ m/b*(n/b) = r)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro b hb h2
      exact h ⟨b,hb,h2⟩
    rw [hemp]
    norm_num

/-- **The diagonal of the double series.**  Summing the diagonal weights
against any pair of coefficient sequences is a sum over the divisor pairs
of the trace index and one free variable, which is the shape of the
manuscript's display. -/
theorem diagonal_series {F G : ℕ → ℝ} (hF0 : F 0 = 0) {r : ℕ} (hr : 0 < r)
    (hs : ∀ q ∈ r.divisorsAntidiagonal,
      Summable (fun b : ℕ => F (b*q.1) * G (b*q.2))) :
    HasSum (fun p : ℕ × ℕ => F p.1 * G p.2 * diagWeight r p.1 p.2)
      (∑ q ∈ r.divisorsAntidiagonal, ∑' b : ℕ, F (b*q.1) * G (b*q.2)) := by
  classical
  set f : ℕ × ℕ → (ℕ × ℕ) → ℝ := fun q p =>
    if ∃ b : ℕ, p = (b*q.1, b*q.2) then F p.1 * G p.2 else 0 with hf
  have hpos : ∀ q ∈ r.divisorsAntidiagonal, 0 < q.1 ∧ 0 < q.2 := by
    intro q hq
    obtain ⟨hprod,_⟩ := Nat.mem_divisorsAntidiagonal.mp hq
    constructor
    · rcases Nat.eq_zero_or_pos q.1 with h | h
      · rw [h, zero_mul] at hprod; omega
      · exact h
    · rcases Nat.eq_zero_or_pos q.2 with h | h
      · rw [h, mul_zero] at hprod; omega
      · exact h
  have hinj : ∀ q ∈ r.divisorsAntidiagonal,
      Function.Injective (fun b : ℕ => (b*q.1, b*q.2)) := by
    intro q hq b b' hbb
    exact Nat.eq_of_mul_eq_mul_right (hpos q hq).1 (congrArg Prod.fst hbb)
  have hq_sum : ∀ q ∈ r.divisorsAntidiagonal,
      HasSum (f q) (∑' b : ℕ, F (b*q.1) * G (b*q.2)) := by
    intro q hq
    have hzero : ∀ p ∉ Set.range (fun b : ℕ => (b*q.1, b*q.2)), f q p = 0 := by
      intro p hp
      simp only [hf]
      refine if_neg ?_
      rintro ⟨b, rfl⟩
      exact hp ⟨b, rfl⟩
    rw [← (hinj q hq).hasSum_iff hzero]
    have hcomp : (f q ∘ fun b : ℕ => (b*q.1, b*q.2))
        = fun b : ℕ => F (b*q.1) * G (b*q.2) := by
      funext b
      simp only [hf, Function.comp_apply]
      rw [if_pos ⟨b, rfl⟩]
    rw [hcomp]
    exact (hs q hq).hasSum
  have hsum := hasSum_sum (s := r.divisorsAntidiagonal) hq_sum
  have hfun : (fun p : ℕ × ℕ => ∑ q ∈ r.divisorsAntidiagonal, f q p)
      = fun p : ℕ × ℕ => F p.1 * G p.2 * diagWeight r p.1 p.2 := by
    funext p
    by_cases hp : p = (0,0)
    · subst hp
      have h1 : ∀ q ∈ r.divisorsAntidiagonal, f q ((0:ℕ),(0:ℕ)) = 0 := by
        intro q _
        simp only [hf]
        split_ifs with hc
        · simp [hF0]
        · rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_const_zero]
      simp [hF0]
    · by_cases hc : ∃ q ∈ r.divisorsAntidiagonal, ∃ b : ℕ, p = (b*q.1, b*q.2)
      · obtain ⟨q₀, hq₀, b₀, hb₀⟩ := hc
        have hm : p.1 = b₀*q₀.1 := congrArg Prod.fst hb₀
        have hn : p.2 = b₀*q₀.2 := congrArg Prod.snd hb₀
        have hb₀pos : 0 < b₀ := by
          rcases Nat.eq_zero_or_pos b₀ with h | h
          · exfalso; apply hp; rw [hb₀, h]; simp
          · exact h
        have huniq : ∀ q ∈ r.divisorsAntidiagonal, q ≠ q₀ → f q p = 0 := by
          intro q hq hne
          simp only [hf]
          refine if_neg ?_
          rintro ⟨b, hb⟩
          have hbpos : 0 < b := by
            rcases Nat.eq_zero_or_pos b with h | h
            · exfalso; apply hp; rw [hb, h]; simp
            · exact h
          have hpair := hb.symm.trans hb₀
          have h1 : b*q.1 = b₀*q₀.1 := congrArg Prod.fst hpair
          have h2 : b*q.2 = b₀*q₀.2 := congrArg Prod.snd hpair
          obtain ⟨-, h3, h4⟩ := pair_inj_all hr hbpos
            (Nat.mem_divisorsAntidiagonal.mp hq).1
            (Nat.mem_divisorsAntidiagonal.mp hq₀).1 h1 h2
          exact hne (Prod.ext h3 h4)
        have hmpos : 0 < p.1 := by
          rw [hm]
          exact Nat.mul_pos hb₀pos (hpos q₀ hq₀).1
        have hdiv : b₀ ∈ p.1.divisors ∧ b₀ ∣ p.2 ∧ p.1/b₀*(p.2/b₀) = r := by
          refine ⟨Nat.mem_divisors.mpr ⟨⟨q₀.1, hm⟩, hmpos.ne'⟩, ⟨q₀.2, hn⟩, ?_⟩
          rw [hm, hn, Nat.mul_div_cancel_left _ hb₀pos,
            Nat.mul_div_cancel_left _ hb₀pos]
          exact (Nat.mem_divisorsAntidiagonal.mp hq₀).1
        have hval : f q₀ p = F p.1 * G p.2 := by
          simp only [hf]
          exact if_pos ⟨b₀, hb₀⟩
        rw [Finset.sum_eq_single_of_mem q₀ hq₀ huniq, hval, diagonal_indicator hr,
          if_pos ⟨b₀, hdiv.1, hdiv.2.1, hdiv.2.2⟩, mul_one]
      · push_neg at hc
        have h1 : ∀ q ∈ r.divisorsAntidiagonal, f q p = 0 := by
          intro q hq
          simp only [hf]
          refine if_neg ?_
          rintro ⟨b, hb⟩
          exact hc q hq b hb
        have h2 : ¬ ∃ b ∈ p.1.divisors, b ∣ p.2 ∧ p.1/b*(p.2/b) = r := by
          rintro ⟨b, hb, hbn, hbr⟩
          obtain ⟨q, hq, hm, hn⟩ := (diagonal_mem hr (Nat.pos_of_mem_divisors hb)).mp
            ⟨(Nat.mem_divisors.mp hb).1, hbn, hbr⟩
          exact hc q hq b (Prod.ext hm hn)
        rw [Finset.sum_congr rfl h1, Finset.sum_const_zero, diagonal_indicator hr,
          if_neg h2, mul_zero]
  rw [← hfun]
  exact hsum

/-- **The atoms split.**  Each reduced atom of the double series is its
diagonal indicator plus the first-moment off-diagonal term. -/
theorem triple_split (H : SecondStart.Hecke) (J : Instance) (r m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) :
    tripleTrace J r m n
      = (∑ b ∈ m.divisors, if b ∣ n ∧ m/b*(n/b) = r then (1:ℝ) else 0)
        + ∑ b ∈ m.divisors, if b ∣ n then off J r (m/b*(n/b)) else 0 := by
  rw [triple_hecke H J r m n hm hn, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b ∣ n
  · by_cases he : m/b*(n/b) = r
    · simp only [hb, he, and_self, if_true, off, if_pos he]
      ring
    · simp only [hb, he, and_false, if_true, if_false, off, if_neg he]
      ring
  · simp [hb]

/-- The off-diagonal weight of a pair of indices. -/
def offWeight (J : Instance) (r m n : ℕ) : ℝ :=
  ∑ b ∈ m.divisors, if b ∣ n then off J r (m/b*(n/b)) else 0

theorem coeffV_zero (J : Instance) (V : ℕ → ℝ) : coeffV J V 0 = 0 := by
  simp [coeffV, alpha]

/-- `triple_split` in the two weights. -/
theorem triple_split_weights (H : SecondStart.Hecke) (J : Instance) (r m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) :
    tripleTrace J r m n = diagWeight r m n + offWeight J r m n :=
  triple_split H J r m n hm hn

/-- **The diagonal factors.**  The twist character of the two divisors
multiplies to the one at the trace index, so the diagonal of the double
series carries the factor `4·α(r)` of the manuscript's display. -/
theorem diagonal_factor {J : Instance} {V W : ℕ → ℝ} {r : ℕ}
    (hr : 0 < r) :
    (∑ q ∈ r.divisorsAntidiagonal, ∑' b : ℕ, coeffV J V (b*q.1) * coeffV J W (b*q.2))
      = 4 * alpha J.D r * ∑ q ∈ r.divisorsAntidiagonal,
          ∑' b : ℕ, alpha J.D b ^ 2 * (V (b*q.1) * W (b*q.2)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hprod := (Nat.mem_divisorsAntidiagonal.mp hq).1
  have hval : ∀ b : ℕ, coeffV J V (b*q.1) * coeffV J W (b*q.2)
      = 4 * alpha J.D r * (alpha J.D b ^ 2 * (V (b*q.1) * W (b*q.2))) := by
    intro b
    rw [coeffV, coeffV, SecondStart.alpha_mul, SecondStart.alpha_mul, ← hprod,
      SecondStart.alpha_mul]
    ring
  rw [tsum_congr hval, tsum_mul_left]

variable {J : Instance} {j l : ℕ} {V W : ℕ → ℝ} {η A M C : ℝ}

/-- The coefficients of the double series are bounded by the weight
bound of the data. -/
theorem coeffV_le {X : ℕ → ℝ} (htw : ∀ n : ℕ, |alpha J.D n| ≤ 1)
    (hb : ∀ n : ℕ, 0 < n → |X n| ≤ C * ((K J*J.D.q)/n)^2) {c : ℕ} (hc : 0 < c) :
    |coeffV J X c| ≤ 2*C*((K J*(J.D.q:ℝ))/c)^2 := by
  rw [coeffV, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h1 : 2 * |alpha J.D c| ≤ 2 := mul_le_of_le_one_right (by norm_num) (htw c)
  have h2 := hb c hc
  calc 2 * |alpha J.D c| * |X c| ≤ 2 * (C * ((K J*(J.D.q:ℝ))/c)^2) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    _ = 2*C*((K J*(J.D.q:ℝ))/c)^2 := by ring

/-- **The diagonal series converges.**  On a divisor pair the terms of
the inner series decay like the fourth power of the free variable. -/
theorem diag_summable (H₁ : Data J j V η A M C) (H₂ : Data J l W η A M C)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    Summable (fun b : ℕ => coeffV J V (b*u) * coeffV J W (b*v)) := by
  have hk : (0:ℝ) < K J := lt_trans zero_lt_one (weight_gt J)
  have hq : (0:ℝ) < (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  have hu' : (0:ℝ) < (u:ℝ) := by exact_mod_cast hu
  have hv' : (0:ℝ) < (v:ℝ) := by exact_mod_cast hv
  have hC : 0 ≤ C := by
    have h := H₁.full 1 1 (by norm_num) (by exact_mod_cast (weight_gt J).le) one_pos
    simp only [Nat.cast_one, Real.sqrt_one, mul_one] at h
    exact le_trans (abs_nonneg _) h
  set Cst := 4*C^2*(K J*(J.D.q:ℝ))^4/((u:ℝ)^2*(v:ℝ)^2) with hCst
  have hCst0 : 0 ≤ Cst := by
    rw [hCst]; positivity
  refine Summable.of_norm_bounded (fun b : ℕ => Cst * (1/(b:ℝ)^4)) ?_ ?_
  · exact (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left Cst
  · intro b
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      simp [coeffV_zero, hCst0]
    · have hb' : (0:ℝ) < (b:ℝ) := by exact_mod_cast hb
      have hmu : 0 < b*u := Nat.mul_pos hb hu
      have hmv : 0 < b*v := Nat.mul_pos hb hv
      have h1 := coeffV_le H₁.twist H₁.bounded hmu
      have h2 := coeffV_le H₂.twist H₂.bounded hmv
      calc ‖coeffV J V (b*u) * coeffV J W (b*v)‖
          = |coeffV J V (b*u)| * |coeffV J W (b*v)| := by
            rw [Real.norm_eq_abs, abs_mul]
        _ ≤ (2*C*((K J*(J.D.q:ℝ))/((b*u : ℕ):ℝ))^2)
              * (2*C*((K J*(J.D.q:ℝ))/((b*v : ℕ):ℝ))^2) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = Cst * (1/(b:ℝ)^4) := by
            rw [hCst]
            push_cast
            field_simp
            ring

/-- **The mixed trace splits.**  Given the two approximate functional
equations, the mixed trace is the finite model of the manuscript's
display -- the divisor pairs of the trace index against one free variable,
with the factor `4·α(r)` -- plus the off-diagonal series. -/
theorem pair_decomposition (H : SecondStart.Hecke) (H₁ : Data J j V η A M C)
    (H₂ : Data J l W η A M C) {r : ℕ} (hr : 0 < r)
    (hdiag : ∀ q ∈ r.divisorsAntidiagonal,
      Summable (fun b : ℕ => coeffV J V (b*q.1) * coeffV J W (b*q.2)))
    (hoff : Summable (fun p : ℕ × ℕ =>
      coeffV J V p.1 * coeffV J W p.2 * offWeight J r p.1 p.2)) :
    tracePair J (value J j) (value J l) r
      = 4 * alpha J.D r * (∑ q ∈ r.divisorsAntidiagonal,
          ∑' b : ℕ, alpha J.D b ^ 2 * (V (b*q.1) * W (b*q.2)))
        + ∑' p : ℕ × ℕ, coeffV J V p.1 * coeffV J W p.2 * offWeight J r p.1 p.2 := by
  classical
  have hsplit : ∀ p : ℕ × ℕ,
      coeffV J V p.1 * coeffV J W p.2 * diagWeight r p.1 p.2
        + coeffV J V p.1 * coeffV J W p.2 * offWeight J r p.1 p.2
        = coeffV J V p.1 * coeffV J W p.2 * tripleTrace J r p.1 p.2 := by
    intro p
    rcases Nat.eq_zero_or_pos p.1 with h1 | h1
    · rw [h1, coeffV_zero]
      ring
    · rcases Nat.eq_zero_or_pos p.2 with h2 | h2
      · rw [h2, coeffV_zero]
        ring
      · rw [triple_split_weights H J r p.1 p.2 h1 h2]
        ring
  have hdiagsum := diagonal_series (F := coeffV J V) (G := coeffV J W)
    (coeffV_zero J V) hr hdiag
  have hsum := hdiagsum.add hoff.hasSum
  rw [funext hsplit] at hsum
  rw [(pair_series H₁ H₂ r).unique hsum, diagonal_factor hr]

/-- **The mixed trace splits, with the diagonal convergence supplied.**
Only the convergence of the off-diagonal series is left as a hypothesis;
the manuscript supplies it with the aggregate estimate. -/
theorem pair_split_off (H : SecondStart.Hecke) (H₁ : Data J j V η A M C)
    (H₂ : Data J l W η A M C) {r : ℕ} (hr : 0 < r)
    (hoff : Summable (fun p : ℕ × ℕ =>
      coeffV J V p.1 * coeffV J W p.2 * offWeight J r p.1 p.2)) :
    tracePair J (value J j) (value J l) r
      = 4 * alpha J.D r * (∑ q ∈ r.divisorsAntidiagonal,
          ∑' b : ℕ, alpha J.D b ^ 2 * (V (b*q.1) * W (b*q.2)))
        + ∑' p : ℕ × ℕ, coeffV J V p.1 * coeffV J W p.2 * offWeight J r p.1 p.2 := by
  refine pair_decomposition H H₁ H₂ hr (fun q hq => ?_) hoff
  obtain ⟨hprod,_⟩ := Nat.mem_divisorsAntidiagonal.mp hq
  have h1 : 0 < q.1 := by
    rcases Nat.eq_zero_or_pos q.1 with h | h
    · rw [h, zero_mul] at hprod; omega
    · exact h
  have h2 : 0 < q.2 := by
    rcases Nat.eq_zero_or_pos q.2 with h | h
    · rw [h, mul_zero] at hprod; omega
    · exact h
  exact diag_summable H₁ H₂ h1 h2

/-- **The square of the twist weight is the coprimality indicator.**  The
character is quadratic, so `α(b)² = 1/b` on the residues prime to the
conductor and vanishes elsewhere. -/
theorem alpha_sq (D : Twist) (b : ℕ) :
    alpha D b ^ 2 = if Nat.Coprime b D.q then 1/(b:ℝ) else 0 := by
  haveI : NeZero D.q := ⟨D.positive.ne'⟩
  have hiff : IsUnit ((b : ZMod D.q)) ↔ Nat.Coprime b D.q := ZMod.isUnit_iff_coprime b D.q
  have hre : D.value b = ((D.value b).re : ℂ) := FirstMoment.chi_real D b
  have hmul : D.value b * D.value b = (1 : DirichletCharacter ℂ D.q) (b : ZMod D.q) := by
    rw [Twist.value, ← MulChar.mul_apply, ← sq, D.quadratic]
  by_cases h : Nat.Coprime b D.q
  · rw [MulChar.one_apply (hiff.mpr h)] at hmul
    have h1 : (D.value b).re * (D.value b).re = 1 := by
      have h2 : ((((D.value b).re * (D.value b).re : ℝ)) : ℂ) = 1 := by
        rw [Complex.ofReal_mul, ← hre]; exact hmul
      exact_mod_cast h2
    rw [alpha, div_pow, if_pos h, Real.sq_sqrt (Nat.cast_nonneg b), pow_two, h1]
  · have h0 : D.value b = 0 := MulChar.map_nonunit _ (fun hu => h (hiff.mp hu))
    rw [alpha, h0, if_neg h]
    simp

/-- The inner series of the finite model is the manuscript's sum over the
residues prime to the conductor. -/
theorem inner_coprime (J : Instance) (V W : ℕ → ℝ) (u v : ℕ) :
    (∑' b : ℕ, alpha J.D b ^ 2 * (V (b*u) * W (b*v)))
      = ∑' b : ℕ, if Nat.Coprime b J.D.q then V (b*u) * W (b*v) / b else 0 := by
  refine tsum_congr fun b => ?_
  rw [alpha_sq]
  by_cases h : Nat.Coprime b J.D.q
  · rw [if_pos h, if_pos h]; ring
  · rw [if_neg h, if_neg h]; ring

/-- **The mixed trace against the manuscript's finite model.**  The same
split as `pair_split_off`, with the inner series written as the sum over
the residues prime to the conductor. -/
theorem pair_split_coprime (H : SecondStart.Hecke) (H₁ : Data J j V η A M C)
    (H₂ : Data J l W η A M C) {r : ℕ} (hr : 0 < r)
    (hoff : Summable (fun p : ℕ × ℕ =>
      coeffV J V p.1 * coeffV J W p.2 * offWeight J r p.1 p.2)) :
    tracePair J (value J j) (value J l) r
      = 4 * alpha J.D r * (∑ q ∈ r.divisorsAntidiagonal,
          ∑' b : ℕ, if Nat.Coprime b J.D.q then V (b*q.1) * W (b*q.2) / b else 0)
        + ∑' p : ℕ × ℕ, coeffV J V p.1 * coeffV J W p.2 * offWeight J r p.1 p.2 := by
  rw [pair_split_off H H₁ H₂ hr hoff]
  congr 2
  exact Finset.sum_congr rfl fun q _ => inner_coprime J V W q.1 q.2

/-- The number of divisors as the repository's divisor function. -/
theorem tau_divisors (m : ℕ) : (m.divisors.card : ℝ) = tau m := by
  rw [tau, ← Nat.map_div_right_divisors, Finset.card_map]

/-- **The off-diagonal weight of a pair is bounded.**  Each reduced atom
has first-moment size, and there are `τ(m)` of them. -/
theorem offWeight_le (H₁ : Data J j V η A M C) {r : ℕ} (hr : 1 ≤ (r:ℝ))
    (hrK : (r:ℝ) ≤ K J) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    |offWeight J r m n| ≤ tau m * (C * √((m:ℝ)*(n:ℝ))) := by
  have hC : 0 ≤ C := by
    have h := H₁.full 1 1 (by norm_num) (by exact_mod_cast (weight_gt J).le) one_pos
    simp only [Nat.cast_one, Real.sqrt_one, mul_one] at h
    exact le_trans (abs_nonneg _) h
  have hstep : ∀ b ∈ m.divisors,
      |if b ∣ n then off J r (m/b*(n/b)) else 0| ≤ C * √((m:ℝ)*(n:ℝ)) := by
    intro b hb
    by_cases hbn : b ∣ n
    · have hbm : b ∣ m := (Nat.mem_divisors.mp hb).1
      have hb0 : 0 < b := Nat.pos_of_mem_divisors hb
      have hN : 0 < m/b*(n/b) :=
        Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hm hbm) hb0)
          (Nat.div_pos (Nat.le_of_dvd hn hbn) hb0)
      rw [if_pos hbn]
      refine le_trans (H₁.full r (m/b*(n/b)) hr hrK hN) ?_
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC
      have hle : (m/b*(n/b) : ℕ) ≤ m*n :=
        Nat.mul_le_mul (Nat.div_le_self m b) (Nat.div_le_self n b)
      exact_mod_cast hle
    · rw [if_neg hbn, abs_zero]
      positivity
  calc |offWeight J r m n|
      ≤ ∑ b ∈ m.divisors, |if b ∣ n then off J r (m/b*(n/b)) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ m.divisors, C * √((m:ℝ)*(n:ℝ)) := Finset.sum_le_sum hstep
    _ = tau m * (C * √((m:ℝ)*(n:ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul, tau_divisors]

/-- **The off-diagonal series converges.**  The two weight bounds give
the square of each index, the divisor bound costs an arbitrarily small
power and the first-moment estimate costs the square root, leaving
exponents `5/4` and `3/2`. -/
theorem off_summable (H₁ : Data J j V η A M C) (H₂ : Data J l W η A M C)
    {r : ℕ} (hr : 1 ≤ (r:ℝ)) (hrK : (r:ℝ) ≤ K J) :
    Summable (fun p : ℕ × ℕ =>
      coeffV J V p.1 * coeffV J W p.2 * offWeight J r p.1 p.2) := by
  obtain ⟨Dv,hDv,hd⟩ := Cost.divisorBound (1/4) (by norm_num)
  have hC : 0 ≤ C := by
    have h := H₁.full 1 1 (by norm_num) (by exact_mod_cast (weight_gt J).le) one_pos
    simp only [Nat.cast_one, Real.sqrt_one, mul_one] at h
    exact le_trans (abs_nonneg _) h
  have hk : (0:ℝ) < K J := lt_trans zero_lt_one (weight_gt J)
  have hq : (0:ℝ) < (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  set Cst := 4*C^2*(K J*(J.D.q:ℝ))^4*(C*Dv) with hCst
  have hCst0 : 0 ≤ Cst := by rw [hCst]; positivity
  have hA : Summable (fun m : ℕ => 1/(m:ℝ)^(5/4:ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hB : Summable (fun n : ℕ => 1/(n:ℝ)^(3/2:ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  refine Summable.of_norm_bounded
    (fun p : ℕ × ℕ => Cst * (1/((p.1:ℝ)^(5/4:ℝ)) * (1/((p.2:ℝ)^(3/2:ℝ))))) ?_ ?_
  · exact (hA.mul_of_nonneg hB (fun m => by positivity) (fun n => by positivity)).mul_left Cst
  · intro p
    rcases Nat.eq_zero_or_pos p.1 with h1 | h1
    · rw [h1, coeffV_zero]
      simp only [zero_mul, norm_zero]
      positivity
    rcases Nat.eq_zero_or_pos p.2 with h2 | h2
    · rw [h2, coeffV_zero]
      simp only [mul_zero, zero_mul, norm_zero]
      positivity
    have hm' : (0:ℝ) < (p.1:ℝ) := by exact_mod_cast h1
    have hn' : (0:ℝ) < (p.2:ℝ) := by exact_mod_cast h2
    have hpow : ∀ c : ℕ, (c:ℝ)^(-(2:ℝ)) = ((c:ℝ)^(2:ℕ))⁻¹ := by
      intro c
      rw [Real.rpow_neg (Nat.cast_nonneg c)]
      norm_num [Real.rpow_natCast]
    have hV : |coeffV J V p.1| ≤ 2*C*(K J*(J.D.q:ℝ))^2 * (p.1:ℝ)^(-(2:ℝ)) := by
      refine le_trans (coeffV_le H₁.twist H₁.bounded h1) (le_of_eq ?_)
      rw [hpow, div_pow]; ring
    have hW : |coeffV J W p.2| ≤ 2*C*(K J*(J.D.q:ℝ))^2 * (p.2:ℝ)^(-(2:ℝ)) := by
      refine le_trans (coeffV_le H₂.twist H₂.bounded h2) (le_of_eq ?_)
      rw [hpow, div_pow]; ring
    have hO : |offWeight J r p.1 p.2|
        ≤ (Dv * (p.1:ℝ)^(1/4:ℝ)) * (C * ((p.1:ℝ)^(1/2:ℝ) * (p.2:ℝ)^(1/2:ℝ))) := by
      refine le_trans (offWeight_le H₁ hr hrK h1 h2) ?_
      have hsq : √((p.1:ℝ)*(p.2:ℝ)) = (p.1:ℝ)^(1/2:ℝ) * (p.2:ℝ)^(1/2:ℝ) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      rw [hsq]
      exact mul_le_mul_of_nonneg_right (hd p.1 h1) (by positivity)
    have hmerge : (p.1:ℝ)^(-(2:ℝ)) * (p.1:ℝ)^(1/4:ℝ) * (p.1:ℝ)^(1/2:ℝ)
        = 1/((p.1:ℝ)^(5/4:ℝ)) := by
      have hrr : (1:ℝ)/((p.1:ℝ)^(5/4:ℝ)) = (p.1:ℝ)^(-(5/4):ℝ) := by
        rw [Real.rpow_neg hm'.le, one_div]
      rw [← Real.rpow_add hm', ← Real.rpow_add hm', hrr]
      congr 1
      norm_num
    have hmerge2 : (p.2:ℝ)^(-(2:ℝ)) * (p.2:ℝ)^(1/2:ℝ) = 1/((p.2:ℝ)^(3/2:ℝ)) := by
      have hrr : (1:ℝ)/((p.2:ℝ)^(3/2:ℝ)) = (p.2:ℝ)^(-(3/2):ℝ) := by
        rw [Real.rpow_neg hn'.le, one_div]
      rw [← Real.rpow_add hn', hrr]
      congr 1
      norm_num
    calc ‖coeffV J V p.1 * coeffV J W p.2 * offWeight J r p.1 p.2‖
        = |coeffV J V p.1| * |coeffV J W p.2| * |offWeight J r p.1 p.2| := by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
      _ ≤ (2*C*(K J*(J.D.q:ℝ))^2 * (p.1:ℝ)^(-(2:ℝ)))
            * (2*C*(K J*(J.D.q:ℝ))^2 * (p.2:ℝ)^(-(2:ℝ)))
            * ((Dv * (p.1:ℝ)^(1/4:ℝ)) * (C * ((p.1:ℝ)^(1/2:ℝ) * (p.2:ℝ)^(1/2:ℝ)))) := by
          refine mul_le_mul (mul_le_mul hV hW (abs_nonneg _) (by positivity)) hO
            (abs_nonneg _) (by positivity)
      _ = Cst * (((p.1:ℝ)^(-(2:ℝ)) * (p.1:ℝ)^(1/4:ℝ) * (p.1:ℝ)^(1/2:ℝ))
            * ((p.2:ℝ)^(-(2:ℝ)) * (p.2:ℝ)^(1/2:ℝ))) := by
          rw [hCst]; ring
      _ = Cst * (1/((p.1:ℝ)^(5/4:ℝ)) * (1/((p.2:ℝ)^(3/2:ℝ)))) := by
          rw [hmerge, hmerge2]

/-- **The mixed trace against the finite model, unconditionally.**  On
the range of the trace index the two approximate functional equations and
the Hecke relation split the mixed trace into the manuscript's finite
model and a convergent off-diagonal series; no summability hypothesis is
left. -/
theorem mixed_split (H : SecondStart.Hecke) (H₁ : Data J j V η A M C)
    (H₂ : Data J l W η A M C) {r : ℕ} (hr : 1 ≤ (r:ℝ)) (hrK : (r:ℝ) ≤ K J) :
    tracePair J (value J j) (value J l) r
      = 4 * alpha J.D r * (∑ q ∈ r.divisorsAntidiagonal,
          ∑' b : ℕ, if Nat.Coprime b J.D.q then V (b*q.1) * W (b*q.2) / b else 0)
        + ∑' p : ℕ × ℕ, coeffV J V p.1 * coeffV J W p.2 * offWeight J r p.1 p.2 := by
  have hr0 : 0 < r := by
    have : (1:ℕ) ≤ r := by exact_mod_cast hr
    omega
  exact pair_split_coprime H H₁ H₂ hr0 (off_summable H₁ H₂ hr hrK)

end QuadraticTwists.Arithmetic.RankMixed
