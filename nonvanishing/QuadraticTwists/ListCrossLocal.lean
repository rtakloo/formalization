import QuadraticTwists.PairDirichlet

/-!
# The F-series for two twists and the value 𝒢(0,0) (§20.3)

Manuscript TeX 3771–3795. With the local entries `entries q_i q_j P` of the
manuscript, b = ψ(p) and ψ(p) = 0 at the conductor primes:

* `entries_bound`: every local entry has norm at most 4/p.
* `listcross_factorization`: for Re s, Re v > 0,
  ∑F(d,e)d^{-s}e^{-v} = ζ(1+s)ζ(1+v)L(1+s+v,ψ)/(L(1+s,ψ)L(1+v,ψ))·𝒢(s,v), with 𝒢 the
  convergent Euler product of the typed local factors.
* `gzero`: the Euler product of the local factors at s = v = 0 converges and

    𝒢(0,0) = c_{Q_i} c_{Q_j} ∏_{p∈P} (1 − ψ(p)/p)^{-1},

  where c_Q = ∏_{p | Q}(1 − 1/p) and Q_i = rad(q_i ∏_{p∈P} p) (TeX 3793–3794).
-/

noncomputable section
namespace QuadraticTwists.Exceptions.PairEuler
open Nat Finset Complex

lemma natc_sub_one_norm {p : ℕ} (hp : 2 ≤ p) : ‖(p:ℂ) - 1‖ = (p:ℝ) - 1 := by
  have h1 : (1:ℝ) ≤ (p:ℝ) - 1 := by
    have : (2:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  rw [show (p:ℂ) - 1 = (((p:ℝ) - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]

lemma inv_sub_le {p : ℕ} (hp : 2 ≤ p) : 1/((p:ℝ) - 1) ≤ 2/p := by
  have : (2:ℝ) ≤ p := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith

/-- The manuscript's entries are bounded by 4/p. -/
theorem entries_bound (qi qj : ℕ) (P : Finset ℕ) {p : ℕ} (hp : p.Prime) {b : ℂ}
    (hb : ‖b‖ ≤ 1) :
    ‖(entries qi qj P b p).1‖ ≤ 4/p ∧ ‖(entries qi qj P b p).2.1‖ ≤ 4/p ∧
      ‖(entries qi qj P b p).2.2‖ ≤ 4/p := by
  have hp2 := hp.two_le
  have hpr : (2:ℝ) ≤ p := by exact_mod_cast hp2
  have hn := natc_sub_one_norm hp2
  have hi := inv_sub_le hp2
  have h4 : (2:ℝ)/p ≤ 4/p := by gcongr; norm_num
  have hpos : (0:ℝ) < (p:ℝ) - 1 := by linarith
  -- the three possible nonzero values
  have v1 : ‖1/((p:ℂ) - 1)‖ ≤ 4/p := by
    rw [norm_div, norm_one, hn]; linarith
  have vF1 : ‖Ratio.F1 p b‖ ≤ 4/p := by
    unfold Ratio.F1
    rw [norm_div, show ((p:ℝ):ℂ) = (p:ℂ) by simp, hn]
    have : ‖1 - b‖ ≤ 2 := by
      calc ‖1 - b‖ ≤ ‖(1:ℂ)‖ + ‖b‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
    calc ‖1 - b‖ / ((p:ℝ) - 1) ≤ 2/((p:ℝ) - 1) := by gcongr
      _ = 2 * (1/((p:ℝ) - 1)) := by ring
      _ ≤ 2 * (2/p) := by gcongr
      _ = 4/p := by ring
  have vF2 : ‖Ratio.F2 p b‖ ≤ 4/p := by
    unfold Ratio.F2
    rw [norm_div, norm_pow, show ((p:ℝ):ℂ) = (p:ℂ) by simp, hn]
    have : ‖((p:ℂ) - 2) * b + 1‖ ≤ (p:ℝ) - 1 := by
      have h2 : ‖(p:ℂ) - 2‖ = (p:ℝ) - 2 := by
        rw [show (p:ℂ) - 2 = (((p:ℝ) - 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      calc ‖((p:ℂ) - 2) * b + 1‖ ≤ ‖((p:ℂ) - 2) * b‖ + ‖(1:ℂ)‖ := norm_add_le _ _
        _ = ((p:ℝ) - 2) * ‖b‖ + 1 := by rw [norm_mul, h2, norm_one]
        _ ≤ ((p:ℝ) - 2) * 1 + 1 := by gcongr; linarith
        _ = (p:ℝ) - 1 := by ring
    calc ‖((p:ℂ) - 2) * b + 1‖ / ((p:ℝ) - 1)^2 ≤ ((p:ℝ) - 1) / ((p:ℝ) - 1)^2 := by gcongr
      _ = 1/((p:ℝ) - 1) := by field_simp; ring
      _ ≤ 4/p := by linarith
  have z : ‖(0:ℂ)‖ ≤ 4/p := by rw [norm_zero]; positivity
  unfold entries
  split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> first | exact z | exact v1 | exact vF1 | exact vF2

/-- **The F-series of two twists** (TeX 3786–3791), with the typed local factors. -/
theorem listcross_factorization (qi qj : ℕ) (P : Finset ℕ) {N : ℕ} [NeZero N]
    (ψ : DirichletCharacter ℂ N) {s v : ℂ} (hs : 0 < s.re) (hv : 0 < v.re) :
    ∃ G : ℂ, HasProd (fun p : Nat.Primes =>
        gfac p (entries qi qj P (ψ p) p).1 (entries qi qj P (ψ p) p).2.1
          (entries qi qj P (ψ p) p).2.2 (ψ p) ((p:ℂ)^(-s)) ((p:ℂ)^(-v))) G ∧
      ∑' x : ℕ × ℕ, pairF (fun p => (entries qi qj P (ψ p) p).1)
          (fun p => (entries qi qj P (ψ p) p).2.1) (fun p => (entries qi qj P (ψ p) p).2.2)
          x.1 x.2 * (x.1:ℂ)^(-s) * (x.2:ℂ)^(-v) =
        riemannZeta (1+s) * riemannZeta (1+v) * DirichletCharacter.LFunction ψ (1+s+v) /
          (DirichletCharacter.LFunction ψ (1+s) * DirichletCharacter.LFunction ψ (1+v)) * G :=
  pair_factorization ψ (C := 4)
    (fun _ hp => entries_bound qi qj P hp (DirichletCharacter.norm_le_one ψ _)) hs hv

/-- 𝒢_p(1,1) = 1 at unramified primes. -/
lemma gloc_one {p : ℝ} (hp : 2 ≤ p) {b : ℂ} (hb : ‖b‖ ≤ 1) : Ratio.Gloc p b 1 1 = 1 := by
  have hne : (1:ℂ) - b/p ≠ 0 := Ratio.one_sub_ne hp hb
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by linarith)
  have hp1 : (p:ℂ) - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hpb : (p:ℂ) - b ≠ 0 := by
    intro h; apply hne; rw [show b = (p:ℂ) by linear_combination -h]; field_simp
  have hE : Ratio.Eloc p b 1 1 * (1 - 1/(p:ℂ)) * (1 - 1/(p:ℂ)) = 1 - b/p := by
    have hEl : Ratio.Eloc p b 1 1 = (p:ℂ) * ((p:ℂ) - b) / ((p:ℂ) - 1)^2 := by
      simp only [Ratio.Eloc, Ratio.F1, Ratio.F2, mul_one]
      field_simp [hp1, pow_ne_zero 2 hp1]
      ring
    rw [hEl]
    field_simp [hp1, pow_ne_zero 2 hp1, hp0]
    ring
  simp only [Ratio.Gloc, mul_one]
  rw [hE, div_self (mul_ne_zero hne hne)]

/-- c_Q as a product over a finite set of primes. -/
def cQ (A : Finset ℕ) : ℂ := ∏ p ∈ A, (1 - 1/(p:ℂ))

/-- **The value 𝒢(0,0)** (TeX 3793–3794). -/
theorem gzero {qi qj : ℕ} (hqi : qi ≠ 0) (hqj : qj ≠ 0) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (b : ℕ → ℂ) (hb1 : ∀ p, ‖b p‖ ≤ 1)
    (hb0 : ∀ p : ℕ, p.Prime → p ∣ qi * qj → b p = 0) :
    HasProd (fun p : Nat.Primes => gfac p (entries qi qj P (b p) p).1
        (entries qi qj P (b p) p).2.1 (entries qi qj P (b p) p).2.2 (b p) 1 1)
      (cQ (qi.primeFactors ∪ P) * cQ (qj.primeFactors ∪ P) * ∏ p ∈ P, (1 - b p/p)⁻¹) := by
  set g : ℕ → ℂ := fun p => gfac p (entries qi qj P (b p) p).1
    (entries qi qj P (b p) p).2.1 (entries qi qj P (b p) p).2.2 (b p) 1 1
  set T : Finset ℕ := (qi*qj).primeFactors ∪ P
  have hT : ∀ p ∈ T, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Nat.prime_of_mem_primeFactors h
    · exact hP p h
  have hqq : qi * qj ≠ 0 := mul_ne_zero hqi hqj
  -- the typed value of g
  have htype : ∀ p, p.Prime → g p = if p ∈ P then Ratio.fD p (b p) 1 1
      else if p ∣ qi ∧ p ∣ qj then Ratio.fC p 1 1
      else if p ∣ qi then Ratio.fB p 1 1
      else if p ∣ qj then Ratio.fB p 1 1
      else Ratio.Gloc p (b p) 1 1 := fun p hp => gfac_types qi qj P (b p) 1 1 (hb0 p hp)
  have hout : ∀ p : Nat.Primes, p ∉ T.subtype Nat.Prime → g p = 1 := by
    intro p hp
    have hpT : (p:ℕ) ∉ T := fun h => hp (Finset.mem_subtype.mpr h)
    have hnP : (p:ℕ) ∉ P := fun h => hpT (Finset.mem_union_right _ h)
    have hni : ¬ (p:ℕ) ∣ qi := fun h => hpT (Finset.mem_union_left _
      (Nat.mem_primeFactors.mpr ⟨p.2, dvd_mul_of_dvd_left h qj, hqq⟩))
    have hnj : ¬ (p:ℕ) ∣ qj := fun h => hpT (Finset.mem_union_left _
      (Nat.mem_primeFactors.mpr ⟨p.2, dvd_mul_of_dvd_right h qi, hqq⟩))
    rw [htype p p.2, if_neg hnP, if_neg (fun h => hni h.1), if_neg hni, if_neg hnj]
    exact gloc_one (by exact_mod_cast p.2.two_le) (hb1 p)
  have hprod := hasProd_prod_of_ne_finset_one hout
  have hsub : (∏ b ∈ T.subtype Nat.Prime, g b) = ∏ p ∈ T, g p := by
    have := Finset.prod_subtype_eq_prod_filter g (s := T) (p := Nat.Prime)
    rw [Finset.filter_true_of_mem hT] at this; exact this
  convert hprod using 1
  refine Eq.trans ?_ hsub.symm
  -- rewrite the right side as a product over T
  have hAi : qi.primeFactors ∪ P ⊆ T := by
    apply Finset.union_subset_union _ (subset_refl P)
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) qj, hqq⟩
  have hAj : qj.primeFactors ∪ P ⊆ T := by
    apply Finset.union_subset_union _ (subset_refl P)
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) qi, hqq⟩
  have hPT : P ⊆ T := Finset.subset_union_right
  have ext : ∀ (A : Finset ℕ) (f : ℕ → ℂ), A ⊆ T →
      ∏ p ∈ A, f p = ∏ p ∈ T, (if p ∈ A then f p else 1) := by
    intro A f hA
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hA]
  unfold cQ
  rw [ext _ _ hAi, ext _ _ hAj, ext _ _ hPT, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hpT
  have hp := hT p hpT
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p:ℂ) - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hne : (1:ℂ) - b p/p ≠ 0 := by
    have := Ratio.one_sub_ne (p := (p:ℝ)) hp2 (hb1 p); simpa using this
  have hpb : (p:ℂ) - b p ≠ 0 := by
    intro h; apply hne; rw [show b p = (p:ℂ) by linear_combination -h]; field_simp
  symm
  show g p = _
  rw [htype p hp]
  by_cases hPp : p ∈ P
  · simp only [if_pos hPp, Finset.mem_union, hPp, or_true, if_true, Ratio.fD, mul_one]
    push_cast
    field_simp
    ring
  · have hpq : p ∣ qi ∨ p ∣ qj := by
      have : p ∈ (qi*qj).primeFactors := by
        rcases Finset.mem_union.mp hpT with h | h
        · exact h
        · exact absurd h hPp
      exact hp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors this)
    have mi : p ∈ qi.primeFactors ∪ P ↔ p ∣ qi := by simp [Nat.mem_primeFactors, hp, hqi, hPp]
    have mj : p ∈ qj.primeFactors ∪ P ↔ p ∣ qj := by simp [Nat.mem_primeFactors, hp, hqj, hPp]
    simp only [if_neg hPp, mi, mj, mul_one]
    by_cases hi : p ∣ qi <;> by_cases hj : p ∣ qj
    · simp only [hi, hj, and_self, if_true, Ratio.fC]; push_cast; ring
    · simp only [hi, hj, and_false, if_true, if_false, Ratio.fB]; push_cast; field_simp
    · simp only [hi, hj, and_true, false_and, if_true, if_false, Ratio.fB]; push_cast
      field_simp
    · exact absurd hpq (by tauto)

/-! ### Size of 𝒢(s,v)/𝒢(0,0) on the quadrant (TeX 3796–3807) -/

/-- Closed bounds on partial products pass to the infinite product. -/
lemma hasProd_le {ι : Type*} {f : ι → ℂ} {G c : ℂ} (h : HasProd f G) {ε : ℝ} (T : Finset ι)
    (hb : ∀ S : Finset ι, T ⊆ S → ‖(∏ i ∈ S, f i) * c - 1‖ ≤ ε) : ‖G * c - 1‖ ≤ ε := by
  have ht : Filter.Tendsto (fun S : Finset ι => ‖(∏ i ∈ S, f i) * c - 1‖) Filter.atTop
      (nhds ‖G * c - 1‖) :=
    ((h.mul_const c).sub_const 1).norm
  exact le_of_tendsto ht (Filter.eventually_atTop.mpr ⟨T, hb⟩)

lemma hasProd_norm_le {ι : Type*} {f : ι → ℂ} {G c : ℂ} (h : HasProd f G) {ε : ℝ}
    (T : Finset ι) (hb : ∀ S : Finset ι, T ⊆ S → ‖(∏ i ∈ S, f i) * c‖ ≤ ε) : ‖G * c‖ ≤ ε := by
  have ht : Filter.Tendsto (fun S : Finset ι => ‖(∏ i ∈ S, f i) * c‖) Filter.atTop
      (nhds ‖G * c‖) := (h.mul_const c).norm
  exact le_of_tendsto ht (Filter.eventually_atTop.mpr ⟨T, hb⟩)

/-- **The normalized 𝒢 on the quadrant** (TeX 3796–3807). Let n = q_iq_j∏_{p∈P}p,
J = `Ratio.splitJ n` ≍ log log n, and G, G₀ the Euler products of the local factors at (s,v)
and at (0,0). For Re s, Re v ≥ 0:

* ‖G/G₀ − 1‖ ≤ exp((‖s‖+‖v‖)(8(4 log 2·J + log 2) + 3328 ζ(3/2))) − 1, which tends to 0
  uniformly on ‖s‖+‖v‖ ≤ U^{-1/2} when n ≤ K^{O(1)} (U ≍ log K);
* ‖G/G₀‖ ≤ e^{32} J^{256} exp(1056 ζ(3/2)), a fixed power of 1 + log log n. -/
theorem gratio_bounds {qi qj : ℕ} (hqi : qi ≠ 0) (hqj : qj ≠ 0) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (b : ℕ → ℂ) (hb1 : ∀ p, ‖b p‖ ≤ 1)
    (hb0 : ∀ p : ℕ, p.Prime → p ∣ qi * qj → b p = 0) {s v : ℂ} (hs : 0 ≤ s.re) (hv : 0 ≤ v.re) {G : ℂ}
    (hG : HasProd (fun p : Nat.Primes => gfac p (entries qi qj P (b p) p).1
        (entries qi qj P (b p) p).2.1 (entries qi qj P (b p) p).2.2 (b p)
        ((p:ℂ)^(-s)) ((p:ℂ)^(-v))) G) :
    let G₀ := cQ (qi.primeFactors ∪ P) * cQ (qj.primeFactors ∪ P) * ∏ p ∈ P, (1 - b p/p)⁻¹
    let J : ℝ := Ratio.splitJ (qi * qj * ∏ p ∈ P, p)
    ‖G / G₀ - 1‖ ≤ Real.exp ((‖s‖ + ‖v‖) * (8 * (4 * Real.log 2 * J + Real.log 2) +
        3328 * Ratio.zeta32)) - 1 ∧
      ‖G / G₀‖ ≤ Real.exp 32 * J^256 * Real.exp (1056 * Ratio.zeta32) := by
  intro G₀ J
  set n := qi * qj * ∏ p ∈ P, p
  have hP0 : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).ne_zero
  have hn0 : n ≠ 0 := mul_ne_zero (mul_ne_zero hqi hqj) hP0
  set g : ℕ → ℂ → ℂ → ℂ := fun p x y => gfac p (entries qi qj P (b p) p).1
    (entries qi qj P (b p) p).2.1 (entries qi qj P (b p) p).2.2 (b p) x y
  set T : Finset ℕ := (qi*qj).primeFactors ∪ P
  have hT : ∀ p ∈ T, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Nat.prime_of_mem_primeFactors h
    · exact hP p h
  have hTn : T ⊆ n.primeFactors := by
    intro p hp
    refine Nat.mem_primeFactors.mpr ⟨hT p hp, ?_, hn0⟩
    rcases Finset.mem_union.mp hp with h | h
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors h) _
    · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ h) _
  -- values at (1,1) are nonzero on T, and their product is G₀
  have htype := fun p hp x y => gfac_types qi qj P (p := p) (b p) x y (hb0 p hp)
  have hG0 : ∏ p ∈ T, g p 1 1 = G₀ := by
    have h1 := gzero hqi hqj hP b hb1 hb0
    have hout : ∀ p : Nat.Primes, p ∉ T.subtype Nat.Prime → g p 1 1 = 1 := by
      intro p hp
      have hpT : (p:ℕ) ∉ T := fun h => hp (Finset.mem_subtype.mpr h)
      have hqq : qi * qj ≠ 0 := mul_ne_zero hqi hqj
      have hnP : (p:ℕ) ∉ P := fun h => hpT (Finset.mem_union_right _ h)
      have hni : ¬ (p:ℕ) ∣ qi := fun h => hpT (Finset.mem_union_left _
        (Nat.mem_primeFactors.mpr ⟨p.2, dvd_mul_of_dvd_left h qj, hqq⟩))
      have hnj : ¬ (p:ℕ) ∣ qj := fun h => hpT (Finset.mem_union_left _
        (Nat.mem_primeFactors.mpr ⟨p.2, dvd_mul_of_dvd_right h qi, hqq⟩))
      simp only [g]
      rw [htype p p.2, if_neg hnP, if_neg (fun h => hni h.1), if_neg hni, if_neg hnj]
      exact gloc_one (by exact_mod_cast p.2.two_le) (hb1 p)
    have h2 := hasProd_prod_of_ne_finset_one hout
    have := h1.unique h2
    have hsub : (∏ q ∈ T.subtype Nat.Prime, g q 1 1) = ∏ p ∈ T, g p 1 1 := by
      have := Finset.prod_subtype_eq_prod_filter (fun p => g p 1 1) (s := T) (p := Nat.Prime)
      rw [Finset.filter_true_of_mem hT] at this; exact this
    exact hsub.symm.trans this.symm
  have hG0ne : G₀ ≠ 0 := by
    have h1p : ∀ p : ℕ, p.Prime → (1:ℂ) - 1/p ≠ 0 := by
      intro p hp
      have := Ratio.one_sub_ne (p := (p:ℝ)) (by exact_mod_cast hp.two_le) (c := 1) (by simp)
      simpa using this
    have hcQ : ∀ q : ℕ, q ≠ 0 → cQ (q.primeFactors ∪ P) ≠ 0 := by
      intro q hq
      apply Finset.prod_ne_zero_iff.mpr
      intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · exact h1p p (Nat.prime_of_mem_primeFactors h)
      · exact h1p p (hP p h)
    refine mul_ne_zero (mul_ne_zero (hcQ qi hqi) (hcQ qj hqj)) ?_
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    apply inv_ne_zero
    have := Ratio.one_sub_ne (p := (p:ℝ)) (by exact_mod_cast (hP p hp).two_le) (hb1 p)
    simpa using this
  have hg0 : ∀ p ∈ T, g p 1 1 ≠ 0 := Finset.prod_ne_zero_iff.mp (hG0 ▸ hG0ne)
  -- normalized ramified factors
  set ρ : ℕ → ℂ → ℂ → ℂ := fun p x y => g p x y / g p 1 1
  have hρ : ∀ p ∈ T, ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖ρ p x y - 1‖ ≤ Real.exp (8 * (‖x - 1‖ + ‖y - 1‖) / p) - 1 := by
    intro p hp x y hx hy
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (hT p hp).two_le
    simp only [ρ, g]
    rw [htype p (hT p hp), htype p (hT p hp)]
    by_cases hPp : p ∈ P
    · rw [if_pos hPp, if_pos hPp]; exact Ratio.fD_near hp2 (hb1 p) hx hy
    rw [if_neg hPp, if_neg hPp]
    by_cases hc : p ∣ qi ∧ p ∣ qj
    · rw [if_pos hc, if_pos hc]; exact Ratio.fC_near hp2
    rw [if_neg hc, if_neg hc]
    by_cases hi : p ∣ qi
    · rw [if_pos hi, if_pos hi]; exact Ratio.fB_near hp2
    rw [if_neg hi, if_neg hi]
    by_cases hj : p ∣ qj
    · rw [if_pos hj, if_pos hj]
      have := Ratio.fB_near hp2 (x := y) (y := x)
      rwa [add_comm ‖y - 1‖] at this
    · exfalso
      rcases Finset.mem_union.mp hp with h | h
      · rcases (hT p hp).dvd_mul.mp (Nat.dvd_of_mem_primeFactors h) with h' | h'
        · exact hi h'
        · exact hj h'
      · exact hPp h
  have hram := Ratio.ram_near_one_split n T hTn ρ hρ hs hv
  have hpow : ∀ p : ℕ, ∀ w : ℂ, 0 ≤ w.re → ‖(p:ℂ)^(-w)‖ ≤ 1 := by
    intro p w hw
    by_cases hp : p = 0
    · subst hp
      by_cases hw0 : w = 0
      · simp [hw0]
      · simp [Complex.zero_cpow (neg_ne_zero.mpr hw0)]
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
    rw [show (p:ℂ) = ((p:ℝ):ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (by simp; linarith)
  have hramsize := Ratio.ram_size n T hTn ρ hρ (fun p => (p:ℂ)^(-s)) (fun p => (p:ℂ)^(-v))
    (fun p => hpow p s hs) (fun p => hpow p v hv)
  -- the partial products
  set T' : Finset Nat.Primes := T.subtype Nat.Prime
  have key : ∀ S : Finset Nat.Primes, T' ⊆ S →
      (∏ p ∈ S, g p ((p:ℂ)^(-s)) ((p:ℂ)^(-v))) * G₀⁻¹ =
        (∏ p ∈ T, ρ p ((p:ℂ)^(-s)) ((p:ℂ)^(-v))) *
          ∏ p ∈ (S \ T').map (Function.Embedding.subtype _),
            Ratio.Gloc p (b p) ((p:ℂ)^(-s)) ((p:ℂ)^(-v)) := by
    intro S hS
    rw [← Finset.prod_sdiff hS, Finset.prod_map]
    have hT'T : (∏ p ∈ T', g p ((p:ℂ)^(-s)) ((p:ℂ)^(-v))) =
        ∏ p ∈ T, g p ((p:ℂ)^(-s)) ((p:ℂ)^(-v)) := by
      have := Finset.prod_subtype_eq_prod_filter (fun p => g p ((p:ℂ)^(-s)) ((p:ℂ)^(-v)))
        (s := T) (p := Nat.Prime)
      rw [Finset.filter_true_of_mem hT] at this; exact this
    have hun : ∀ p ∈ S \ T', g p ((p:ℂ)^(-s)) ((p:ℂ)^(-v)) =
        Ratio.Gloc p (b p) ((p:ℂ)^(-s)) ((p:ℂ)^(-v)) := by
      intro p hp
      have hpT : (p:ℕ) ∉ T := fun h => (Finset.mem_sdiff.mp hp).2 (Finset.mem_subtype.mpr h)
      have hqq : qi * qj ≠ 0 := mul_ne_zero hqi hqj
      have hnP : (p:ℕ) ∉ P := fun h => hpT (Finset.mem_union_right _ h)
      have hni : ¬ (p:ℕ) ∣ qi := fun h => hpT (Finset.mem_union_left _
        (Nat.mem_primeFactors.mpr ⟨p.2, dvd_mul_of_dvd_left h qj, hqq⟩))
      have hnj : ¬ (p:ℕ) ∣ qj := fun h => hpT (Finset.mem_union_left _
        (Nat.mem_primeFactors.mpr ⟨p.2, dvd_mul_of_dvd_right h qi, hqq⟩))
      simp only [g]
      rw [htype p p.2, if_neg hnP, if_neg (fun h => hni h.1), if_neg hni, if_neg hnj]
    rw [Finset.prod_congr rfl hun, hT'T, ← hG0]
    simp only [ρ, Function.Embedding.coe_subtype]
    rw [Finset.prod_div_distrib]
    field_simp [Finset.prod_ne_zero_iff.mpr hg0]
    exact mul_comm _ _
  have hU : ∀ S : Finset Nat.Primes,
      ‖∏ p ∈ (S \ T').map (Function.Embedding.subtype _),
        Ratio.Gloc p (b p) ((p:ℂ)^(-s)) ((p:ℂ)^(-v)) - 1‖ ≤
        Real.exp (3328 * Ratio.zeta32 * (‖s‖ + ‖v‖)) - 1 ∧
      ‖∏ p ∈ (S \ T').map (Function.Embedding.subtype _),
        Ratio.Gloc p (b p) ((p:ℂ)^(-s)) ((p:ℂ)^(-v))‖ ≤ Real.exp (1056 * Ratio.zeta32) := by
    intro S
    have hpr : ∀ p ∈ (S \ T').map (Function.Embedding.subtype _), p.Prime := by
      intro p hp
      obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
      exact q.2
    exact ⟨Ratio.gprod_near_one _ hpr b hb1 hs hv,
      Ratio.unram_size _ hpr b _ _ hb1 (fun p => hpow p s hs) (fun p => hpow p v hv)⟩
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_inv]
    refine hasProd_le hG T' fun S hS => ?_
    rw [key S hS]
    have := Ratio.mul_near hram (hU S).1
    refine this.trans (le_of_eq ?_)
    congr 2
    simp only [J, n]
    ring
  · rw [div_eq_mul_inv]
    refine hasProd_norm_le hG T' fun S hS => ?_
    rw [key S hS, norm_mul]
    exact mul_le_mul hramsize (hU S).2 (norm_nonneg _) (by positivity)

end QuadraticTwists.Exceptions.PairEuler
