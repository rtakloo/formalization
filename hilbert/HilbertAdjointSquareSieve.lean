import HilbertWWFixedSieve

/-! §29, lines 6960–6974. Square the ideal index before applying
the short sieve. The mean uses the mass of the entire family. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Real
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F]
local notation "I" => Ideal (𝓞 F)
variable {S : Set (Ideal (𝓞 F))} {K C : ℝ}

theorem adjoint_square_injective (Y : ℝ) :
    Set.InjOn (fun a : I => a^2) (↑(awayIdeals S Y) : Set I) := by
  intro a ha b hb he
  let u := heckeExponents (S:=S) (K:=Y) a
  let v := heckeExponents (S:=S) (K:=Y) b
  have ea : idealIndex u = a := ww_away_index ha
  have eb : idealIndex v = b := ww_away_index hb
  have sqr (k : Places S Y → ℕ) : idealIndex (fun j => 2 * k j) = (idealIndex k)^2 := by
    unfold idealIndex
    rw [← prod_pow]
    exact prod_congr rfl fun j _ => by dsimp only; rw [mul_comm, pow_mul]
  have eq : idealIndex (fun j => 2 * u j) = idealIndex (fun j => 2 * v j) := by
    rw [sqr,sqr,ea,eb]
    exact he
  have huv : u = v := by
    funext j
    have h := le_antisymm ((idealIndex_dvd _ _).mp (dvd_of_eq eq) j)
      ((idealIndex_dvd _ _).mp (dvd_of_eq eq.symm) j)
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
  rw [← ea,← eb,huv]

theorem adjoint_square_support (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime) (hk : 0 ≤ K)
    {T : Finset I} (ht : T ⊆ awayIdeals S (K^(1/8:ℝ))) :
    T.image (fun a => a^2) ⊆ awayIdeals S (K^(1/4:ℝ)) := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
  obtain ⟨hn,hu,hc⟩ := (awayIdeals_mem (S:=S) (X:=K^(1/8:ℝ)) a).mp (ht ha)
  refine (awayIdeals_mem _).mpr ⟨pow_ne_zero _ hn,?_,fun p hp he =>
    hc p hp ((Ideal.prime_of_isPrime (hs p hp).1 (hs p hp).2).dvd_of_dvd_pow he)⟩
  rw [map_pow,Nat.cast_pow]
  refine (pow_le_pow_left₀ (by positivity) hu 2).trans_eq ?_
  rw [← Real.rpow_mul_natCast hk]
  norm_num

variable {Ω G : Finset ι} {d : ι → ℝ} {a : ι → Ideal (𝓞 F) → ℂ}
  (sieve : ∀ U : Finset (Ideal (𝓞 F)), U ⊆ awayIdeals S (K^(1/4:ℝ)) →
    ∀ y : Ideal (𝓞 F) → ℂ, ∑ i ∈ Ω, d i * ‖∑ m ∈ U, y m * a i m‖^2 ≤
      C * ∑ m ∈ U, ‖y m‖^2)

include sieve in
theorem adjoint_square_sieve (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime) (hk : 0 ≤ K)
    {T : Finset I} (ht : T ⊆ awayIdeals S (K^(1/8:ℝ))) (x : I → ℂ) :
    ∑ i ∈ Ω, d i * ‖∑ m ∈ T, x m * a i (m^2)‖^2 ≤ C * ∑ m ∈ T, ‖x m‖^2 := by
  have inj : Set.InjOn (fun m : I => m^2) T :=
    (adjoint_square_injective (S:=S) _).mono (show (T:Set I) ⊆ _ from ht)
  let y := fun n : I => if h : ∃ m ∈ T, m^2 = n then x h.choose else 0
  have hy (m : I) (hm : m ∈ T) : y (m^2) = x m := by
    have h : ∃ n ∈ T, n^2 = m^2 := ⟨m,hm,rfl⟩
    unfold y
    rw [dif_pos h]
    exact congrArg x (inj h.choose_spec.1 hm h.choose_spec.2)
  have H := sieve _ (adjoint_square_support hs hk ht) y
  simp_rw [sum_image inj] at H
  refine le_trans (le_of_eq ?_) (H.trans_eq ?_)
  · refine sum_congr rfl fun i _ => ?_
    have eq : (∑ m ∈ T, x m * a i (m^2)) = ∑ m ∈ T, y (m^2) * a i (m^2) :=
      sum_congr rfl fun m hm => by rw [hy m hm]
    rw [eq]
  · exact congrArg (C * ·) (sum_congr rfl fun m hm => by rw [hy m hm])

theorem adjoint_good_cauchy (sub : G ⊆ Ω) (hd : ∀ i ∈ Ω, 0 ≤ d i) (f : ι → ℂ) :
    (∑ i ∈ G, d i * ‖f i‖)^2 ≤ (∑ i ∈ Ω, d i) * ∑ i ∈ Ω, d i * ‖f i‖^2 := by
  refine (pow_le_pow_left₀ (sum_nonneg fun i hi => mul_nonneg (hd i (sub hi)) (norm_nonneg _))
    (sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => mul_nonneg (hd i hi) (norm_nonneg _))) 2).trans ?_
  have h := sum_mul_sq_le_sq_mul_sq Ω (fun i => √(d i)) (fun i => √(d i) * ‖f i‖)
  have he : (∑ i ∈ Ω, √(d i) * (√(d i) * ‖f i‖)) = ∑ i ∈ Ω, d i * ‖f i‖ :=
    sum_congr rfl fun i hi => by rw [← mul_assoc,Real.mul_self_sqrt (hd i hi)]
  rw [he] at h
  exact h.trans_eq (congrArg₂ (· * ·)
    (sum_congr rfl fun i hi => Real.sq_sqrt (hd i hi))
    (sum_congr rfl fun i hi => by rw [mul_pow,Real.sq_sqrt (hd i hi)]))

include sieve in
theorem adjoint_square_mean (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime) (hk : 0 ≤ K)
    {T : Finset I} (ht : T ⊆ awayIdeals S (K^(1/8:ℝ))) (x : I → ℂ)
    (sub : G ⊆ Ω) (hd : ∀ i ∈ Ω, 0 ≤ d i) :
    ∑ i ∈ G, d i * ‖∑ m ∈ T, x m * a i (m^2)‖ ≤
      √((∑ i ∈ Ω, d i) * (C * ∑ m ∈ T, ‖x m‖^2)) :=
  Real.le_sqrt_of_sq_le ((adjoint_good_cauchy sub hd _).trans
    (mul_le_mul_of_nonneg_left (adjoint_square_sieve sieve hs hk ht x) (sum_nonneg hd)))

include sieve in
theorem adjoint_square_difference (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime) (hk : 0 ≤ K)
    {T : Finset I} (ht : T ⊆ awayIdeals S (K^(1/8:ℝ))) (x y : I → ℂ)
    (sub : G ⊆ Ω) (hd : ∀ i ∈ Ω, 0 ≤ d i) (W P : ι → ℂ) (ε δ : ℝ)
    (hw : ∀ i ∈ G, ‖W i - ∑ m ∈ T, x m * a i (m^2)‖ ≤ ε)
    (hp : ∀ i ∈ G, ‖P i - ∑ m ∈ T, y m * a i (m^2)‖ ≤ δ) :
    ∑ i ∈ G, d i * ‖W i - P i‖ ≤
      (∑ i ∈ G, d i) * (ε + δ) +
      √((∑ i ∈ Ω, d i) * (C * ∑ m ∈ T, ‖x m - y m‖^2)) := by
  refine le_trans ?_ (add_le_add le_rfl
    (adjoint_square_mean sieve hs hk ht (fun m => x m - y m) sub hd))
  rw [sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hd i (sub hi))
  simp only [sub_mul,sum_sub_distrib]
  let X := ∑ m ∈ T, x m * a i (m^2)
  let Y := ∑ m ∈ T, y m * a i (m^2)
  rw [show W i - P i = ((W i - X) + (Y - P i)) + (X - Y) by abel]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  have hpy : ‖Y - P i‖ ≤ δ := by rw [norm_sub_rev]; exact hp i hi
  exact (norm_add_le _ _).trans (add_le_add (hw i hi) hpy)

end QuadraticTwists.Hilbert.Hecke
