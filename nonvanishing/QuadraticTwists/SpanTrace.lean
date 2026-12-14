import QuadraticTwists.SpanRows

/-! # Petersson orthogonality for the products of primes below twice K^α -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.PrimeSpan
open Finset Filter Topology Sieve TraceError Real Span
open Transfer hiding c
open scoped Classical

theorem primeAt_injective (X : ℝ) : Function.Injective (primeAt X) :=
  fun _ _ h => (band X).equivFin.symm.injective (Subtype.ext h)

theorem prime_identity (H : SecondStart.Hecke) (F : Population) (t : Fin F.d) (X : ℝ)
    (i j : Fin (band X).card) :
    eigen F t (primeAt X i) * eigen F t (primeAt X j) =
    eigen F t (primeAt X i * primeAt X j) + if i = j then 1 else 0 := by
  have hp := (primeAt_spec X i).1
  have hq := (primeAt_spec X j).1
  rw [H _ _ _ _ hp.pos hq.pos,hp.divisors,sum_insert (by simp [hp.ne_one.symm]),sum_singleton]
  by_cases hij : i = j
  · subst j; simp [Nat.div_self hp.pos,eigen_one]
  · have hn : ¬ primeAt X i ∣ primeAt X j := fun h =>
      hij (primeAt_injective X (((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one))
    simp [hn,hij]

theorem product_size {X : ℝ} {n : ℕ} (hn : n ∈ products (primeAt X)) :
    0 < n ∧ (n:ℝ) ≤ 4*X^2 := by
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hn
  obtain ⟨hi,hi'⟩ := primeAt_spec X i
  obtain ⟨hj,hj'⟩ := primeAt_spec X j
  refine ⟨Nat.mul_pos hi.pos hj.pos,?_⟩
  rw [Nat.cast_mul]
  exact (mul_le_mul hi' hj' (by positivity) ((Nat.cast_nonneg _).trans hi')).trans_eq (by ring)

theorem small_products {W : ℕ → ℝ} (hw : Tendsto W atTop atTop)
    {α : ℝ} (ha : α < 1/2) :
    ∀ᶠ k in atTop, 4*((W k)^α)^2 ≤ (W k)^(α+1/2) := by
  have h := (tendsto_rpow_atTop (show 0 < α+1/2-2*α by linarith)).comp hw
  filter_upwards [hw.eventually (eventually_gt_atTop 0),h.eventually (eventually_ge_atTop 4)]
    with k hk hq
  change 4 ≤ (W k)^(α+1/2-2*α) at hq
  rw [Real.rpow_sub hk] at hq
  rw [← Real.rpow_mul_natCast hk.le,show α*(↑(2:ℕ):ℝ) = 2*α by push_cast; ring]
  exact (le_div_iff₀ (by positivity)).mp hq

theorem short_trace (J : ℕ → Instance) (H : Petersson.Inputs)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) {α : ℝ} (ha : α < 1/2) :
    ∀ᶠ k in atTop, ∃ e : ℝ, 0 ≤ e ∧
      ((products (primeAt ((K (J k))^α))).card:ℝ)*e ≤ 1 ∧
      ∀ i ∈ products (primeAt ((K (J k))^α)), ∀ j ∈ products (primeAt ((K (J k))^α)),
        |off (J k) i j| ≤ e := by
  obtain ⟨C,N,hC,h⟩ := Petersson.estimates (2-4*α) 1 (by linarith) (by norm_num) H
  filter_upwards [small_products hw ha,hw.eventually (eventually_ge_atTop C),
    hw.eventually (eventually_ge_atTop N)] with k hk hc hn
  let w := K (J k)
  have hw1 : 1 ≤ w := hC.trans hc
  have hw0 : 0 < w := one_pos.trans_le hw1
  have hc0 : 0 < C := one_pos.trans_le hC
  refine ⟨C*w^(-(1:ℝ)-4),by positivity,?_,?_⟩
  · have hs : products (primeAt (w^α)) ⊆ Icc 1 ⌊w⌋₊ := by
      intro i hi
      obtain ⟨hl,hu⟩ := product_size hi
      refine mem_Icc.mpr ⟨hl,(Nat.le_floor_iff hw0.le).mpr ((hu.trans hk).trans ?_)⟩
      simpa using Real.rpow_le_rpow_of_exponent_le hw1 (show α+1/2 ≤ 1 by linarith)
    have hb : ((products (primeAt (w^α))).card:ℝ) ≤ w := by
      refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
      simpa using Nat.floor_le hw0.le
    refine (mul_le_mul hb (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity) hw0.le).trans ?_
    rw [← mul_assoc,← sq,← Real.rpow_natCast w 2,← Real.rpow_add hw0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hw1 (by norm_num)
  · intro i hi j hj
    obtain ⟨hi₀,hi'⟩ := product_size hi
    obtain ⟨hj₀,hj'⟩ := product_size hj
    refine (h _ hn).2 i j (by exact_mod_cast hi₀) hj₀ ?_
    refine (mul_le_mul (hi'.trans hk) (hj'.trans hk) (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hw0]; congr 1; ring

end QuadraticTwists.Arithmetic.Joint.PrimeSpan
