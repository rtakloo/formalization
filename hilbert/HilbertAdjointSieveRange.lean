import HilbertAdjointShortSieve
import HilbertIdealTrace
import HilbertMollifierReciprocal

/-! §29, v1 lines 6810–6825. A crude common-divisor bound by the
entire short ideal range suffices for the uniform sieve constant.
We use the fixed-exponent WW estimate and a linear ideal count. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F]
local notation "I" => Ideal (𝓞 F)
local notation "N" => Ideal.absNorm

theorem adjoint_sieve_reduced {S : Set I} (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    {K : ℝ} (hk : 1 ≤ K) {a b d : I}
    (ha : a ∈ awayIdeals S (K^(1/4:ℝ))) (hb : b ∈ awayIdeals S (K^(1/4:ℝ)))
    (hda : d ∣ a) (hdb : d ∣ b) :
    let m := factorOut d a * factorOut d b
    1 ≤ (N m:ℝ) ∧ (N m:ℝ) ≤ K^(1/2:ℝ) ∧ ∀ p ∈ S, ¬ p ∣ m := by
  intro m
  let t := awayIdeals S (K^(1/4:ℝ))
  have ht : ∀ x ∈ t, x ≠ 0 ∧ (N x:ℝ) ≤ K^(1/4:ℝ) := by
    intro x hx
    obtain ⟨u,v,_⟩ := (awayIdeals_mem _).mp hx
    exact ⟨u,v⟩
  have hz : ((a,b),d) ∈ triples t {d} :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha,hb⟩,mem_singleton_self d⟩,hda,hdb⟩
  have hi : (N m:ℝ) ≤ (K^(1/4:ℝ))^2 := (hecke_range t {d} ht _ hz).1
  have he : d^2 * m = a*b := (hecke_range t {d} ht _ hz).2
  have hm : m ≠ 0 := by
    intro e
    rw [e,mul_zero] at he
    exact mul_ne_zero (ht a ha).1 (ht b hb).1 he.symm
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hm)
  · rwa [← Real.rpow_mul_natCast (zero_le_one.trans hk),
      show (1/4:ℝ) * (↑(2:ℕ):ℝ) = 1/2 by norm_num] at hi
  · intro p hp hpm
    have hd : p ∣ a*b := he ▸ dvd_mul_of_dvd_right hpm (d^2)
    exact ((Ideal.prime_of_isPrime (hs p hp).1 (hs p hp).2).dvd_or_dvd hd).elim
      ((awayIdeals_mem _ |>.mp ha).2.2 p hp) ((awayIdeals_mem _ |>.mp hb).2.2 p hp)

set_option maxHeartbeats 600000 in
theorem adjoint_sieve_range {S : Set I} (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    (K B D C : ℝ) (hk : 1 ≤ K) (hd : 0 ≤ D)
    (count : ∀ Y : ℝ, 1 ≤ Y → ((awayIdeals (F:=F) ∅ Y).card:ℝ) ≤ C * Y)
    (s Ω : Finset ι) (sub : Ω ⊆ s) (v d₀ : ι → ℝ)
    (major : ∀ i ∈ s, (if i ∈ Ω then d₀ i else 0) ≤ v i)
    (l : ι → I → ℝ) (ww : WW S K B D s v l)
    (t : Finset I) (ht : t ⊆ awayIdeals S (K^(1/4:ℝ)))
    (hecke : ∀ i ∈ s, ∀ a ∈ t, ∀ b ∈ t, l i a * l i b =
      ∑ d ∈ (awayIdeals S (K^(1/4:ℝ))).filter (fun d => d ∣ a ∧ d ∣ b),
        l i (factorOut d a * factorOut d b))
    (x : I → ℂ) :
    ∑ i ∈ Ω, d₀ i * ‖∑ a ∈ t, x a * (l i a : ℂ)‖^2 ≤
      (B + D * C^2 * K^(-(1/2):ℝ)) * ∑ a ∈ t, ‖x a‖ ^ 2 := by
  have hp := zero_lt_one.trans_le hk
  let X := K^(1/4:ℝ)
  let T := awayIdeals S X
  have hX : 1 ≤ X := Real.one_le_rpow hk (by norm_num)
  have ht' : T ⊆ awayIdeals ∅ X := by
    intro a ha
    obtain ⟨h,u,_⟩ := (awayIdeals_mem _).mp ha
    exact (awayIdeals_mem _).mpr ⟨h,u,by simp⟩
  have hT : (T.card:ℝ) ≤ C * X :=
    (Nat.cast_le.mpr (card_le_card ht')).trans (count X hX)
  have hC : 0 ≤ C * X := le_trans (by positivity) hT
  have hE : 0 ≤ D*K⁻¹ := by positivity
  refine (adjoint_short_sieve s t v l B _ hE T ht
    (fun a ha => ((awayIdeals_mem _).mp (ht ha)).1)
    (C*X) hC (fun a _ b _ => (Nat.cast_le.mpr (card_filter_le _ _)).trans hT)
    hecke ?_ Ω d₀ major sub x).trans ?_
  · intro a ha b hb d _ hda hdb m
    obtain ⟨h1,h2,h3⟩ := adjoint_sieve_reduced hs hk (ht ha) (ht hb) hda hdb
    have hm : (N m:ℝ) ≤ K := h2.trans (Real.rpow_le_self_of_one_le hk (by norm_num))
    refine (ww m h1 hm h3).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ N m) hm (by norm_num : (0:ℝ) ≤ 3/2+1/4))
      (by positivity : 0 ≤ D * K^(-3+1/4:ℝ))).trans_eq ?_
    rw [mul_assoc,← Real.rpow_add hp,show (-3+1/4:ℝ)+(3/2+1/4) = -1 by norm_num,
      Real.rpow_neg_one]
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply add_le_add le_rfl
    have htc : (t.card:ℝ) ≤ C * X := (Nat.cast_le.mpr (card_le_card ht)).trans hT
    refine (mul_le_mul_of_nonneg_left htc (mul_nonneg hC hE)).trans_eq ?_
    have ex : X^2 * K⁻¹ = K^(-(1/2):ℝ) := by
      unfold X
      rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_neg_one K,← Real.rpow_add hp]
      norm_num
    rw [← ex]
    ring

omit [NumberField F] in
theorem adjoint_sieve_uniform (K B D C : ℝ) (hk : 1 ≤ K) (hd : 0 ≤ D)
    (t : Finset I) (x : I → ℂ) :
    (B + D * C^2 * K^(-(1/2):ℝ)) * ∑ a ∈ t, ‖x a‖ ^ 2 ≤
      (B + D * C^2) * ∑ a ∈ t, ‖x a‖ ^ 2 := by
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos hk (by norm_num)))

end QuadraticTwists.Hilbert.Hecke
