import HilbertHeckeRange
import Mathlib.Algebra.Order.Chebyshev

/-! §29, v1 lines 6810–6825. A finite complex sieve for arbitrary
nonzero ideals. The trace error is uniform per reduced index, before
summing over the common divisors. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F]
local notation "I" => Ideal (𝓞 F)

theorem adjoint_sieve_diag (a b d : I) (ha : a ≠ 0) (hd : d ∣ a) (he : d ∣ b) :
    factorOut d a * factorOut d b = ⊤ ↔ d = a ∧ a = b := by
  constructor
  · intro h
    have x : factorOut d a = ⊤ := top_unique (h ▸ Ideal.mul_le_right)
    have y : factorOut d b = ⊤ := top_unique (h ▸ Ideal.mul_le_left)
    have u := factor_spec hd
    have v := factor_spec he
    rw [x,← Ideal.one_eq_top,mul_one] at u
    rw [y,← Ideal.one_eq_top,mul_one] at v
    exact ⟨u,u.symm.trans v⟩
  · rintro ⟨rfl,rfl⟩
    have e : factorOut d d = 1 := mul_left_cancel₀ ha ((factor_spec hd).trans (mul_one d).symm)
    rw [e,one_mul,Ideal.one_eq_top]

variable (s : Finset ι) (t : Finset (Ideal (𝓞 F))) (v : ι → ℝ) (l : ι → Ideal (𝓞 F) → ℝ) (B E : ℝ)

omit [NumberField F] in
theorem adjoint_sieve_real (hE : 0 ≤ E)
    (h : ∀ a ∈ t, ∀ b ∈ t, |(∑ i ∈ s, v i * (l i a * l i b)) -
      (if a = b then B else 0)| ≤ E) (x : I → ℝ) :
    ∑ i ∈ s, v i * (∑ a ∈ t, x a * l i a)^2 ≤
      (B + E * t.card) * ∑ a ∈ t, x a ^ 2 := by
  have ex : (∑ i ∈ s, v i * (∑ a ∈ t, x a * l i a)^2) =
      ∑ a ∈ t, ∑ b ∈ t, x a*x b * ∑ i ∈ s, v i * (l i a * l i b) := by
    simp only [sq,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => by ring
  rw [ex]
  calc
    _ ≤ ∑ a ∈ t, ∑ b ∈ t,
        ((if a = b then B * x a ^ 2 else 0) + E * |x a| * |x b|) := by
      refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
      have m := mul_le_mul_of_nonneg_left (h a ha b hb) (abs_nonneg (x a*x b))
      rw [← abs_mul] at m
      have u := (le_abs_self _).trans m
      rw [abs_mul] at u
      split_ifs at u ⊢ with e
      · subst b
        linarith only [u]
      · linarith only [u]
    _ = B * (∑ a ∈ t, x a ^ 2) + E * (∑ a ∈ t, |x a|)^2 := by
      simp only [sum_add_distrib,sum_ite_eq,← mul_sum,← sum_mul]
      simp [sq,mul_assoc,mul_sum,sum_mul]
    _ ≤ _ := by
      have m : (∑ a ∈ t, |x a|)^2 ≤ (t.card:ℝ) * ∑ a ∈ t, |x a|^2 :=
        sq_sum_le_card_mul_sum_sq
      simp only [sq_abs] at m
      rw [add_mul,mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left m hE)

omit [NumberField F] in
theorem adjoint_sieve_complex (hE : 0 ≤ E)
    (h : ∀ a ∈ t, ∀ b ∈ t, |(∑ i ∈ s, v i * (l i a * l i b)) -
      (if a = b then B else 0)| ≤ E) (x : I → ℂ) :
    ∑ i ∈ s, v i * ‖∑ a ∈ t, x a * (l i a : ℂ)‖^2 ≤
      (B + E * t.card) * ∑ a ∈ t, ‖x a‖ ^ 2 := by
  have e (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,sq,sq]
  have u := adjoint_sieve_real s t v l B E hE h (fun a => (x a).re)
  have w := adjoint_sieve_real s t v l B E hE h (fun a => (x a).im)
  simp only [e,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add,mul_add,sum_add_distrib]
  exact add_le_add u w

set_option maxHeartbeats 600000 in
theorem adjoint_short_sieve (hE : 0 ≤ E) (D : Finset I) (ht : t ⊆ D)
    (hn : ∀ a ∈ t, a ≠ 0) (H : ℝ) (hH : 0 ≤ H)
    (hd : ∀ a ∈ t, ∀ b ∈ t, ((D.filter (fun d => d ∣ a ∧ d ∣ b)).card : ℝ) ≤ H)
    (hecke : ∀ i ∈ s, ∀ a ∈ t, ∀ b ∈ t, l i a * l i b =
      ∑ d ∈ D.filter (fun d => d ∣ a ∧ d ∣ b), l i (factorOut d a * factorOut d b))
    (ww : ∀ a ∈ t, ∀ b ∈ t, ∀ d ∈ D, d ∣ a → d ∣ b →
      let m := factorOut d a * factorOut d b
      |(∑ i ∈ s, v i * l i m) - B * (if m = ⊤ then 1 else 0)| ≤ E)
    (Ω : Finset ι) (d₀ : ι → ℝ)
    (major : ∀ i ∈ s, (if i ∈ Ω then d₀ i else 0) ≤ v i) (sub : Ω ⊆ s)
    (x : I → ℂ) :
    ∑ i ∈ Ω, d₀ i * ‖∑ a ∈ t, x a * (l i a : ℂ)‖^2 ≤
      (B + H * E * t.card) * ∑ a ∈ t, ‖x a‖ ^ 2 := by
  classical
  have hf : s.filter (· ∈ Ω) = Ω := by ext i; simp [and_iff_right_of_imp (sub (a := i))]
  refine le_trans ?_ (adjoint_sieve_complex s t v l B (H*E) (mul_nonneg hH hE) ?_ x)
  · conv => lhs; rw [← hf,sum_filter]
    refine sum_le_sum fun i hi => ?_
    simpa only [ite_mul,zero_mul] using mul_le_mul_of_nonneg_right (major i hi)
      (sq_nonneg ‖∑ a ∈ t, x a * (l i a : ℂ)‖)
  intro a ha b hb
  let J := D.filter (fun d => d ∣ a ∧ d ∣ b)
  let m := fun d => factorOut d a * factorOut d b
  have diag : (∑ d ∈ J, B * (if m d = ⊤ then 1 else 0)) = if a = b then B else 0 := by
    have u : (∑ d ∈ J, B * (if m d = ⊤ then 1 else 0)) =
        ∑ d ∈ J, if d = a ∧ a = b then B else 0 := by
      refine sum_congr rfl fun d hd' => ?_
      obtain ⟨_,h1,h2⟩ := mem_filter.mp hd'
      simp [m,adjoint_sieve_diag a b d (hn a ha) h1 h2,mul_ite]
    rw [u]
    by_cases hab : a = b
    · subst b
      have hj : a ∈ J := mem_filter.mpr ⟨ht ha,dvd_rfl,dvd_rfl⟩
      simp [hj]
    · simp [hab]
  rw [sum_congr rfl (fun i hi => congrArg (v i * ·) (hecke i hi a ha b hb)),← diag]
  simp only [mul_sum]
  rw [sum_comm,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => E) ?_).trans ?_)
  · intro d hd'
    obtain ⟨hd',h1,h2⟩ := mem_filter.mp hd'
    exact ww a ha b hb d hd' h1 h2
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hd a ha b hb) hE

end QuadraticTwists.Hilbert.Hecke
