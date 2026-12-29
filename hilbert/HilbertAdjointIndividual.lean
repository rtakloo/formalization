import HilbertAdjointSieveRange
import QuadraticTwists.Hilbert

/-! §29, v1 lines 6822–6834. The support contains primes and their
squares with multiplicity one, even when different primes have equal norm. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F]
local notation "I" => Ideal (𝓞 F)
local notation "N" => Ideal.absNorm

theorem adjoint_prime_square (l : I → ℝ) (hl : l 1 = 1)
    (T : Finset I) (p : I) (hp : p ≠ 0) (hpr : p.IsPrime)
    (h1 : 1 ∈ T) (ht : p ∈ T)
    (he : l p * l p = ∑ d ∈ T.filter (fun d => d ∣ p ∧ d ∣ p),
      l (factorOut d p * factorOut d p)) :
    l (p^2) = l p ^ 2 - 1 := by
  have e : T.filter (fun d => d ∣ p ∧ d ∣ p) = {1,p} := by
    ext d
    simp only [mem_filter,and_self,mem_insert,mem_singleton]
    constructor
    · rintro ⟨_,hd⟩
      by_cases h : d = ⊤
      · exact Or.inl (h.trans Ideal.one_eq_top.symm)
      exact Or.inr ((hpr.isMaximal hp).eq_of_le h (Ideal.dvd_iff_le.mp hd)).symm
    · rintro (rfl|rfl)
      · exact ⟨h1,one_dvd _⟩
      · exact ⟨ht,dvd_rfl⟩
  have h : (1:I) ≠ p := fun h => hpr.ne_top (h.symm.trans Ideal.one_eq_top)
  have h' : factorOut 1 p = p := by simpa using factor_spec (one_dvd p)
  have h'' : factorOut p p = 1 := mul_left_cancel₀ hp ((factor_spec dvd_rfl).trans (mul_one p).symm)
  rw [e,sum_pair h,h',h'',one_mul,hl] at he
  rw [sq,sq,he,add_sub_cancel_right]

theorem adjoint_prime_sum (P : Finset I) (hp : ∀ p ∈ P, p ≠ 0 ∧ p.IsPrime)
    (f : I → ℝ) :
    ∑ a ∈ P ∪ P.image (fun p => p^2), f a = ∑ p ∈ P, (f p + f (p^2)) := by
  have h (p q : I) (u : p ∈ P) (v : q ∈ P) (hd : p ∣ q^2) : p = q := by
    have he := (Ideal.prime_of_isPrime (hp p u).1 (hp p u).2).dvd_of_dvd_pow hd
    exact (((hp q v).2.isMaximal (hp q v).1).eq_of_le
      (hp p u).2.ne_top (Ideal.dvd_iff_le.mp he)).symm
  have dis : Disjoint P (P.image (fun p => p^2)) := by
    refine disjoint_left.mpr ?_
    intro p u e
    obtain ⟨q,v,hq⟩ := mem_image.mp e
    have he := h p q u v (hq.symm ▸ dvd_rfl : p ∣ q^2)
    have hq2 : q * q = q := (sq q).symm.trans (hq.trans he)
    exact (hp q v).2.ne_top ((mul_left_cancel₀ (hp q v).1
      (hq2.trans (mul_one q).symm)).trans Ideal.one_eq_top)
  have inj : Set.InjOn (fun p : I => p^2) P := by
    intro p u q v e
    change p^2 = q^2 at e
    exact h p q u v (by rw [← e]; exact dvd_pow_self p (by decide))
  rw [sum_union dis,sum_image inj,sum_add_distrib]

set_option maxHeartbeats 800000 in
theorem adjoint_individual {S : Set I} (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    (K B D C c : ℝ) (hk : 1 < K) (hd : 0 ≤ D) (hc : 0 < c)
    (count : ∀ Y : ℝ, 1 ≤ Y → ((awayIdeals (F:=F) ∅ Y).card:ℝ) ≤ C * Y)
    (s Ω : Finset ι) (sub : Ω ⊆ s) (v d₀ : ι → ℝ)
    (major : ∀ i ∈ s, (if i ∈ Ω then d₀ i else 0) ≤ v i)
    (pos : ∀ i ∈ Ω, 0 ≤ d₀ i)
    (l : ι → I → ℝ) (ww : WW S K B D s v l)
    (hecke : ∀ i ∈ s, ∀ a ∈ awayIdeals S (K^(1/4:ℝ)),
      ∀ b ∈ awayIdeals S (K^(1/4:ℝ)), l i a * l i b =
      ∑ d ∈ (awayIdeals S (K^(1/4:ℝ))).filter (fun d => d ∣ a ∧ d ∣ b),
        l i (factorOut d a * factorOut d b))
    (P : Finset I) (hp : ∀ p ∈ P, p.IsPrime ∧ p ∈ awayIdeals S (K^(1/8:ℝ)))
    (hcount : c * K^(1/8:ℝ) ≤ P.card * Real.log K)
    (j : ι) (hj : j ∈ Ω) (h1 : l j 1 = 1) :
    d₀ j ≤ (4 * (B + D*C^2) / (3*c)) * Real.log K / K^(1/8:ℝ) := by
  have hk' := zero_lt_one.trans hk
  have hlog := Real.log_pos hk
  have hcard : 0 < P.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at hcount
    exact (not_lt.mpr hcount) (by positivity)
  let T := awayIdeals S (K^(1/4:ℝ))
  let t := P ∪ P.image (fun p => p^2)
  have hT : (1:I) ∈ T := by
    refine (awayIdeals_mem _).mpr ⟨one_ne_zero,?_,?_⟩
    · rw [map_one,Nat.cast_one]
      exact Real.one_le_rpow hk.le (by norm_num)
    intro p u h
    rw [Ideal.one_eq_top,Ideal.dvd_iff_le] at h
    exact (hs p u).2.ne_top (top_unique h)
  have hP (p) (u : p ∈ P) : p ≠ 0 ∧ p.IsPrime :=
    ⟨((awayIdeals_mem _).mp (hp p u).2).1,(hp p u).1⟩
  have ht : t ⊆ T := by
    intro a ha
    apply (awayIdeals_mem _).mpr
    rcases mem_union.mp ha with u|u
    · obtain ⟨h,v,e⟩ := (awayIdeals_mem _).mp (hp a u).2
      exact ⟨h,v.trans (Real.rpow_le_rpow_of_exponent_le hk.le (by norm_num)),e⟩
    obtain ⟨p,up,rfl⟩ := mem_image.mp u
    obtain ⟨h,v,e⟩ := (awayIdeals_mem _).mp (hp p up).2
    refine ⟨pow_ne_zero _ h,?_,fun q hq he => e q hq
      ((Ideal.prime_of_isPrime (hs q hq).1 (hs q hq).2).dvd_of_dvd_pow he)⟩
    rw [map_pow,Nat.cast_pow]
    refine (pow_le_pow_left₀ (by positivity) v 2).trans_eq ?_
    rw [← Real.rpow_mul_natCast hk'.le]
    norm_num
  have hsq (p) (u : p ∈ P) : l j (p^2) = (l j p)^2 - 1 := by
    have ht' := ht (mem_union_left _ u)
    exact adjoint_prime_square _ h1 T p (hP p u).1 (hP p u).2 hT ht'
      (hecke j (sub hj) _ ht' _ ht')
  let x := fun a => (l j a : ℂ)
  have H := (adjoint_sieve_range hs K B D C hk.le hd count s Ω sub v d₀ major l ww t ht
    (fun i hi a ha b hb => hecke i hi _ (ht ha) _ (ht hb)) x).trans
    (adjoint_sieve_uniform K B D C hk.le hd t x)
  have M := (single_le_sum (f := fun i => d₀ i * ‖∑ a ∈ t, x a * (l i a : ℂ)‖^2)
    (fun i hi => mul_nonneg (pos i hi) (sq_nonneg _)) hj).trans H
  have e : (∑ a ∈ t, x a * (l j a : ℂ)) = (↑(∑ a ∈ t, (l j a)^2) : ℂ) := by
    simp [x,sq]
  rw [e,Complex.norm_real,Real.norm_eq_abs,sq_abs] at M
  simp only [x,Complex.norm_real,Real.norm_eq_abs,sq_abs] at M
  have sumE := adjoint_prime_sum P hP (fun a => (l j a)^2)
  rw [show (∑ a ∈ t, (l j a)^2) = ∑ p ∈ P, ((l j p)^2 + ((l j p)^2-1)^2) from
    sumE.trans (sum_congr rfl fun p u => by rw [hsq p u])] at M
  have bound := amplifier P (l j) hcard (pos j hj) M
  rw [le_div_iff₀ (by positivity)] at bound
  rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hcount (pos j hj),
    mul_le_mul_of_nonneg_right bound hlog.le]

end QuadraticTwists.Hilbert.Hecke
