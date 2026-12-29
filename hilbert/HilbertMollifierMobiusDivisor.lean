import HilbertMollifierCoefficientBound

/-! §28, TeX lines 6532–6534, with the replacements of lines 6512 and
6520. The identity `∑_{a ∣ d} μ(d/a) τ(d/a) = μ(d)` for squarefree `d`,
on the divisor cube and on the actual ideals prime to `S` of norm at
most `X` (the eligible set is closed under divisors). Substitution then
gives the first main term for arbitrary replacement coefficients:
`∑ x'_a / N a = ∑ μ(d) z'_d / N d` over the eligible ideals. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real QuadraticTwists.Squarefree
open scoped Classical
variable {P : Type} [Fintype P]
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X : ℝ}
local notation "I" => Ideal (𝓞 F)
local notation "N" => Ideal.absNorm
set_option maxHeartbeats 900000

theorem index_rest_mul (p : P → ℝ) {a d : Divisor P} (h : submask a d) :
    index p (Hecke.rest a d) * index p a = index p d := by
  unfold index
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun q _ => ?_
  by_cases ha : a q = true
  · have hd := h q ha
    simp [Hecke.rest,ha,hd]
  · by_cases hd : d q = true <;> simp [Hecke.rest,ha,hd]

theorem index_submask_le {p : P → ℝ} (hp : ∀ q, 1 < p q) {a d : Divisor P}
    (h : submask a d) : index p a ≤ index p d := by
  unfold index
  refine prod_le_prod (fun q _ => by split <;> linarith [hp q]) (fun q _ => ?_)
  by_cases ha : a q = true
  · have hd := h q ha
    simp [ha,hd]
  · by_cases hd : d q = true
    · simp [ha,hd]
      exact (hp q).le
    · simp [ha,hd]

theorem mob_divisor_sum (d : Divisor P) :
    ∑ a ∈ univ.filter (fun a : Divisor P => submask a d),
      mob (Hecke.rest a d) * divisors (Hecke.rest a d) = mob d := by
  let g : P → Bool → ℝ := fun q b =>
    if d q then (if b then 1 else -2) else (if b then 0 else 1)
  have hm : mob d = ∏ q, ∑ b, g q b := by
    unfold mob
    refine prod_congr rfl fun q _ => ?_
    rw [Fintype.sum_bool]
    by_cases hd : d q = true
    · rw [show g q true = 1 by simp [g,hd],show g q false = -2 by simp [g,hd],if_pos hd]
      norm_num
    · simp [g,hd]
  rw [hm,Fintype.prod_sum,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : submask a d
  · rw [if_pos h]
    unfold mob divisors
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun q _ => ?_
    by_cases ha : a q = true
    · have hd := h q ha
      simp [Hecke.rest,ha,hd,g]
    · by_cases hd : d q = true <;> simp [Hecke.rest,ha,hd,g]
  · rw [if_neg h]
    unfold submask at h
    push_neg at h
    obtain ⟨q,hq,hd⟩ := h
    exact (prod_eq_zero (mem_univ q) (by simp [g,hq,hd])).symm

theorem ideal_mobius_divisor (S : Set I) (X : ℝ) {d : Divisor (Places S X)}
    (hd : index normP d ≤ X) :
    ∑ a ∈ (eligible S X).filter (fun a => a ∣ sf d),
      mob (Hecke.rest (bits a) d) * divisors (Hecke.rest (bits a) d) = mob d := by
  have hp (q : Places S X) : 1 < normP q := one_lt_two.trans_le (normP_lower q)
  unfold eligible
  rw [sum_filter,sum_image (fun _ _ _ _ h => sf_injective h),sum_filter,
    ← mob_divisor_sum d,sum_filter]
  refine sum_congr rfl fun u _ => ?_
  rw [sf_dvd_mask,bits_sf]
  by_cases h : submask u d
  · rw [if_pos ((index_submask_le hp h).trans hd),if_pos h]
  · rw [if_neg h,ite_self]

theorem replaced_first_sum (S : Set I) (X : ℝ) (z : I → ℝ) :
    ∑ a ∈ eligible S X, replacedIdealX S X z a / (N a:ℝ) =
      ∑ J ∈ eligible S X, mob (bits (S:=S) (X:=X) J) * z J / (N J:ℝ) := by
  have hp (q : Places S X) : 1 < normP q := one_lt_two.trans_le (normP_lower q)
  have hi (m : Divisor (Places S X)) : 0 < index normP m :=
    prod_pos fun j _ => by split <;> linarith [hp j]
  simp only [replacedIdealX,sum_div]
  rw [sum_comm' (s' := fun J => (eligible S X).filter (fun a => a ∣ J))
    (t' := eligible S X) (by intro a J; simp only [mem_filter]; tauto)]
  refine sum_congr rfl fun J hJ => ?_
  obtain ⟨d,hd,rfl⟩ := (product_iff J).mp ((eligible_iff J).mp hJ)
  rw [bits_sf,← ideal_mobius_divisor S X hd,sum_mul,sum_div]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨hae,hdiv⟩ := mem_filter.mp ha
  obtain ⟨u,hu,rfl⟩ := (product_iff a).mp ((eligible_iff a).mp hae)
  have h := (sf_dvd_mask u d).mp hdiv
  have h1 := (hi (Hecke.rest u d)).ne'
  have h2 := (hi u).ne'
  rw [bits_sf,sf_norm,sf_norm,← index_rest_mul normP h]
  field_simp

end QuadraticTwists.Hilbert.Hecke
