import QuadraticTwists.BoxWindow
import QuadraticTwists.DyadicTail

/-! # The discarded dual packets in §5 -/
noncomputable section
namespace QuadraticTwists.DoublePoisson
open Arithmetic Poisson Filter MeasureTheory Finset Sieve DyadicTail Real
variable {D E : Primitive} {Q c : ℕ} (J L : Instance) {u v : ℕ}

theorem p_bound [NeZero c] (i : Period Q D) (j : Period Q E) (v a b : ℤ) :
    ‖P c i j v a b‖ ≤ 1 := by
  have ht := weighted_bound (c:=c) additive i j v a b
  rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast] at ht
  have hg : (c.gcd Q:ℝ) ≤ c := by exact_mod_cast Nat.gcd_le_left Q (NeZero.pos c)
  have hi : 1 ≤ (D.q:ℝ) := by exact_mod_cast D.pos
  have hj : 1 ≤ (E.q:ℝ) := by exact_mod_cast E.pos
  have hh := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hi hj)
  have he : (Q:ℝ)/√((D.q:ℝ)*E.q) ≤ Q := div_le_self (by positivity) hh
  have hc := NeZero.pos c
  have hQ := qpos i
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (c:ℝ)*Q)
  exact ht.trans ((mul_le_mul he hg (by positivity) (by positivity)).trans_eq (by ring))

theorem orig_bound (D E : Primitive) (v : ℕ) (c : ℕ) (hc : 0 < c)
    (f : ℝ × ℝ → ℂ) (p : ℕ × ℕ) :
    ‖original D E v c f p‖ ≤ ‖f (p.1,p.2)‖ := by
  rw [original,norm_mul,norm_mul,norm_mul,norm_div,Complex.norm_natCast]
  exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀
    (mul_le_one₀ (D.bound _) (norm_nonneg _) (E.bound _)) (by positivity)
    ((div_le_one (by positivity : 0 < (c:ℝ))).mpr (Petersson.kloosterman_bound _ _ _)))

def retained (J : Instance) (v : ℕ) (T ξ : ℝ) (S : ℕ → Finset (ℤ × ℤ)) : Prop :=
  ∀ k b, b ∉ S k → Removed J v T ξ (Dyadic.scale b.1) (Dyadic.scale b.2) k

def omitW (S : ℕ → Finset (ℤ × ℤ)) (k : ℕ) := remainder Dyadic.partition (S k)

theorem guarded {T ξ : ℝ} (ht : 0 < T) {S : ℕ → Finset (ℤ × ℤ)}
    (h : retained J v T ξ S) : Guard J v T (ξ/2) (omitW S) := by
  apply guard_from_boxes J v ht (fun k => remainder_bound _ _)
  intro k p hx hy hn
  have hh : ∃ b, b ∉ S k ∧ Dyadic.box b p ≠ 0 := by
    by_contra! hh
    have he := (hasSum_sum_of_ne_finset_zero hh).unique (Dyadic.unity p hx hy)
    exact hn (by simp [omitW,remainder,Dyadic.partition,← Complex.ofReal_sum,he])
  obtain ⟨b,hb,hb'⟩ := hh
  have hs := Dyadic.box_support b (show p ∈ Function.support (Dyadic.box b) from hb')
  exact ⟨_,_,hs.1.1,(hs.1.2.trans_eq (mul_comm _ _)),hs.2.1,
    (hs.2.2.trans_eq (mul_comm _ _)),h k b hb⟩


def lost (J L : Instance) (i : Period Q D) (j : Period Q E) (u v : ℕ)
    (S : ℕ → Finset (ℤ × ℤ)) (k : ℕ) :=
  (∑' b, ∑' z, packet Dyadic.partition J L i j u v (k+1) b z) -
    ∑ b ∈ S k, ∑' z, packet Dyadic.partition J L i j u v (k+1) b z

theorem lost_norm (A : Formula) (H : MellinBounds.Inputs)
    (i : Period Q D) (j : Period Q E) (hu : 0 < u) (hv : 0 < v)
    (S : ℕ → Finset (ℤ × ℤ)) (k : ℕ)
    (ho : Summable (original D E v (k+1) (Kernel.F J L u v (k+1))))
    (he : Summable (fun m : ℕ × ℕ => dropped J L u v (omitW S) k (m.1,m.2))) :
    ‖lost J L i j u v S k‖ ≤
      (∑' m : ℕ × ℕ, dropped J L u v (omitW S) k (m.1,m.2)) +
      ∫ p, dropped J L u v (omitW S) k p := by
  rw [lost,packet_remainder Dyadic.partition J L A H i j hu hv (S k) ho]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · let f := fun p => omitW S k p * Kernel.F J L u v (k+1) p
    have hf := orig_bound D E v (k+1) (Nat.succ_pos k) f
    have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hf he
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hf he)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (p_bound i j v 0 0)).trans
      (norm_integral_le_integral_norm _)


theorem total_bound {f : ℕ → ℂ} {g h : ℕ → ℝ} {C K : ℝ}
    (hb : ∀ k, ‖f k‖ ≤ g k + h k) (hg : Summable g) (hh : Summable h)
    (hg' : ∑' k, g k ≤ C*K) (hh' : ∑' k, h k ≤ C*K) :
    Summable f ∧ (∑' k, ‖f k‖) ≤ 2*C*K := by
  have hn := Summable.of_nonneg_of_le (fun k => norm_nonneg (f k)) hb (hg.add hh)
  refine ⟨summable_norm_iff.mp hn,(hn.tsum_le_tsum hb (hg.add hh)).trans ?_⟩
  rw [hg.tsum_add hh,two_mul,add_mul]
  exact add_le_add hg' hh'

theorem row_summable {α β γ : Type} [NormedAddCommGroup γ] [CompleteSpace γ]
    (f : α × β → γ) (h : Summable f) (a : α) : Summable (fun m => f (a,m)) :=
  h.comp_injective (fun _ _ he => congrArg Prod.snd he : Function.Injective (fun x : β => (a,x)))

theorem apply_bound (A : Formula) (H : MellinBounds.Inputs)
    (i : Period Q D) (j : Period Q E) (hu : 0 < u) (hv : 0 < v)
    (S : ℕ → Finset (ℤ × ℤ)) {C K : ℝ}
    (ha : Summable (fun p : ℕ × ℕ × ℕ =>
      original D E v (p.1+1) (Kernel.F J L u v (p.1+1)) p.2))
    (hl : Summable (fun z : ℕ × ℕ × ℕ => dropped J L u v (omitW S) z.1 (z.2.1,z.2.2)))
    (hl' : (∑' k : ℕ, ∑' z : ℕ × ℕ, dropped J L u v (omitW S) k (z.1,z.2)) ≤ C*K)
    (hz : Summable (fun k => ∫ p, dropped J L u v (omitW S) k p))
    (hz' : (∑' k, ∫ p, dropped J L u v (omitW S) k p) ≤ C*K) :
    Summable (lost J L i j u v S) ∧ (∑' k, ‖lost J L i j u v S k‖) ≤ 2*C*K := by
  let f : ℕ × ℕ × ℕ → ℂ := fun p => original D E v (p.1+1) (Kernel.F J L u v (p.1+1)) p.2
  let g : ℕ × ℕ × ℕ → ℝ := fun z => dropped J L u v (omitW S) z.1 (z.2.1,z.2.2)
  let h := fun k => ∫ p, dropped J L u v (omitW S) k p
  exact @total_bound (lost J L i j u v S) (fun k => ∑' m, g (k,m)) h C K
    (fun k => lost_norm J L A H i j hu hv S k (row_summable f ha k)
      (row_summable g hl k)) (Summable.prod (f := g) hl) hz hl' hz'

/-- Uniform estimate after deletion of all boxes outside a window
satisfying the support criterion. The count of boxes is unrestricted. -/
theorem omitted (A : Formula) (H : MellinBounds.Inputs) {ξ R : ℝ}
    (hξ : 0 < ξ) (hR : 0 < R) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J L : Instance, K₀ ≤ K J → K L = K J →
      ∀ u v : ℕ, 0 < u → 0 < v → (v:ℝ) ≤ K J → ∀ T : ℝ,
      K J*J.D.q ≤ T → K L*L.D.q ≤ T → T ≤ K J^2 →
      ∀ (i : Period Q D) (j : Period Q E),
      (∀ n : ℕ, D.χ n = J.D.value n) → (∀ n : ℕ, E.χ n = L.D.value n) →
      ∀ S : ℕ → Finset (ℤ × ℤ), retained J v T ξ S →
      Summable (lost J L i j u v S) ∧
        (∑' k, ‖lost J L i j u v S k‖) ≤ C * K J^(-R) := by
  obtain ⟨C,K₀,hC,h⟩ := DyadicTail.uniform H (half_pos hξ) hR
  refine ⟨2*C,max K₀ 6,by positivity,?_⟩
  intro J L hk he u v hu hv hv' T h₁ h₂ h₃ i j hχ hψ S hs
  obtain ⟨hk,hk'⟩ := max_le_iff.mp hk
  have ht : 0 < T := lt_of_lt_of_le (mul_pos (zero_lt_one.trans (weight_gt J))
    (Nat.cast_pos.mpr J.D.positive)) h₁
  have hd := h J L hk he u v hu hv hv' T h₁ h₂ h₃ (omitW S)
    (guarded J ht hs) (fun k => remainder_measurable Dyadic.partition (S k))
  have ha := OffSeries.mixed_absolute J L D E hχ hψ H hk' (hk'.trans_eq he.symm) hu hv
  exact apply_bound J L A H i j hu hv S ha hd.1.1 hd.1.2 hd.2.1 hd.2.2

end QuadraticTwists.DoublePoisson
