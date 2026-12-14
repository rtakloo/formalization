import QuadraticTwists.DropBound

/-! # Independent conductor cutoffs for the omitted boxes of §20.1

The summable majorant can use a common large scale T. The extra powers
of decay must use the actual scale in each variable.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.ProductTail
open Real Finset Filter Topology MeasureTheory Sieve Petersson Complement DyadicTail
open scoped Classical
variable {J L : Instance} {u v : ℕ} {T x y C R ξ : ℝ} {w : ℕ → ℝ × ℝ → ℂ}

def size (J : Instance) := K J * J.D.q

theorem size_pos (J : Instance) : 0 < size J :=
  mul_pos (zero_lt_one.trans (weight_gt J)) (Nat.cast_pos.mpr J.D.positive)

theorem mixed_envelope (J : Instance) (hu : 1 ≤ y) (hx : 0 < x)
    (ht : size J ≤ T) (hc : 0 ≤ C) {M : ℝ} (hm : 0 < M) (h : Decay J C M) :
    |Vr J (y*x)| ≤ C * radial T x * (1+x/size J)^(-M) := by
  have hs := size_pos J
  have H : radial (size J) x ≤ radial T x := by
    simp only [radial,Set.indicator_of_mem (show x ∈ Set.Ioi 0 from hx),profile]
    have ht' := hs.trans_le ht
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity)
      (add_le_add_left (div_le_div_of_nonneg_left hx.le hs ht) 1) 2)
  exact (DyadicTail.envelope J hu hx (le_refl (size J)) hc hm h).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H hc) (by positivity))

def omitted (J L : Instance) (v : ℕ) (ξ x y : ℝ) (k : ℕ) :=
  K J^ξ ≤ 1+x/size J ∨ K J^ξ ≤ 1+y/size L ∨ 2 * heightR J v x y ≤ (↑(k+1:ℕ):ℝ)

def guarded (J L : Instance) (v : ℕ) (ξ : ℝ) (w : ℕ → ℝ × ℝ → ℂ) : Prop :=
  ∀ k p, ‖w k p‖ ≤ 1 ∧
    (0 < p.1 → 0 < p.2 → w k p ≠ 0 → omitted J L v ξ p.1 p.2 k)

theorem gain (J L : Instance) (v : ℕ) (hk : 4 ≤ K J)
    (hx : 0 < x) (hy : 0 < y) (hR : 0 < R) (hξ : 0 < ξ)
    (hex : (1/2:ℝ)^(K J-3) ≤ K J^(-R)) (k : ℕ) (hd : omitted J L v ξ x y k) :
    (1+x/size J)^(-(R/ξ)) * (1+y/size L)^(-(R/ξ)) * damping J (heightR J v x y) k ≤ K J^(-R) := by
  have hJ := size_pos J
  have hL := size_pos L
  have hp : 0 < K J := by linarith
  have hM : 0 < R/ξ := by positivity
  have d₁ : damping J (heightR J v x y) k ≤ 1 := by
    unfold damping
    split
    · exact pow_le_one₀ (by norm_num) (by norm_num)
    · exact le_rfl
  have h1 {x T : ℝ} (ht : 0 < T) (h : 0 < x) : (1+x/T)^(-(R/ξ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by linarith)
  have h2 {x T : ℝ} (ht : 0 < T) (h : K J^ξ ≤ 1+x/T) : (1+x/T)^(-(R/ξ)) ≤ K J^(-R) := by
    apply (Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith : -(R/ξ) ≤ 0)).trans_eq
    rw [← Real.rpow_mul hp.le, show ξ * -(R/ξ) = -R by field_simp; ring]
  rcases hd with h|h|h
  · exact (mul_le_of_le_one_right (by positivity) d₁).trans
      ((mul_le_of_le_one_right (by positivity) (h1 hL hy)).trans (h2 hJ h))
  · exact (mul_le_of_le_one_right (by positivity) d₁).trans
      ((mul_le_of_le_one_left (by positivity) (h1 hJ hx)).trans (h2 hL h))
  · rw [damping,if_pos h]
    apply (mul_le_of_le_one_left (by positivity) (mul_le_one₀ (h1 hJ hx) (by positivity) (h1 hL hy))).trans
    have e : (↑(order J - 2):ℝ) = K J-3 := by
      rw [Nat.cast_sub (order_ge hk)]
      push_cast
      linarith [order_eq J]
    rw [← Real.rpow_natCast,e]
    exact hex

theorem kernel_bound (d : Data J L u v T ξ R C) (hx : 0 < x) (hy : 0 < y)
    (k : ℕ) (hd : omitted J L v ξ x y k) :
    ‖Kernel.F J L u v (k+1) (x,y)‖ ≤
      (C^2 * product T (x,y) * K J^(-R) / √(x*y)) * Petersson.diff (heightR J v x y) k := by
  have hm := div_pos d.saving d.exponent
  have h₁ := mixed_envelope J (show 1 ≤ (u:ℝ) by exact_mod_cast d.u_pos) hx d.xscale d.cost.le hm d.left
  have h₂ := mixed_envelope L le_rfl hy d.yscale d.cost.le hm d.right
  rw [one_mul] at h₂
  have h₃ := radial_modulus J d.k d.v_pos hx hy k
  rw [Kernel.F,if_pos ⟨hx,hy⟩,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _),abs_mul]
  have hs := Real.sqrt_nonneg (x*y)
  have h₄ := mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
  apply (mul_le_mul (div_le_div_of_nonneg_right h₄ hs) h₃ (abs_nonneg _)
    (div_nonneg ((by positivity : 0 ≤ |Vr J (u*x)| * |Vr L y|).trans h₄) hs)).trans
  have hg := gain J L v d.k hx hy d.saving d.exponent d.power k hd
  have hn : 0 ≤ product T (x,y) := mul_nonneg (radial_nonneg _ _) (radial_nonneg _ _)
  have hn' : 0 ≤ Petersson.diff (heightR J v x y) k := by
    have hh := heightR_pos J d.v_pos hx hy
    rw [Petersson.diff_eq hh]
    positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg (mul_nonneg (sq_nonneg _) hn)) hs) hn')
  simp only [product]
  exact le_of_eq (by ring)


theorem two_section_bound (d : Data J L u v T ξ R C) (hw : guarded J L v ξ w)
    (p : ℝ × ℝ) (N : ℕ) :
    (∑ k ∈ range N, dropped J L u v w k p) ≤ budget J C R * product T p := by
  have hn : 0 ≤ product T p := mul_nonneg (radial_nonneg _ _) (radial_nonneg _ _)
  by_cases h : 0 < p.1 ∧ 0 < p.2
  · let h₀ := heightR J v p.1 p.2
    have hh : 0 < h₀ := heightR_pos J d.v_pos h.1 h.2
    let a := C^2 * product T p * K J^(-R) / √(p.1*p.2)
    have hk := zero_lt_one.trans (weight_gt J)
    have ha : 0 ≤ a := by unfold a; positivity
    calc
      _ ≤ ∑ k ∈ range N, a * Petersson.diff h₀ k := by
        refine sum_le_sum fun k _ => ?_
        by_cases hzero : w k p = 0
        · rw [dropped,hzero,zero_mul,norm_zero,Petersson.diff_eq hh]
          positivity
        rw [dropped,norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hw k p).1).trans
          (kernel_bound d h.1 h.2 k ((hw k p).2 h.1 h.2 hzero))
      _ = a * (potential h₀ 0 - potential h₀ N) := by
        rw [← Finset.mul_sum]
        exact congrArg _ (sum_range_sub' (potential h₀) N)
      _ ≤ a * (4*h₀) := by
        rw [show potential h₀ 0 = 4*h₀ by
          simp only [potential,Nat.cast_zero,add_zero]; field_simp; ring]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (by unfold potential; positivity)) ha
      _ = budget J C R * product T p * (√(v:ℝ)/K J) := by
        have hp : 0 < √(p.1*p.2) := Real.sqrt_pos.mpr (mul_pos h.1 h.2)
        unfold a h₀ heightR budget
        rw [mul_assoc (v:ℝ), Real.sqrt_mul (Nat.cast_nonneg _)]
        field_simp
        ring
      _ ≤ _ := by
        have h₁ : √(v:ℝ) ≤ K J :=
          Real.sqrt_le_iff.mpr ⟨hk.le,d.v_le.trans (le_self_pow₀ (weight_gt J).le (by decide))⟩
        exact mul_le_of_le_one_right (mul_nonneg (budget_pos _ _ _) hn) ((div_le_one hk).mpr h₁)
  · simpa [dropped,Kernel.F,h] using mul_nonneg (budget_pos J C R) hn


theorem two_discarded (d : Data J L u v T ξ R C) (hw : guarded J L v ξ w)
    (p : ℝ × ℝ) : Summable (fun k => dropped J L u v w k p) ∧
    (∑' k, dropped J L u v w k p) ≤ budget J C R * product T p := by
  have h := two_section_bound d hw p
  have hs := summable_of_sum_range_le (fun k => norm_nonneg _) h
  exact ⟨hs,hs.tsum_le_of_sum_range_le h⟩

theorem two_lattice (d : Data J L u v T ξ R C) (hw : guarded J L v ξ w) :
    Summable (fun z : ℕ × ℕ × ℕ => dropped J L u v w z.1 (z.2.1,z.2.2)) ∧
    (∑' k : ℕ, ∑' z : ℕ × ℕ, dropped J L u v w k (z.1,z.2)) ≤ budget J C R * T^2 := by
  exact array (fun k p => dropped J L u v w k (p.1,p.2)) (budget_pos _ _ _) d.pos
    (fun k p => norm_nonneg _) (fun p => two_discarded d hw (p.1,p.2))

theorem two_quadrant (H : MellinBounds.Inputs) (d : Data J L u v T ξ R C)
    (hw : guarded J L v ξ w) (hw' : ∀ k, Measurable (w k)) :
    Summable (fun k => ∫ p, dropped J L u v w k p) ∧
    (∑' k, ∫ p, dropped J L u v w k p) ≤ budget J C R * T^2 := by
  have hi (k : ℕ) : Integrable (dropped J L u v w k) := by
    apply (Kernel.integrable J L d.u_pos d.v_pos (k+1) H).norm.mono'
      (((hw' k).mul (Kernel.measurable J L d.u_pos d.v_pos (k+1))).norm.aestronglyMeasurable)
    refine Eventually.of_forall fun p => ?_
    simp only [dropped,norm_norm,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw k p).1
  have h (N : ℕ) : (∑ k ∈ range N, ∫ p, dropped J L u v w k p) ≤
      budget J C R * T^2 := by
    rw [← integral_finset_sum (range N) (fun k _ => hi k),← product_integral d.pos,
      ← integral_const_mul]
    exact integral_mono (integrable_finset_sum _ (fun k _ => hi k))
      ((product_integrable d.pos).const_mul _) (fun p => two_section_bound d hw p N)
  have hs := summable_of_sum_range_le (fun k => integral_nonneg (fun _ => norm_nonneg _)) h
  exact ⟨hs,hs.tsum_le_of_sum_range_le h⟩


theorem two_uniform (H : MellinBounds.Inputs) {ξ A : ℝ} (hξ : 0 < ξ) (hA : 0 < A) :
    ∃ D K₀ : ℝ, 0 < D ∧ ∀ J L : Instance, K₀ ≤ K J → K L = K J →
      ∀ u v : ℕ, 0 < u → 0 < v → (v:ℝ) ≤ K J → ∀ T : ℝ,
      K J*J.D.q ≤ T → K L*L.D.q ≤ T → T ≤ K J^2 →
      ∀ w : ℕ → ℝ × ℝ → ℂ, guarded J L v ξ w → (∀ k, Measurable (w k)) →
      (Summable (fun z : ℕ × ℕ × ℕ => dropped J L u v w z.1 (z.2.1,z.2.2)) ∧
       (∑' k : ℕ, ∑' z : ℕ × ℕ, dropped J L u v w k (z.1,z.2)) ≤ D * K J^(-A)) ∧
      (Summable (fun k => ∫ p, dropped J L u v w k p) ∧
       (∑' k, ∫ p, dropped J L u v w k p) ≤ D * K J^(-A)) := by
  obtain ⟨C,K₀,hC,h⟩ := setup H hξ hA
  have hb := B_pos
  refine ⟨4*B*C^2,K₀,by positivity,?_⟩
  intro J L hk eq u v hu hv hv' T ht₁ ht₂ ht₃ w hw hw'
  have d := h J L hk eq u v hu hv hv' T ht₁ ht₂ ht₃
  have h₁ := two_lattice d hw
  have h₂ := two_quadrant H d hw hw'
  have h₃ := budget_le d
  rw [show 4-(A+4) = -A by ring] at h₃
  exact ⟨⟨h₁.1,h₁.2.trans h₃⟩,⟨h₂.1,h₂.2.trans h₃⟩⟩


end QuadraticTwists.Arithmetic.ProductTail
