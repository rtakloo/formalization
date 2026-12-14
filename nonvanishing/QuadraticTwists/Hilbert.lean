import QuadraticTwists.Moments

/-!
# Real-place shift lengths and counting in the Hilbert modular argument

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms
in a single weight*, §§27–30. The length selection uses multiplicative
intervals instead of a continuous interpolation of all side lengths.
-/
open Finset Filter Topology
noncomputable section
namespace QuadraticTwists.Hilbert

variable {ι : Type*}

/-- The product map fills the product interval, even when some factors are fixed. -/
theorem allocate (s : Finset ι) (l u : ι → ℝ)
    (hl : ∀ i ∈ s, 0 < l i) (hlu : ∀ i ∈ s, l i ≤ u i)
    (t : ℝ) (ht : ∏ i ∈ s, l i ≤ t) (ht' : t ≤ ∏ i ∈ s, u i) :
    ∃ w : ι → ℝ, (∀ i ∈ s, l i ≤ w i ∧ w i ≤ u i) ∧ (∏ i ∈ s, w i) = t := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty =>
    simp only [prod_empty] at ht ht'
    exact ⟨l, by simp, by simpa using le_antisymm ht ht'⟩
  | @insert i s his ih =>
    rw [prod_insert his] at ht ht'
    have hi := mem_insert_self i s
    have hl' : ∀ j ∈ s, 0 < l j := fun j hj => hl j (mem_insert_of_mem hj)
    have hlu' : ∀ j ∈ s, l j ≤ u j := fun j hj => hlu j (mem_insert_of_mem hj)
    have hp := prod_pos hl'
    have hp' := prod_pos (fun j hj => (hl' j hj).trans_le (hlu' j hj))
    have hp₀ := prod_le_prod (fun j hj => (hl' j hj).le) hlu'
    let x := max (l i) (t / ∏ j ∈ s, u j)
    have hx : 0 < x := (hl i hi).trans_le (le_max_left _ _)
    have hxu : x ≤ u i := max_le (hlu i hi) ((div_le_iff₀ hp').mpr ht')
    have hxt : x ≤ t / ∏ j ∈ s, l j := max_le ((le_div_iff₀ hp).mpr ht)
      (div_le_div_of_nonneg_left ((mul_pos (hl i hi) hp).le.trans ht) hp hp₀)
    have hxt' : t / ∏ j ∈ s, u j ≤ x := le_max_right _ _
    obtain ⟨w,hw,hw'⟩ := ih hl' hlu' (t / x)
      ((le_div_iff₀ hx).mpr (by rw [mul_comm]; exact (le_div_iff₀ hp).mp hxt))
      ((div_le_iff₀ hx).mpr (by rw [mul_comm]; exact (div_le_iff₀ hp').mp hxt'))
    refine ⟨fun j => if j = i then x else w j, ?_, ?_⟩
    · intro j hj
      by_cases e : j = i
      · subst j
        simpa only [if_true] using (show l i ≤ x ∧ x ≤ u i from ⟨le_max_left _ _,hxu⟩)
      · simpa only [if_neg e] using hw j ((mem_insert.mp hj).resolve_left e)
    · rw [prod_insert his,if_pos rfl,prod_congr (s₂ := s) rfl
        (g := w) (fun j hj => if_neg (show j ≠ i by rintro rfl; contradiction)),hw']
      exact mul_div_cancel₀ _ hx.ne'

/-- Inactive places can be represented by slope zero. -/
def bandwidth (s : Finset ι) (r H J : ι → ℝ) : ℝ :=
  ∏ i ∈ s, max 1 (r i * H i * J i)


/-- Length assignment in (27.7) for the two lattice shifts at the end
of §27. A cap L on the bandwidth may require simultaneous reductions in
the two side lengths. The required loss is exactly L/Lmax. -/
theorem choose_lengths (s : Finset ι) (r H J : ι → ℝ)
    (hH : ∀ i ∈ s, 0 < H i) (hJ : ∀ i ∈ s, 0 < J i)
    {L h j : ℝ} (hL : 1 ≤ L) (hL' : L ≤ bandwidth s r H J)
    (hh : 0 < h) (hj : 0 < j)
    (hh' : h ≤ ∏ i ∈ s, H i) (hj' : j ≤ ∏ i ∈ s, J i)
    (hc : h*j ≤ (∏ i ∈ s, H i) * (∏ i ∈ s, J i) * (L / bandwidth s r H J)) :
    ∃ A B : ι → ℝ, (∀ i ∈ s, 0 < A i ∧ A i ≤ H i ∧ 0 < B i ∧ B i ≤ J i) ∧
      h ≤ ∏ i ∈ s, A i ∧ j ≤ ∏ i ∈ s, B i ∧ bandwidth s r A B = L := by
  let U i := max 1 (r i * H i * J i)
  have hu (i : ι) : 1 ≤ U i := le_max_left _ _
  obtain ⟨w,hw,hw'⟩ := allocate s (fun _ => 1) U (fun _ _ => one_pos)
    (fun i _ => hu i) L (by simpa using hL) hL'
  let d i := w i / U i
  have hd (i) (hi : i ∈ s) : 0 < d i :=
    div_pos (one_pos.trans_le (hw i hi).1) (one_pos.trans_le (hu i))
  have hd' (i) (hi : i ∈ s) : d i ≤ 1 :=
    (div_le_one (one_pos.trans_le (hu i))).mpr (hw i hi).2
  let X := ∏ i ∈ s, H i
  let Y := ∏ i ∈ s, J i
  let D := ∏ i ∈ s, d i
  have hx : 0 < X := prod_pos hH
  have hy : 0 < Y := prod_pos hJ
  have hd₀ : D ≤ 1 := prod_le_one (fun i hi => (hd i hi).le) hd'
  have hd₁ : D = L / bandwidth s r H J := by
    unfold D d
    rw [prod_div_distrib,hw']
    rfl
  rw [← hd₁] at hc
  let t := max D (h/X)
  have ht : 0 < t := (div_pos hh hx).trans_le (le_max_right _ _)
  have ht' : t ≤ 1 := max_le hd₀ ((div_le_one hx).mpr hh')
  obtain ⟨x,hx₁,hx₂⟩ := allocate s d (fun _ => 1) hd hd' t
    (le_max_left _ _) (by simpa using ht')
  let A i := H i * x i
  let B i := J i * d i / x i
  have hxi (i) (hi : i ∈ s) : 0 < x i := (hd i hi).trans_le (hx₁ i hi).1
  refine ⟨A,B,?_,?_,?_,?_⟩
  · intro i hi
    exact ⟨mul_pos (hH i hi) (hxi i hi),mul_le_of_le_one_right (hH i hi).le (hx₁ i hi).2,
      div_pos (mul_pos (hJ i hi) (hd i hi)) (hxi i hi),
      (div_le_iff₀ (hxi i hi)).mpr (mul_le_mul_of_nonneg_left (hx₁ i hi).1 (hJ i hi).le)⟩
  · unfold A
    rw [prod_mul_distrib,hx₂,mul_comm]
    exact (div_le_iff₀ hx).mp (le_max_right D _)
  · unfold B
    rw [prod_div_distrib,prod_mul_distrib,hx₂]
    apply (le_div_iff₀ ht).mpr
    change j * max D (h / X) ≤ Y * D
    rw [mul_max_of_nonneg _ _ hj.le]
    refine max_le (mul_le_mul_of_nonneg_right hj' (prod_pos hd).le) ?_
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hx).mpr
    change h * j ≤ X * Y * D at hc
    linarith only [hc]
  · unfold bandwidth
    rw [← hw']
    refine prod_congr rfl fun i hi => ?_
    have hi' := (hxi i hi).ne'
    have he : r i * A i * B i = r i * H i * J i * d i := by
      unfold A B
      field_simp
      ring
    rw [he]
    by_cases e : 1 ≤ r i * H i * J i
    · have hu' : U i = r i * H i * J i := max_eq_right e
      unfold d
      rw [← hu',mul_div_cancel₀ _ (one_pos.trans_le (hu i)).ne',max_eq_right (hw i hi).1]
    · have hu' : U i = 1 := max_eq_left (le_of_not_ge e)
      have hw₀ : w i = 1 := le_antisymm ((hw i hi).2.trans_eq hu') (hw i hi).1
      unfold d
      rw [hw₀,hu',div_one,mul_one,max_eq_left (le_of_not_ge e)]


/-- §27, simultaneous assignment with a cap. Write E for the loss
K^τ and take the two initial side lengths to be c₀mᵥ and c₀Uᵥ.
The constants implicit in the initial volume estimates can be absorbed
into the displayed weak inequalities before invoking this lemma. -/
theorem capped_lengths (s : Finset ι) (r H J : ι → ℝ)
    (hH : ∀ i ∈ s, 0 < H i) (hJ : ∀ i ∈ s, 0 < J i)
    {G E V : ℝ} (he : 1 ≤ E) (hg : E ≤ G)
    (hx : G^2/E ≤ ∏ i ∈ s, H i) (hy : G^4/E ≤ ∏ i ∈ s, J i)
    (hv : G^4 ≤ V) (hm : G^4/E ≤ bandwidth s r H J)
    (hp : G^6 * bandwidth s r H J ≤ (∏ i ∈ s, H i) * (∏ i ∈ s, J i) * V * E) :
    ∃ A B : ι → ℝ, (∀ i ∈ s, 0 < A i ∧ A i ≤ H i ∧ 0 < B i ∧ B i ≤ J i) ∧
      G^2/E ≤ ∏ i ∈ s, A i ∧ G^4/E ≤ ∏ i ∈ s, B i ∧
      G^4/E ≤ bandwidth s r A B ∧ bandwidth s r A B ≤ V/E := by
  have e0 : 0 < E := one_pos.trans_le he
  have g0 : 0 < G := e0.trans_le hg
  have g4 : 1 ≤ G^4/E := by
    rw [one_le_div e0]
    exact hg.trans (le_self_pow₀ (he.trans hg) (by decide : 4 ≠ 0))
  let M := bandwidth s r H J
  let L := min M (V/E)
  have hL : G^4/E ≤ L := le_min hm (div_le_div_of_nonneg_right hv e0.le)
  have m0 : 0 < M := one_pos.trans_le (g4.trans hm)
  have hc : G^2/E*(G^4/E) ≤ (∏ i ∈ s, H i) * (∏ i ∈ s, J i) * (L/M) := by
    by_cases h : M ≤ V/E
    · rw [show L = M from min_eq_left h,div_self m0.ne',mul_one]
      exact mul_le_mul hx hy (by positivity) (prod_pos hH).le
    · rw [show L = V/E from min_eq_right (le_of_not_ge h)]
      change G^6 * M ≤ _ at hp
      field_simp
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hp e0.le]
  obtain ⟨A,B,hs,ha,hb,hc'⟩ := choose_lengths s r H J hH hJ (g4.trans hL) (min_le_left M _)
    (by positivity : 0 < G^2/E) (by positivity : 0 < G^4/E) hx hy hc
  exact ⟨A,B,hs,ha,hb,hc' ▸ hL,hc' ▸ min_le_right M (V/E)⟩

/-- In a dyadic cell, scaled widths in (u/2,u] and (v/2,v] imply
the lower bound on the product of local bandwidths, including inactive places. -/
theorem bandwidth_cell (s : Finset ι) (r H J u v a b : ι → ℝ)
    (hu : ∀ i ∈ s, 0 < u i ∧ u i ≤ 1) (hv : ∀ i ∈ s, 0 < v i ∧ v i ≤ 1)
    (ha : ∀ i ∈ s, u i / 2 ≤ a i) (hb : ∀ i ∈ s, v i / 2 ≤ b i) :
    bandwidth s r H J * (∏ i ∈ s, u i * v i / 4) ≤
      bandwidth s r (fun i => H i * a i) (fun i => J i * b i) := by
  unfold bandwidth
  rw [← prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i hi
    exact mul_nonneg (le_max_of_le_left zero_le_one) (div_nonneg
      (mul_nonneg (hu i hi).1.le (hv i hi).1.le) (by norm_num))
  intro i hi
  obtain ⟨u0,u1⟩ := hu i hi
  obtain ⟨v0,v1⟩ := hv i hi
  by_cases e : r i * H i * J i ≤ 1
  · rw [max_eq_left e,one_mul]
    apply le_max_of_le_left
    have h := mul_le_mul u1 v1 v0.le zero_le_one
    linarith
  · rw [max_eq_right (le_of_not_ge e)]
    apply le_max_of_le_right
    rw [show r i * (H i * a i) * (J i * b i) = (r i * H i * J i) * (a i * b i) by ring]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    rw [show u i * v i / 4 = u i / 2 * (v i / 2) by ring]
    exact mul_le_mul (ha i hi) (hb i hi) (by positivity) (by linarith [ha i hi])


/-- Dyadic averaging in §27. The cell parameter D denotes the product
of dyadic endpoints, divided by 4^d, and N absorbs the factor 4^d.
Only a count of points in each cell is used. -/
theorem dyadic_average {α β : Type*} (cells : Finset α) (box : α → Finset β)
    (D : α → ℝ) (freq : β → ℝ) {L N : ℝ} (hL : 0 < L)
    (hD : ∀ c ∈ cells, 0 < D c)
    (hcount : ∀ c ∈ cells, ((box c).card : ℝ) ≤ N * D c)
    (hband : ∀ c ∈ cells, ∀ i ∈ box c, L * D c ≤ freq i) :
    ∑ c ∈ cells, ∑ i ∈ box c, (freq i)⁻¹ ≤ cells.card * (N / L) := by
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro c hc
  have hd := hD c hc
  calc
    _ ≤ ∑ _i ∈ box c, (L * D c)⁻¹ :=
      Finset.sum_le_sum fun i hi => one_div_le_one_div_of_le (mul_pos hL hd)
        (hband c hc i hi) |>.trans_eq (one_div _)
        |>.trans' (one_div _).symm.le
    _ = ((box c).card : ℝ) * (L * D c)⁻¹ := by simp
    _ ≤ (N * D c) * (L * D c)⁻¹ :=
      mul_le_mul_of_nonneg_right (hcount c hc) (by positivity)
    _ = N / L := by field_simp; ring

/-- Product separation excludes the nonzero dual frequencies from
the inner box, without a lower bound on any one coordinate. -/
theorem no_dual (s : Finset ι) (x B : ι → ℝ) {δ : ℝ}
    (hn : δ ≤ ∏ i ∈ s, |x i|) (hb : ∏ i ∈ s, B i < δ) :
    ∃ i ∈ s, B i < |x i| := by
  by_contra! h
  exact (not_le_of_gt hb) (hn.trans (Finset.prod_le_prod (fun i _ => abs_nonneg _) h))

/-- End of §27 after (27.8) and the two frequency estimates. A unit
loss factor E can include the logarithmic number of dyadic cells. -/
theorem fourth_power_saving {S H J L G E C tail logcost : ℝ}
    (hg : 0 < G) (he : 1 ≤ E) (hc : 0 ≤ C) (hl : 0 ≤ logcost)
    (hl' : logcost ≤ E^3)
    (hx : G^2/E ≤ H) (hy : G^4/E ≤ J) (hz : G^4/E ≤ L)
    (ht : tail ≤ 1/G^4)
    (h : S^4 ≤ C * (H⁻¹^2 + J⁻¹ + logcost / L + tail)) :
    (S * G)^4 ≤ 4*C*E^4 := by
  have he0 := one_pos.trans_le he
  have e4 : 1 ≤ E^4 := one_le_pow₀ he
  have e2 : E^2 ≤ E^4 := pow_le_pow_right₀ he (by decide)
  have e1 : E ≤ E^4 := le_self_pow₀ he (by decide)
  have hu : H⁻¹^2 ≤ E^4 / G^4 := by
    rw [inv_pow,← one_div]
    calc
      _ ≤ 1/(G^2/E)^2 := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity) hx 2)
      _ = E^2 / G^4 := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right e2 (by positivity)
  have hv : J⁻¹ ≤ E^4 / G^4 := by
    rw [← one_div]
    calc
      _ ≤ 1/(G^4/E) := one_div_le_one_div_of_le (by positivity) hy
      _ = E / G^4 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right e1 (by positivity)
  have hw : logcost / L ≤ E^4/G^4 := by
    calc
      _ ≤ logcost / (G^4/E) := div_le_div_of_nonneg_left hl (by positivity) hz
      _ ≤ E^3 / (G^4/E) := div_le_div_of_nonneg_right hl' (by positivity)
      _ = _ := by field_simp; ring
  have ht' := ht.trans (div_le_div_of_nonneg_right e4 (pow_nonneg hg.le 4))
  rw [mul_pow,← le_div_iff₀ (by positivity : 0 < G^4)]
  apply h.trans
  rw [show 4*C*E^4/G^4 = C * (4*(E^4/G^4)) by ring]
  apply mul_le_mul_of_nonneg_left _ hc
  linarith only [hu,hv,hw,ht']

/-- The individual harmonic weight bound of §29 from the short sieve
after testing it on the prime and prime-square eigenvalues of one form.
The prime set can omit arbitrary bad places. -/
theorem amplifier (s : Finset ι) (t : ι → ℝ) {w C : ℝ}
    (hn : 0 < s.card) (hw : 0 ≤ w)
    (hsieve :
      w * (∑ i ∈ s, ((t i)^2 + ((t i)^2-1)^2))^2 ≤
        C * (∑ i ∈ s, ((t i)^2 + ((t i)^2-1)^2))) :
    w ≤ 4*C / (3*s.card) := by
  let A := ∑ i ∈ s, ((t i)^2 + ((t i)^2-1)^2)
  have hA : (s.card : ℝ) * (3/4) ≤ A := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [sq_nonneg ((t i)^2-1/2)]
  have ha : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hs : w * A ≤ C := by
    apply le_of_mul_le_mul_right _ ha
    rw [mul_assoc,← sq]
    exact hsieve
  rw [le_div_iff₀ (by positivity)]
  linarith only [hs,mul_le_mul_of_nonneg_left hA hw]


/-- Cancellation in Lemma 29.1. Here D is the square root of the
discriminant, Z = Z_S, ζ = ζ_F(2), q = 4π, R = |ρ|², and
gᵥ = Γ(kᵥ)/(4π)^kᵥ. The input is the scalar norm equation obtained
after all local integrals have been evaluated. -/
theorem norm_cancel (s : Finset ι) (k g : ι → ℝ) {D Z ζ q R W c : ℝ}
    (hk : ∀ i ∈ s, 1 < k i) (hg : ∀ i ∈ s, 0 < g i)
    (hD : 0 < D) (hZ : 0 < Z) (hz : 0 < ζ) (_hq : 0 < q) (hc : 0 < c)
    (hn : c * R * (∏ i ∈ s, g i) * (ζ/Z) * W = 1) :
    R / (D * Z * ∏ i ∈ s, ((k i - 1) / q / g i)) * W =
      (q^s.card / (c*D*ζ)) / ∏ i ∈ s, (k i - 1) := by
  have hg' := prod_pos hg
  have hk' := prod_pos (fun i hi => sub_pos.mpr (hk i hi))
  rw [prod_div_distrib,prod_div_distrib,Finset.prod_const]
  have h : c*R*(∏ i ∈ s, g i)*ζ*W = Z := by
    field_simp at hn
    linarith only [hn]
  field_simp
  rw [← h]
  ring

theorem change_places {d d' W W' P a : ℝ}
    (h : d*W = a) (h' : d'*W' = a) (hfac : W = P*W') (hw : 0 < W') :
    d' = d * P := by
  apply mul_right_cancel₀ hw.ne'
  rw [mul_assoc,← hfac,h,h']

/-- Absolute-sum estimate of Lemma 29.2, before taking the two limits.
On the good set, X is the difference of the two truncated adjoint
series, with a uniform error ε. On the exceptional set, the exact
weight identity controls W. -/
theorem adjoint_error [DecidableEq ι] (s : Finset ι) (d W P X : ι → ℝ) (bad : Finset ι)
    {a ε C Q M : ℝ} (hd : ∀ i ∈ s, 0 ≤ d i) (ha : 0 ≤ a)
    (hw : ∀ i ∈ s, d i * W i = a)
    (hm : ∀ i ∈ s, i ∈ bad → d i * |P i| ≤ M)
    (hgood : ∀ i ∈ s, i ∉ bad → |W i - P i - X i| ≤ ε)
    (he : 0 ≤ ε) (ht : ∑ i ∈ s, d i ≤ C)
    (hq : ∑ i ∈ s, d i * X i ^ 2 ≤ Q) :
    ∑ i ∈ s, d i * |W i - P i| ≤
      (s ∩ bad).card * (a + M) + (C*ε + Real.sqrt (C*Q)) := by
  classical
  have hsq : (∑ i ∈ s, d i * |X i|) ^ 2 ≤
      (∑ i ∈ s, d i) * ∑ i ∈ s, d i * X i ^ 2 := by
    apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
    · exact hd
    · exact fun i hi => mul_nonneg (hd i hi) (sq_nonneg _)
    · intro i _
      rw [mul_pow,sq_abs]
      ring
  have hcs : ∑ i ∈ s, d i * |X i| ≤ Real.sqrt (C*Q) :=
    Real.le_sqrt_of_sq_le (hsq.trans (mul_le_mul ht hq
      (Finset.sum_nonneg fun i hi => mul_nonneg (hd i hi) (sq_nonneg _))
      ((Finset.sum_nonneg hd).trans ht)))
  calc
    _ ≤ ∑ i ∈ s, ((if i ∈ bad then a + M else 0) + (d i * ε + d i * |X i|)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have di := hd i hi
      by_cases hb : i ∈ bad
      · rw [if_pos hb]
        have h := mul_le_mul_of_nonneg_left (abs_sub (W i) (P i)) di
        have hiW : d i * |W i| = a := by
          rw [← abs_of_nonneg di,← abs_mul,hw i hi,abs_of_nonneg ha]
        rw [mul_add,hiW] at h
        exact h.trans ((add_le_add le_rfl (hm i hi hb)).trans (le_add_of_nonneg_right
          (add_nonneg (mul_nonneg di he) (mul_nonneg di (abs_nonneg _)))))
      · rw [if_neg hb,zero_add,← mul_add]
        apply mul_le_mul_of_nonneg_left _ di
        calc
          |W i - P i| = |W i - P i - X i + X i| := by rw [sub_add_cancel]
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hgood i hi hb) le_rfl)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
        ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      have eq : s.filter (fun i => i ∈ bad) = s ∩ bad := by ext i; simp
      rw [eq]
      exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right ht he) hcs)


open Moments

/-- Lemma 29.2 applies simultaneously to all subsets, once its stronger
absolute-sum bound is known. -/
theorem subset_error (s t : Finset ι) (d W P : ι → ℝ) {a : ℝ}
    (hst : t ⊆ s) (hd : ∀ i ∈ s, 0 ≤ d i) (hw : ∀ i ∈ s, d i * W i = a) :
    |a * t.card - ∑ i ∈ t, d i * P i| ≤ ∑ i ∈ s, d i * |W i - P i| := by
  have eq : a*t.card = ∑ _i ∈ t, a := by simp [mul_comm]
  rw [eq,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ = ∑ i ∈ t, d i * |W i - P i| := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← hw i (hst hi),← mul_sub,abs_mul,abs_of_nonneg (hd i (hst hi))]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hst fun i hi _ =>
      mul_nonneg (hd i hi) (abs_nonneg _)

/-- Transfer convergence through approximating tests with the weight
limit first. Finite initial rows and test-dependent errors are permitted. -/
theorem limit_transfer {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ} {e : ℕ → ℝ} {b : ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hg : ∀ R, Tendsto (g R) atTop (𝓝 b))
    (h : ∀ R, ∀ᶠ k in atTop, |f k - g R k| ≤ e R) :
    Tendsto f atTop (𝓝 b) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨R,hR⟩ := (he.eventually_lt_const (half_pos hε)).exists
  filter_upwards [h R,Metric.tendsto_nhds.mp (hg R) (ε/2) (half_pos hε)] with k hk hgk
  rw [Real.dist_eq] at hgk ⊢
  exact (abs_sub_le _ (g R k) _).trans_lt (by linarith)

/-- The short-series comparison data used by §29. Q is a mean-square
upper bound on the polynomial difference over *all* rows of the family
at fixed truncation. It can be increased by 1/(R+1) to accommodate an
eventual estimate. No bound on reciprocals of individual L-values
occurs among these hypotheses. -/
structure Comparison [DecidableEq ι] (s : ℕ → Finset ι) (d : ℕ → ι → ℝ)
    (P : ℕ → ℕ → ι → ℝ) (a : ℕ → ℝ) where
  W : ℕ → ι → ℝ
  bad : ℕ → Finset ι
  X : ℕ → ℕ → ι → ℝ
  Q : ℕ → ℝ
  M : ℕ → ℕ → ℝ
  ε : ℕ → ℕ → ℝ
  C : ℝ
  nonneg : ∀ k, ∀ i ∈ s k, 0 ≤ d k i
  norm : ∀ k, ∀ i ∈ s k, d k i * W k i = a k
  pos : ∀ k, 0 < a k
  total : ∀ᶠ k in atTop, ∑ i ∈ s k, d k i ≤ C
  meanSquare : ∀ R, ∀ᶠ k in atTop, ∑ i ∈ s k, d k i * X R k i ^ 2 ≤ Q R
  tail : Tendsto Q atTop (𝓝 0)
  exc : ∀ R, ∀ᶠ k in atTop, ∀ i ∈ s k, i ∈ bad k → d k i * |P R k i| ≤ M R k
  good : ∀ R, ∀ᶠ k in atTop, ∀ i ∈ s k, i ∉ bad k →
      |W k i - P R k i - X R k i| ≤ ε R k
  epsPos : ∀ R k, 0 ≤ ε R k
  epsSmall : ∀ R, Tendsto (ε R) atTop (𝓝 0)
  excSmall : ∀ R, Tendsto (fun k => ((s k ∩ bad k).card : ℝ) * (a k + M R k)) atTop (𝓝 0)

variable [DecidableEq ι] {s : ℕ → Finset ι} {d : ℕ → ι → ℝ} {P : ℕ → ℕ → ι → ℝ}
  {a : ℕ → ℝ}

/-- Uniform version of the order of limits in Lemma 29.2. -/
theorem Comparison.uniform (H : Comparison s d P a) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ R, ∀ᶠ k in atTop, ∀ t ⊆ s k,
        |a k * (t.card : ℝ) - ∑ i ∈ t, d k i * P R k i| ≤ e R := by
  let u (R : ℕ) : ℝ := 1 / ((R:ℝ) + 1)
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hq : Tendsto (fun R => Real.sqrt (H.C * H.Q R)) atTop (𝓝 0) := by
    simpa only [mul_zero,Real.sqrt_zero] using (H.tail.const_mul H.C).sqrt
  refine ⟨fun R => u R + Real.sqrt (H.C * H.Q R), by simpa using hu.add hq, ?_⟩
  intro R
  have hh := (H.excSmall R).add ((H.epsSmall R).const_mul H.C)
  have hr : 0 + H.C * 0 < u R := by unfold u; simp; positivity
  filter_upwards [H.total,H.meanSquare R,H.exc R,H.good R,hh.eventually_lt_const hr]
    with k htot hm hb hg hu'
  intro t ht
  have h := adjoint_error (s k) (d k) (H.W k) (P R k) (H.X R k) (H.bad k)
    (H.nonneg k) (H.pos k).le (H.norm k) hb hg (H.epsPos R k) htot hm
  apply (subset_error _ _ _ _ _ ht (H.nonneg k) (H.norm k)).trans
  apply h.trans
  rw [← add_assoc]
  exact add_le_add hu'.le le_rfl

/-- The last two applications of Lemma 29.2 in Theorem 22.1.
Inputs for a fixed R are exactly the total and event estimates in
(28.8), with d P_R the enlarged harmonic weight. -/
theorem Comparison.quarter (H : Comparison s d P a) (t : ℕ → Finset ι)
    (ht : ∀ k, t k ⊆ s k) {b : ℝ} (hb : 0 < b)
    (htotal : ∀ R, Tendsto (fun k => ∑ i ∈ s k, d k i * P R k i) atTop (𝓝 b))
    (hsuccess : ∀ R, Lower (fun k => ∑ i ∈ t k, d k i * P R k i) (b/4)) :
    Tendsto (fun k => a k * (s k).card) atTop (𝓝 b) ∧
    1/4 ≤ liminf (fun k => ((t k).card : ℝ) / (s k).card) atTop := by
  obtain ⟨e,he,hu⟩ := H.uniform
  have htot : Tendsto (fun k => a k * (s k).card) atTop (𝓝 b) :=
    limit_transfer he htotal (fun R => (hu R).mono fun k hk => hk _ (Finset.Subset.refl _))
  have hl : Lower (fun k => a k * (t k).card) (b*(1/4)) := by
    rw [show b*(1/4) = b/4 by ring]
    apply lower_transfer tendsto_const_nhds he hsuccess
    intro R
    filter_upwards [hu R] with k hk
    linarith only [(abs_le.mp (hk _ (ht k))).1]
  have hr := lower_ratio hl htot hb
  refine ⟨htot,?_⟩
  have hup (k : ℕ) : ((t k).card : ℝ) / (s k).card ≤ 1 := by
    by_cases hzero : (s k).card = 0
    · simp [hzero]
    apply (div_le_iff₀ (by positivity : 0 < ((s k).card : ℝ))).mpr
    rw [one_mul]
    exact_mod_cast Finset.card_le_card (ht k)
  apply (le_liminf_iff (isBoundedUnder_of_eventually_le
    (Eventually.of_forall hup)).isCoboundedUnder_ge
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall
      (fun k => by positivity : ∀ k, 0 ≤ ((t k).card : ℝ) / (s k).card)))).mpr
  intro p hp
  filter_upwards [hr p hp] with k hk
  simpa only [mul_div_mul_left _ _ (H.pos k).ne'] using hk


/-- The sign cells can depend on the parity class of the weight. Only
the measure-preserving sign flip needs to be fixed. -/
theorem sign_split {α : Type*} [Fintype α] (b : α → ℝ)
    (flip : Equiv.Perm α) (hb : ∀ i, b (flip i) = b i)
    (pos : α → Prop) [DecidablePred pos]
    (hs : ∀ i, pos (flip i) ↔ ¬ pos i) :
    (∑ i, if pos i then b i else 0) = (∑ i, b i)/2 := by
  let f := fun i => if pos i then b i else 0
  have h : (∑ i, b i) = ∑ i, (f i + f (flip i)) := by
    apply sum_congr rfl
    intro i _
    by_cases hi : pos i <;> simp [f,hb i,hs i,hi]
  rw [sum_add_distrib,Equiv.sum_comp flip] at h
  change (∑ i, f i) = _
  linarith only [h]

/-- Corollary 30.1, assuming the count and lower proportion in each
fixed pattern and the positive/negative pairing. The result holds even
when the set of positive patterns changes with every row. -/
theorem all_patterns {α : Type*} [Fintype α] [Nonempty α]
    (b : α → ℝ) (flip : Equiv.Perm α) (hflip : ∀ i, b (flip i) = b i)
    (pos : ℕ → α → Prop) (hs : ∀ k i, pos k (flip i) ↔ ¬ pos k i)
    (n hits : ℕ → α → ℕ) (scale : ℕ → ℝ)
    (hb : ∀ i, 0 < b i) (ha : ∀ k, 0 < scale k)
    (hcount : ∀ i, Tendsto (fun k => scale k * n k i) atTop (𝓝 (b i)))
    (hq : ∀ i, ∀ p : ℝ, p < 1/4 →
      ∀ᶠ k in atTop, pos k i → p < (hits k i : ℝ) / n k i) :
    Lower (fun k => ((∑ i, hits k i : ℕ) : ℝ) / ((∑ i, n k i : ℕ) : ℝ)) (1/8) := by
  classical
  let B := ∑ i, b i
  have hB : 0 < B := sum_pos (fun i _ => hb i) univ_nonempty
  have htot : Tendsto (fun k => scale k * ((∑ i, n k i : ℕ) : ℝ)) atTop (𝓝 B) := by
    simpa [B,Nat.cast_sum,Finset.mul_sum] using tendsto_finset_sum univ fun i _ => hcount i
  have hlow : Lower (fun k => scale k * ((∑ i, hits k i : ℕ) : ℝ)) (B*(1/8)) := by
    intro p hp
    let ε := (B*(1/8)-p)/(2*Fintype.card α)
    have hε : 0 < ε := div_pos (sub_pos.mpr hp) (by positivity)
    have hδ : p < B*(1/8) - (Fintype.card α : ℝ) * ε := by
      have eq : (Fintype.card α : ℝ) * ε = (B*(1/8)-p)/2 := by
        unfold ε
        field_simp
        ring
      rw [eq]
      linarith
    have per (i : α) : ∀ᶠ k in atTop,
        (if pos k i then b i else 0)/4 - ε ≤ scale k * hits k i := by
      let q := 1/4 - ε/(2*b i)
      have hi := hb i
      have hq₀ : q < 1/4 := sub_lt_self _ (by positivity)
      have hq₁ : b i/4 - ε < q*b i := by
        rw [show q*b i = b i/4 - ε/2 by unfold q; field_simp; ring]
        linarith
      filter_upwards [hq i q hq₀, ((hcount i).const_mul q).eventually_const_lt hq₁,
        (hcount i).eventually_const_lt hi] with k hk hkk hkn
      split
      next hpos =>
        have hn : 0 < (n k i : ℝ) := pos_of_mul_pos_right hkn (ha k).le
        have h := mul_lt_mul_of_pos_left ((lt_div_iff₀ hn).mp (hk hpos)) (ha k)
        rw [mul_left_comm] at h
        exact hkk.le.trans h.le
      next =>
        have h := mul_nonneg (ha k).le (Nat.cast_nonneg (α := ℝ) (hits k i))
        linarith
    filter_upwards [eventually_all.mpr per] with k hk
    rw [Nat.cast_sum,mul_sum]
    apply lt_of_lt_of_le _ (Finset.sum_le_sum (fun i _ => hk i))
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    rw [
      sign_split b flip hflip (pos k) (hs k)]
    unfold B at hδ
    linarith only [hδ]
  intro p hp
  filter_upwards [lower_ratio hlow htot hB p hp] with k hk
  simpa only [mul_div_mul_left _ _ (ha k).ne'] using hk


/-- Exponent bookkeeping for the cap in (27.7). K = k^6, T = t²,
ρ = u^4. Thus T ≤ K^(2/3) is encoded as t ≤ k². -/
theorem gain_powers {k t u : ℝ} (hk : 1 ≤ k) (ht : 0 < t)
    (ht' : t ≤ k^2) (hu : 0 < u) (hu' : u ≤ 1) :
    (t*u^3/k)^4 ≤ t^2*u^4 ∧
    (t*u^3/k)^4 ≤ k^5*u^2 ∧
    (t*u^3/k)^6 * k^6 ≤ (t^2*u^4)^2*t^2 := by
  have hk' : 0 < k := zero_lt_one.trans_le hk
  have h₁ : u^12 ≤ u^4 := pow_le_pow_of_le_one hu.le hu' (by decide)
  have h₂ : u^18 ≤ u^8 := pow_le_pow_of_le_one hu.le hu' (by decide)
  have hg : (t*u^3/k)^4 ≤ t^2*u^4 := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    calc
      _ = t^2*(u^12*t^2) := by ring
      _ ≤ t^2*(u^4*(k^2)^2) := mul_le_mul_of_nonneg_left
        (mul_le_mul h₁ (pow_le_pow_left₀ ht.le ht' 2) (by positivity) (by positivity))
        (by positivity)
      _ = _ := by ring
  refine ⟨hg,hg.trans ?_,?_⟩
  · exact mul_le_mul ((pow_le_pow_left₀ ht.le ht' 2).trans
      (by rw [← pow_mul]; exact pow_le_pow_right₀ hk (by decide)))
      (pow_le_pow_of_le_one hu.le hu' (by decide)) (by positivity) (by positivity)
  · rw [div_pow,div_mul_cancel₀ _ (by positivity)]
    calc
      _ = t^6 * u^18 := by ring
      _ ≤ t^6 * u^8 := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := by ring

/-- Insert the normalized saving into (27.6), including the trivial
range. K = k^6, T = t² and ρ = u^4 as above. -/
theorem box_cost {k t u S E : ℝ} (hk : 0 < k) (ht : 0 < t) (hu : 0 < u)
    (triv : S ≤ 1) (saving : E < t*u^3/k → S ≤ E/(t*u^3/k)) :
    t^2*u^3/k^3*S ≤ E*t/k^2 := by
  have hs : S ≤ E/(t*u^3/k) := by
    by_cases h : E < t*u^3/k
    · exact saving h
    · exact triv.trans ((one_le_div (by positivity)).mpr (le_of_not_gt h))
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ t^2*u^3/k^3)).trans
  apply le_of_eq
  field_simp
  ring

end QuadraticTwists.Hilbert
