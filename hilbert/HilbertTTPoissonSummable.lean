import HilbertTTPeriodization

/-! §27, v1 lines 6403–6434. Absolute convergence on the dual side for
the actual packet. The normalized transformed coefficients over the trace
dual are summable under the size conditions of the Poisson bound, by the
verified chain local_decay, Boxes.poisson_bound, arch_sep and arch_min.
This removes the summability input of the periodization identity, and the
bound (eq:qpois) then needs the torus data only. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Oscillation Real
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 1600000

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem tt_dual_coeff_summable (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {L C : InfinitePlace F → ℝ} {b : ℕ} (a : ∀ j, LocalAxis (L j) (C j) b)
      (W : InfinitePlace F → ℝ) {K τ : ℝ},
    1 ≤ K → (∀ j, 0 ≤ C j) → (∀ j, 0 < W j) → (∀ j, 1 ≤ L j) →
    Fintype.card (InfinitePlace F)+1 ≤ b → K^τ * (∏ j, L j) ≤ ∏ j, W j →
    1 < c*K^(τ/2:ℝ) →
    Summable (fun x : groupOf (FractionalIdeal.dual ℤ ℚ I.val) =>
      transform (packet a W) (arch IsTotallyReal.isReal x.val)/(idealCov I:ℂ)) := by
  obtain ⟨d,hd,hi⟩ := clear_group (FractionalIdeal.dual ℤ ℚ I.val)
  refine ⟨clearance d,clearance_pos hd,?_⟩
  intro L C b a W K τ hk hC hw hl hb cap small
  have hc := clearance_pos hd
  let s : Finset (groupOf (FractionalIdeal.dual ℤ ℚ I.val)) := {0}
  let X : {x : groupOf (FractionalIdeal.dual ℤ ℚ I.val) // x ∉ s} → InfinitePlace F → ℝ :=
    fun x j => -2*π*arch IsTotallyReal.isReal x.val.val j
  let R := (∏ j, W j)/idealCov I
  have hR : 0 ≤ R := div_nonneg (prod_nonneg fun j _ => (hw j).le) (idealCov_pos I).le
  let f : {x : groupOf (FractionalIdeal.dual ℤ ℚ I.val) // x ∉ s} → ℂ :=
    fun x => (R:ℂ) * ∏ j, localCoeff (a j) (X x j * W j)
  have hA := mul_nonneg hR (prod_nonneg (s := univ) (f := C) fun i _ => hC i)
  have kp := zero_lt_one.trans_le hk
  let D := K^(τ/(2*Fintype.card (InfinitePlace F)):ℝ)
  have dp : 0 < D := rpow_pos_of_pos kp _
  have hn' : (Fintype.card (InfinitePlace F) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have he : D^Fintype.card (InfinitePlace F) = K^(τ/2:ℝ) := by
    unfold D
    rw [← rpow_mul_natCast kp.le]
    congr 1
    field_simp
    ring
  have hp := prod_pos (s := univ) (f := L) fun i _ => zero_lt_one.trans_le (hl i)
  have hcap : D^Fintype.card (InfinitePlace F) * (∏ j, L j) < clearance d * ∏ j, W j := by
    rw [he]
    have hx := mul_lt_mul_of_pos_right small
      (show 0 < K^(τ/2:ℝ)*(∏ j, L j) from mul_pos (rpow_pos_of_pos kp _) hp)
    rw [one_mul,← mul_assoc,mul_assoc (clearance d),← rpow_add kp,show τ/2+τ/2 = τ by ring,
      mul_assoc] at hx
    exact hx.trans_le (mul_le_mul_of_nonneg_left cap hc.le)
  have hsum := (Boxes.poisson_bound (Classical.arbitrary (InfinitePlace F)) W L X f
    (0 + ∑' x, f x) 0 dp hA hc hw (fun i => lt_of_lt_of_le zero_lt_one (hl i)) hb hcap
    (by
      intro x y hxy
      simpa only [X,mul_sub] using (arch_sep IsTotallyReal.isReal
        (groupOf (FractionalIdeal.dual ℤ ℚ I.val)) hd hi (x := x.val) (y := y.val)
        (fun e => hxy (Subtype.ext e))).trans
        (radian_norm (fun j => arch IsTotallyReal.isReal x.val.val j -
          arch IsTotallyReal.isReal y.val.val j)))
    (by
      intro x
      exact (arch_min IsTotallyReal.isReal hd
        (show (x.val.val : F) ≠ 0 from
          fun e => x.property (mem_singleton.mpr (Subtype.ext e)))
        (hi _ x.val.property)).trans (radian_norm (arch IsTotallyReal.isReal x.val.val)))
    (by
      intro x j
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR,mul_assoc,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hR
      simpa only [abs_mul, abs_of_pos (hw j)] using
        local_decay a hC (fun i => X x i * W i) j)
    (by rw [norm_zero]; exact div_nonneg hA hp.le) rfl).1
  have hf (x : {x : groupOf (FractionalIdeal.dual ℤ ℚ I.val) // x ∉ s}) :
      f x = transform (packet a W) (arch IsTotallyReal.isReal x.val.val)/(idealCov I:ℂ) := by
    rw [transform_packet]
    exact (tensor_scale a W _ hw _).symm
  exact (Finset.summable_compl_iff s).mp ((Summable.of_norm hsum).congr hf)

theorem tt_packet_poisson (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    [Countable (ttArchMap I.val).range] :
    ∃ c : ℝ, 0 < c ∧
    ∀ (D : Set (InfinitePlace F → ℝ)),
      IsAddFundamentalDomain (ttArchMap I.val).range D volume →
    ∀ (q : (InfinitePlace F → ℝ) → UnitAddTorus (InfinitePlace F)), Topology.IsQuotientMap q →
      q 0 = 0 → (∀ x y, q x = q y → x-y ∈ (ttArchMap I.val).range) →
      Measure.map q (volume.restrict D) = ENNReal.ofReal (idealCov I) •
        Measure.pi (fun _ : InfinitePlace F =>
          (AddCircle.haarAddCircle : Measure UnitAddCircle)) →
    ∀ (e : (InfinitePlace F → ℤ) ≃ groupOf (FractionalIdeal.dual ℤ ℚ I.val)),
      (∀ n x, UnitAddTorus.mFourier (-n) (q x) =
        ttCycle (arch IsTotallyReal.isReal (e n).val) x) →
    ∀ {L C : InfinitePlace F → ℝ} {b : ℕ} (a : ∀ j, LocalAxis (L j) (C j) b)
      (W : InfinitePlace F → ℝ) {K τ B : ℝ},
    1 ≤ K → (∀ j, 0 ≤ C j) → (∀ j, 0 < W j) → (∀ j, 1 ≤ L j) →
    Fintype.card (InfinitePlace F)+1 ≤ b → K^τ * (∏ j, L j) ≤ ∏ j, W j →
    1 < c*K^(τ/2:ℝ) → B ≤ τ/(2*Fintype.card (InfinitePlace F)) * b →
    HasSum (fun ξ : groupOf (FractionalIdeal.dual ℤ ℚ I.val) =>
      transform (packet a W) (arch IsTotallyReal.isReal ξ.val)/(idealCov I:ℂ))
      (∑' x : groupOf I.val, packet a W (arch IsTotallyReal.isReal x.val)) ∧
    ‖∑' x : groupOf I.val, packet a W (arch IsTotallyReal.isReal x.val)‖ ≤
      (∏ j, W j)/idealCov I*(∏ j, C j)/(∏ j, L j) +
      2 * ((4:ℝ)^Fintype.card (InfinitePlace F)+1) *
        ((∏ j, W j)/idealCov I*(∏ j, C j)*K^(-B)) := by
  obtain ⟨c1,hc1,h1⟩ := tt_dual_coeff_summable I
  obtain ⟨c2,hc2,h2⟩ := ideal_poisson I
  refine ⟨min c1 c2,lt_min hc1 hc2,?_⟩
  intro D hd q hq hq0 hk hv e he L C b a W K τ B hK hC hw hl hb cap small order
  have hpow : 0 < K^(τ/2:ℝ) := rpow_pos_of_pos (zero_lt_one.trans_le hK) _
  have s1 : 1 < c1*K^(τ/2:ℝ) :=
    small.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hpow.le)
  have s2 : 1 < c2*K^(τ/2:ℝ) :=
    small.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hpow.le)
  have hs := h1 a W hK hC hw hl hb cap s1
  have hsum := tt_period_inversion I D hd q hq hq0 hk hv e he a W hw hs
  exact ⟨hsum,h2 (Classical.arbitrary (InfinitePlace F)) a W hK hC hw hl hb cap s2 order hsum⟩

end QuadraticTwists.Hilbert.Hecke
