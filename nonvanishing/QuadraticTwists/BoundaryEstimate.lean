import QuadraticTwists.BoundaryMass
import QuadraticTwists.ProfileSecond
import QuadraticTwists.BoundaryForm
import QuadraticTwists.LocalMoment
import QuadraticTwists.QuadraticTilt

/-! # Main term bounds for a profile at the upper end of the length -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open TraceError Real Filter Topology Finset

/-- H is the full normalizer, A the mass at the boundary, L = log K.
The independent error R may have either sign. -/
theorem boundary_arithmetic {H A L a E G c C Z R : ℝ}
    (hh : 0 < H) (hl : 0 < L)
    (he : |E| ≤ A) (hg : |G| ≤ 3*(a*L)*A) :
    c*(C*E-G)/H^2 - Z*E/H^2 + R ≤
      ((|C/L| + 3*a) * |c*L/H| + |Z/H|)*(A/H) + |R| := by
  have hh' : 0 < H^2 := sq_pos_of_pos hh
  apply add_le_add _ (le_abs_self _)
  rw [sub_eq_add_neg]
  calc
    _ ≤ |c| * (|C| * A + 3*(a*L)*A)/H^2 + |Z| * A/H^2 := by
      apply add_le_add
      · apply (le_abs_self _).trans
        rw [abs_div,abs_mul,abs_of_pos hh']
        apply div_le_div_of_nonneg_right _ hh'.le
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply (abs_sub _ _).trans
        rw [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left he (abs_nonneg _)) hg
      · apply (neg_le_abs _).trans
        rw [abs_div,abs_mul,abs_of_pos hh']
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (abs_nonneg _)) hh'.le
    _ = _ := by
      rw [abs_div,abs_div,abs_mul,abs_div,abs_of_pos hl,abs_of_pos hh]
      field_simp
      ring

theorem constant_ratio (J : ℕ → Instance) {δ M : ℝ}
    (hd : 0 ≤ δ) (hm : 0 < M) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) :
    ∀ᶠ k in atTop, |Cq (J k) / log (K (J k))| ≤ δ+3 := by
  obtain ⟨U,hU,hu⟩ := conductor J hm hw hq
  have ht := (constant_limit J hd hm hw hq).abs
  rw [abs_zero] at ht
  filter_upwards [hu,hU.eventually_lt_const (show 1+δ < δ+2 by linarith),
    ht.eventually_lt_const zero_lt_one] with k hk h hk'
  have hn := log_nonneg (one_le_mul_of_one_le_of_one_le (weight_gt (J k)).le (conductor_ge (J k).D))
  have hnn := div_nonneg hn (Real.log_pos (weight_gt (J k))).le
  rw [sub_div,abs_lt] at hk'
  rw [abs_le]
  constructor <;> linarith



theorem boundary_onBox (B : Box) (j : ℕ) (hx : 1 < B.X) :
    onBox B (boundaryProfile B j) := by
  intro d
  apply (boundary_bound B j hx d).trans
  apply sub_le_self
  unfold Squarefree.cut
  split <;> simp

theorem boundary_mean (J : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a)
    (j : ℕ) (H : SecondStart.Hecke) (S : Finset ℕ) (γ : ℕ → ℝ) {L : ℝ}
    (hs : ∀ s ∈ S, LocalIndex P s ∧ (s:ℝ) ≤ L)
    (ht : ∀ i, test J P i ^ 2 = ∑ s ∈ S, γ s * eigen J.F i s)
    (hc : cq J.D * (∑ s ∈ S, γ s * alpha J.D s * tau s) = factor J P) :
    let B := box J P a
    let w := boundaryProfile B j
    mean J.F (fun i => (B.value i - central J i * B.smooth j i)^2) ≤
      ((|Cq J / log (K J)| + 3*a) * |B.sizeRatio| +
        |cq J.D * (∑ s ∈ S, γ s * alpha J.D s * tau s * (log s/2)) / B.normalizer|) *
          (boundaryMass B j / B.normalizer) +
      |Cost.rawCorrection S γ (profileSeq B w) (profileSeq B w) J L a / (4*B.normalizer^2)| := by
  intro B w
  have hx : 1 < B.X := Real.one_lt_rpow (weight_gt J) ha
  have he (i : Fin J.F.d) : B.value i - central J i * B.smooth j i = B.profileValue w i := by
    erw [B.profileValue_sub (Squarefree.cut B.p B.X) (Typical.profile B j),
      B.profileValue_sharp,B.profileValue_eq]
    rfl
  simp_rw [he]
  have h := profile_second_mean J P ha w (boundary_onBox B j hx) H S γ hs ht
  dsimp only at h
  rw [h,hc]
  obtain ⟨hy,hy'⟩ := boundary_length B j hx
  have hp (p : B.Place) : 2 ≤ B.p p := by
    unfold Box.p
    exact_mod_cast (HarmonicBox.in_support B _ p.property).two_le
  apply boundary_arithmetic (B.normalizer_pos hx.le) (Real.log_pos (weight_gt J))
    (Squarefree.energy_le B.p hp hy hy' (boundary_bound B j hx))
  rw [← (show log B.X = a * log (K J) from Real.log_rpow (zero_lt_one.trans (weight_gt J)) _)]
  exact Squarefree.logEnergy_le B.p hp hy hy' (boundary_bound B j hx)

end QuadraticTwists.Arithmetic.Sieve
