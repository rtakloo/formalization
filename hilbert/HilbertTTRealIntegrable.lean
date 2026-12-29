import HilbertTTRealCover
import HilbertRealTopology
import HilbertProductMajorant

/-!
# §24, TeX lines 5488–5504. Integrability of the real projector

At the endpoint k=4 the height decay is fourth order. On squared-height
shells [M,2M] this gives a mass bound proportional to M⁻¹. Sum over
dyadic shells, also for translates with parameters in a compact set.
-/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Filter
open scoped ENNReal
attribute [local instance] realPGLMeas realPGLBorel realPGLCountable
set_option maxHeartbeats 1200000

def ttProjectorShell (M : ℕ) :=
  {x : RealPGL | (M:ℝ) ≤ realHeight x ^ 2 ∧ realHeight x ^ 2 ≤ 2*(M:ℝ)}

theorem tt_projector_shell_decay {n M : ℕ} (hn : 3 ≤ n) (hM : 0 < M)
    (x : RealPGL) (hx : x ∈ ttProjectorShell M) :
    (realHeight x)⁻¹^(n+1) ≤ (M:ℝ)⁻¹ ^ 2 := by
  have hp := height_pos x
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have h1 : 1 ≤ realHeight x := by nlinarith [hx.1]
  calc
    _ ≤ (realHeight x)⁻¹ ^ 4 :=
      pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ h1) (by omega)
    _ = ((realHeight x ^ 2)⁻¹)^2 := by rw [inv_pow,inv_pow,← pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity : 0 < (M:ℝ)) hx.1) _

theorem tt_projector_shell_integral (μ : Measure RealPGL) {C : ℝ≥0∞}
    (hs : ∀ M : ℕ, 0 < M → μ (ttProjectorShell M) ≤ C * M)
    {n : ℕ} (hn : 3 ≤ n) {E : Type} [NormedAddCommGroup E] (f : RealPGL → E) {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ x, ‖f x‖ ≤ B * (realHeight x)⁻¹^(n+1)) (M : ℕ) (hM : 0 < M) :
    (∫⁻ x in ttProjectorShell M, ‖f x‖ₑ ∂μ) ≤ C * ENNReal.ofReal (B / M) := by
  have hmeas : MeasurableSet (ttProjectorShell M) :=
    (measurableSet_le measurable_const (realHeight_cont.pow 2).measurable).inter
      (measurableSet_le (realHeight_cont.pow 2).measurable measurable_const)
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  calc
    _ ≤ ∫⁻ _x in ttProjectorShell M, ENNReal.ofReal (B * (M:ℝ)⁻¹ ^ 2) ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hmeas] with x hx
      rw [← ofReal_norm_eq_enorm]
      exact ENNReal.ofReal_le_ofReal ((hf _).trans
        (mul_le_mul_of_nonneg_left (tt_projector_shell_decay hn hM x hx) hb))
    _ ≤ ENNReal.ofReal (B * (M:ℝ)⁻¹ ^ 2) * (C * M) := by
      rw [setLIntegral_const]
      exact mul_le_mul_left' (hs M hM) _
    _ = _ := by
      rw [mul_left_comm,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp
      ring

theorem tt_projector_tail (μ : Measure RealPGL) {C : ℝ≥0∞}
    (hs : ∀ M : ℕ, 0 < M → μ (ttProjectorShell M) ≤ C * M)
    {n : ℕ} (hn : 3 ≤ n) {E : Type} [NormedAddCommGroup E] (f : RealPGL → E) {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ x, ‖f x‖ ≤ B * (realHeight x)⁻¹^(n+1)) (M : ℕ) (hM : 0 < M) :
    (∫⁻ x in {x | (M:ℝ) ≤ realHeight x ^ 2}, ‖f x‖ₑ ∂μ) ≤
      C * ENNReal.ofReal (B / M) * 2 := by
  let S := fun j : ℕ => ttProjectorShell (2^j * M)
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  have hcover : {x : RealPGL | (M:ℝ) ≤ realHeight x ^ 2} ⊆ ⋃ j, S j := by
    intro x hx
    obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near
      ((one_le_div hm).mpr (show (M:ℝ) ≤ realHeight x^2 from hx)) (by norm_num : (1:ℝ) < 2)
    apply Set.mem_iUnion.mpr
    refine ⟨j,?_⟩
    rw [le_div_iff₀ hm] at hj
    rw [div_lt_iff₀ hm,pow_succ' (2:ℝ) j,mul_assoc] at hj'
    simpa [S,ttProjectorShell] using And.intro hj hj'.le
  calc
    _ ≤ ∫⁻ x in ⋃ j, S j, ‖f x‖ₑ ∂μ := lintegral_mono_set hcover
    _ ≤ ∑' j, ∫⁻ x in S j, ‖f x‖ₑ ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' j : ℕ, C * ENNReal.ofReal (B / M) * (2:ℝ≥0∞)⁻¹ ^ j := by
      refine ENNReal.tsum_le_tsum fun j => ?_
      refine (tt_projector_shell_integral μ hs hn f hb hf (2^j*M) (by positivity)).trans ?_
      rw [mul_assoc,← ENNReal.ofReal_ofNat (n:=2),← ENNReal.ofReal_inv_of_pos (by norm_num),
        ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity)]
      apply le_of_eq
      congr 2
      push_cast
      field_simp
      exact Or.inl (mul_comm _ _)
    _ = _ := by
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric,ENNReal.one_sub_inv_two,inv_inv]

theorem tt_projector_of_shell (μ : Measure RealPGL) {C : ℝ≥0∞}
    (hc : C ≠ ∞) (hs : ∀ M : ℕ, 0 < M → μ (ttProjectorShell M) ≤ C * M)
    (height : ∀ x, 2 ≤ realHeight x ^ 2)
    {n : ℕ} (hn : 3 ≤ n) {E : Type} [NormedAddCommGroup E] (f : RealPGL → E) {B : ℝ} (hb : 0 ≤ B)
    (hcont : Continuous f) (hf : ∀ x, ‖f x‖ ≤ B * (realHeight x)⁻¹^(n+1)) :
    Integrable f μ := by
  have h := tt_projector_tail μ hs hn f hb hf 1 one_pos
  have he : {x | ((1:ℕ):ℝ) ≤ realHeight x ^ 2} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact le_trans (by norm_num) (height x)
  rw [he,Measure.restrict_univ] at h
  exact ⟨hcont.aestronglyMeasurable,h.trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top) (by norm_num)))⟩

theorem tt_projector_translate_bound {n : ℕ} (even : Even (n+1))
    {K : Set (RealPGL × RealPGL)} (hk : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K, ∀ g : RealPGL,
      ‖realTestPGL n even (z.1⁻¹ * (g * z.2))‖ ≤ B * (realHeight g)⁻¹ ^ (n+1) := by
  have ht : Continuous (fun z : RealPGL × RealPGL => realHeight z.1 * realHeight z.2⁻¹) :=
    (realHeight_cont.comp continuous_fst).mul (realHeight_cont.comp continuous_snd.inv)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn ht.continuousOn
  refine ⟨realDegree n * 2^(n+1) * |B|^(n+1),by unfold realDegree; positivity,?_⟩
  intro z hz g
  have hb : realHeight z.1 * realHeight z.2⁻¹ ≤ |B| :=
    (le_abs_self _).trans ((hB z hz).trans (le_abs_self B))
  have hi := (height_translate z.1 z.2 g).trans
    (mul_le_mul_of_nonneg_right hb (inv_pos.mpr (height_pos g)).le)
  refine (real_decay_upper n even _).trans ?_
  rw [mul_assoc (realDegree n * _), ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.mpr (height_pos _)).le hi _)
    (by unfold realDegree; positivity)

theorem tt_projector_envelope_of_shell (μ : Measure RealPGL) {C : ℝ≥0∞}
    (hc : C ≠ ∞) (hs : ∀ M : ℕ, 0 < M → μ (ttProjectorShell M) ≤ C * M)
    (height : ∀ x, 2 ≤ realHeight x ^ 2)
    {n : ℕ} (hn : 3 ≤ n) (even : Even (n+1))
    {K : Set (RealPGL × RealPGL)} (hk : IsCompact K) :
    ∃ (G : RealPGL → ℝ) (B : ℝ), Integrable G μ ∧ 0 ≤ B ∧
      (∀ z ∈ K, ∀ g, ‖realTestPGL n even (z.1⁻¹ * (g * z.2))‖ ≤ G g) ∧
      ∀ M : ℕ, 0 < M →
        (∫⁻ x in {x | (M:ℝ) ≤ realHeight x ^ 2}, ‖G x‖ₑ ∂μ) ≤
          C * ENNReal.ofReal (B / M) * 2 := by
  obtain ⟨B,hb,hm⟩ := tt_projector_translate_bound even hk
  let G := fun x => B * (realHeight x)⁻¹^(n+1)
  have hcont : Continuous G :=
    continuous_const.mul ((realHeight_cont.inv₀ (fun g => (height_pos g).ne')).pow _)
  have hG (x : RealPGL) : ‖G x‖ ≤ B * (realHeight x)⁻¹^(n+1) := by
    have hp := height_pos x
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold G; positivity)]
  exact ⟨G,B,tt_projector_of_shell μ hc hs height hn G hb hcont hG,hb,hm,
    tt_projector_tail μ hs hn G hb hG⟩

/-- The integrability input following Knightly–Li (16) for each real factor.
No assumption on the Haar normalization is necessary. -/
theorem tt_real_projector_integrable (μ : Measure RealPGL) [μ.IsHaarMeasure]
    {n : ℕ} (hn : 3 ≤ n) (even : Even (n+1)) :
    Integrable (realTestPGL n even) μ := by
  obtain ⟨C,hc,hs⟩ := tt_real_shell_bound μ
  exact tt_projector_of_shell μ hc hs tt_real_height_sq hn _
    (by unfold realDegree; positivity) (realTest_cont n even) (real_decay_upper n even)

/-- A single envelope is valid for all pairs in the compact set, with
a quantitative bound on every squared-height tail. -/
theorem tt_real_projector_uniform (μ : Measure RealPGL) [μ.IsHaarMeasure]
    {n : ℕ} (hn : 3 ≤ n) (even : Even (n+1)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ K : Set (RealPGL × RealPGL), IsCompact K →
      ∃ (G : RealPGL → ℝ) (B : ℝ), Integrable G μ ∧ 0 ≤ B ∧
        (∀ z ∈ K, ∀ g, ‖realTestPGL n even (z.1⁻¹ * (g * z.2))‖ ≤ G g) ∧
        ∀ M : ℕ, 0 < M →
          (∫⁻ x in {x | (M:ℝ) ≤ realHeight x ^ 2}, ‖G x‖ₑ ∂μ) ≤
            C * ENNReal.ofReal (B / M) * 2 := by
  obtain ⟨C,hc,hs⟩ := tt_real_shell_bound μ
  exact ⟨C,hc,fun _ hk => tt_projector_envelope_of_shell μ hc hs tt_real_height_sq hn even hk⟩

theorem tt_real_projector_product {V : Type} [Fintype V]
    (μ : V → Measure RealPGL) [∀ j, (μ j).IsHaarMeasure]
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j) (even : ∀ j, Even (n j+1)) :
    let f := fun g : V → RealPGL => ∏ j, realTestPGL (n j) (even j) (g j)
    Integrable f (Measure.pi μ) ∧ PairMajorant (Measure.pi μ) f := by
  have hi (j : V) := tt_real_projector_integrable (μ j) (hn j) (even j)
  have hs (j : V) : SigmaFinite (μ j) := radial_sigma (hn j) (even j) (hi j)
  exact ⟨@Integrable.fintype_prod_dep ℂ _ V _ (fun _ => RealPGL)
    (fun j => realTestPGL (n j) (even j)) (fun j => ⟨μ j⟩) hs hi,
    real_product_majorant μ n hn even hi⟩

end QuadraticTwists.Hilbert.Hecke
