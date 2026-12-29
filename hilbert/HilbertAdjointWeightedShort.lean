import HilbertAdjointZeroCount
import HilbertAdjointEulerRay
import HilbertAdjointCommonSieve
import HilbertAdjointSquareSieve
import HilbertAdjointCoefficientLimit

/-! §29, v1 lines 6897–6958. Use the same family for density,
approximation and the square sieve. Even on the exceptional set the
short polynomial has vanishing weighted first moment, permitting
arbitrary bounded complex tests on the whole family. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real Filter Topology
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "I" => Ideal (𝓞 F)
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

def adjointShortValue (E : Finset P) (K : ℝ) (a : P → ℂˣ) : ℂ :=
  ∑ m ∈ awayIdeals (mixedPrimeSet E) (K^(1/8:ℝ)),
    adjointSmoothCoeff K m * wwEulerCoeff E (fun w => (a w:ℂ)) (m^2)

def adjointSquareCap (F : Type) [Field F] [NumberField F] : ℝ :=
  ∑' m : Ideal (𝓞 F), 1 / (Ideal.absNorm m:ℝ)^2

theorem adjoint_short_energy (E : Finset P) {K C D : ℝ} (hK : 0 < K) (hC : 0 ≤ C)
    {Ω : Finset ι} {d : ι → ℝ} {a : ι → P → ℂˣ}
    (sv : adjointCommonBounds E K C D Ω d a) :
    ∑ i ∈ Ω, d i * ‖adjointShortValue E K (a i)‖^2 ≤ C * adjointSquareCap F := by
  obtain ⟨J,_,count⟩ := ideal_linear_count F
  have sum := adjoint_inverse_square_sum J count
  refine (adjoint_square_sieve sv.2.2.2.1 (adjoint_base_primes E) hK.le
    (Subset.refl _) (adjointSmoothCoeff K)).trans (mul_le_mul_of_nonneg_left
      ((sum_le_sum ?_).trans (sum.sum_le_tsum _ (fun _ _ => by positivity))) hC)
  intro m _
  have he : exp (-(Ideal.absNorm m:ℝ) / K^(1/16:ℝ)) ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (by positivity))
  rw [adjointSmoothCoeff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    div_pow]
  exact div_le_div_of_nonneg_right (by simpa using pow_le_pow_left₀ (exp_pos _).le he 2) (by positivity)

/-- Restrict the first mass factor in Cauchy to the exceptional forms,
while estimating the second moment on the whole packet. -/
theorem adjoint_short_sparse (E : Finset P) {K C D H : ℝ} (hK : 0 < K) (hC : 0 ≤ C)
    {Ω X : Finset ι} {d : ι → ℝ} {a : ι → P → ℂˣ}
    (sv : adjointCommonBounds E K C D Ω d a)
    (sub : X ⊆ Ω) (card : (X.card:ℝ) ≤ H * K^(1/16:ℝ)) :
    ∑ i ∈ X, d i * ‖adjointShortValue E K (a i)‖ ≤
      √(H*D*(log K / K^(1/16:ℝ)) * (C * adjointSquareCap F)) := by
  have pos (i) (hi : i ∈ X) := sv.1 i (sub hi)
  have mass := (sv.2.2.2.2 X sub H card).1
  rw [mul_div_assoc] at mass
  have energy := (sum_le_sum_of_subset_of_nonneg sub (f := fun i =>
    d i * ‖adjointShortValue E K (a i)‖^2) (fun i hi _ =>
      mul_nonneg (sv.1 i hi) (sq_nonneg _))).trans (adjoint_short_energy E hK hC sv)
  exact le_sqrt_of_sq_le ((adjoint_good_cauchy (Subset.refl X) pos
    (fun i => adjointShortValue E K (a i))).trans (mul_le_mul mass energy
      (sum_nonneg fun i hi => mul_nonneg (pos i hi) (sq_nonneg _))
      ((sum_nonneg pos).trans mass)))

omit [IsTotallyReal F] in
/-- This estimate only needs k ≥ 2, independently at every place. -/
theorem adjoint_weight_sparse {K c H : ℝ} (hK : 0 < K) (hc : 0 ≤ c)
    (k : V → ℕ) (hk : ∀ v, 2 ≤ k v) (weight : ∏ v, (k v:ℝ) = K)
    {X : Finset ι} (card : (X.card:ℝ) ≤ H * K^(1/16:ℝ)) (d W : ι → ℝ)
    (pos : ∀ i ∈ X, 0 ≤ d i)
    (hw : ∀ i ∈ X, d i * W i = c / (∏ v, ((k v:ℝ)-1))) :
    ∑ i ∈ X, d i * ‖(W i:ℂ)‖ ≤ H * c * 2^Fintype.card V / K^(15/16:ℝ) := by
  have hv (v : V) : (2:ℝ) ≤ k v := by exact_mod_cast hk v
  have hd : 0 < ∏ v, ((k v:ℝ)-1) := prod_pos fun v _ => by linarith [hv v]
  have comp : K ≤ 2^Fintype.card V * ∏ v, ((k v:ℝ)-1) := by
    rw [← weight,← card_univ,← prod_const,← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => by positivity) (fun v _ => by linarith [hv v])
  have bound (i) (hi : i ∈ X) : d i * ‖(W i:ℂ)‖ ≤ c * 2^Fintype.card V / K := by
    rw [Complex.norm_real,Real.norm_eq_abs,← abs_of_nonneg (pos i hi),← abs_mul,hw i hi,
      abs_of_nonneg (by positivity),div_le_div_iff₀ hd hK,mul_assoc]
    exact mul_le_mul_of_nonneg_left comp hc
  refine (sum_le_sum bound).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right card (by positivity : 0 ≤ c * 2^Fintype.card V / K)).trans_eq ?_
  have e : K = K^(1/16:ℝ)*K^(15/16:ℝ) := by rw [← rpow_add hK]; norm_num
  conv => lhs; rhs; rhs; rw [e]
  field_simp
  ring

def adjointShortCost (F : Type) [Field F] [NumberField F]
    (H C D c K e : ℝ) :=
  C * |e| + (H*c*2^Fintype.card (InfinitePlace F) / K^(15/16:ℝ) +
    √(H*D*(log K / K^(1/16:ℝ)) * (C * adjointSquareCap F)))

omit [IsTotallyReal F] in
theorem adjoint_short_cost_zero (H C D c : ℝ) {e : ℝ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun K => adjointShortCost F H C D c K (e K)) atTop (𝓝 0) := by
  have a := (tendsto_const_nhds (x:=H*c*2^Fintype.card V)).div_atTop
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 15/16))
  have b := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).tendsto_div_nhds_zero
  have s := ((b.const_mul (H*D)).mul_const (C * adjointSquareCap F)).sqrt
  simpa only [adjointShortCost,abs_zero,mul_zero,zero_mul,sqrt_zero,add_zero] using
    (he.abs.const_mul C).add (a.add s)

theorem adjoint_short_transfer (E : Finset P) {K C D H c e : ℝ}
    (hK : 0 < K) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (k : V → ℕ) (hk : ∀ v, 2 ≤ k v) (weight : ∏ v, (k v:ℝ) = K)
    {Ω X : Finset ι} {d W : ι → ℝ} {a : ι → P → ℂˣ}
    (sv : adjointCommonBounds E K C D Ω d a)
    (hw : ∀ i ∈ Ω, d i * W i = c / (∏ v, ((k v:ℝ)-1)))
    (sub : X ⊆ Ω) (card : (X.card:ℝ) ≤ H * K^(1/16:ℝ))
    (short : ∀ i ∈ Ω \ X, ‖(W i:ℂ) - adjointShortValue E K (a i)‖ ≤ e) :
    let Δ := fun i => (W i:ℂ) - adjointShortValue E K (a i)
    (∑ i ∈ Ω, d i * ‖Δ i‖ ≤ adjointShortCost F H C D c K e) ∧
    ∀ b : ι → ℂ, (∀ i ∈ Ω, ‖b i‖ ≤ 1) →
      ‖∑ i ∈ Ω, b i * (d i:ℂ) * Δ i‖ ≤ adjointShortCost F H C D c K e := by
  intro Δ
  have total : ∑ i ∈ Ω, d i * ‖Δ i‖ ≤ adjointShortCost F H C D c K e := by
    rw [← sum_sdiff sub]
    apply add_le_add
    · have h := (sum_le_sum_of_subset_of_nonneg (show Ω \ X ⊆ Ω from sdiff_subset)
        (fun i hi _ => sv.1 i hi)).trans sv.2.1
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h (abs_nonneg e))
      rw [sum_mul]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        ((short i hi).trans (le_abs_self _)) (sv.1 i (mem_sdiff.mp hi).1)
    · refine le_trans ?_ (add_le_add
        (adjoint_weight_sparse hK hc k hk weight card d W (fun i hi => sv.1 i (sub hi))
          (fun i hi => hw i (sub hi))) (adjoint_short_sparse E hK hC sv sub card))
      rw [← sum_add_distrib]
      refine sum_le_sum fun i hi => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sv.1 i (sub hi))
  refine ⟨total,fun b hb => (norm_sum_le _ _).trans ((sum_le_sum ?_).trans total)⟩
  intro i hi
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sv.1 i hi)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sv.1 i hi) (hb i hi)) (norm_nonneg _)

omit [IsTotallyReal F] in
/-- One weight threshold controls both conductors from the same
local data. No lower bound growing with K is needed on each k v. -/
theorem adjoint_joint_cutoff (E : Finset P) (level : P → ℝ) :
    ∀ᶠ K : ℝ in atTop, ∀ T : Finset P, E ⊆ T → ∀ A : P → ℝ,
    (∀ w ∈ T, adjointWDRealization (A w) (if w ∈ E then level w else 0)) →
    ∀ k : V → ℕ, (∀ v, 1 ≤ k v) → (∏ v, (k v:ℝ)) = K →
    let N := ((NumberField.discr F).natAbs:ℝ)^3 * adjointFiniteCost T A
    N ≤ K ∧ N * (∏ v, adjointArchCost 3 (k v)) ≤ K^(2+1:ℝ) := by
  let D := ((NumberField.discr F).natAbs:ℝ)^3
  have hd : 0 ≤ D := by unfold D; positivity
  filter_upwards [adjoint_analytic_cutoff E level D 3 hd (by norm_num),
    eventually_ge_atTop (D * adjointFiniteCost E (fun w => 4 * level w))] with K h j
  intro T sub A wd k hk hw
  exact ⟨(mul_le_mul_of_nonneg_left (adjoint_finite_cap E T sub A level wd) hd).trans j,
    h T sub A wd k hk hw⟩

/-- Density and the short approximation, followed by removal of the
exceptional restriction in weighted L¹. The constants, both errors and
the threshold precede all row-dependent data. -/
theorem adjoint_weighted_short {Λ : Type} (E : Finset P) (level : P → ℝ)
    (family : ℝ → Finset Λ) (cuspidal : Λ → Prop) (central : Λ → ℝ → ℂ)
    (conduct : Λ → ℝ) (full : Λ → ℂ → ℂ)
    (univLaw : ∀ Q u, u ∈ family Q ↔ cuspidal u ∧
      (∀ t : ℝ, 0 < t → central u t = 1) ∧ conduct u ≤ Q)
    (analytic : ∀ u, cuspidal u → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (B : ℝ) (hB : 0 ≤ B)
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        B * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (H J C D c : ℝ) (hC : 0 ≤ C) (hc : 0 ≤ c) :
    let η := adjointEta 2 adjointTZPower (Module.finrank ℚ F)
    ∃ e f : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ Tendsto f atTop (𝓝 0) ∧
    ∀ᶠ K : ℝ in atTop, ∀ (k : V → ℕ), (∀ v, 3 ≤ k v) → (∏ v, (k v:ℝ)) = K →
    ∀ (Χ : Type) (Ω Y : Finset ι) (X : Finset Χ) (lift : ι → Λ) (tw : Χ → ι → ι),
    (Y.card:ℝ) ≤ H → (X.card:ℝ) ≤ J →
    (∀ i ∈ Ω \ Y, ∀ j ∈ Ω \ Y, lift i = lift j → ∃ χ ∈ X, tw χ i = j) →
    ∀ (a : ι → P → ℂˣ) (d W : ι → ℝ), adjointCommonBounds E K C D Ω d a →
    (∀ i ∈ Ω, d i * W i = c / (∏ v, ((k v:ℝ)-1))) →
    (∀ i ∈ Ω, ∀ w ∉ E, ‖(a i w:ℂ)‖ = 1) →
    ∀ (β : ι → P × Fin 3 → ℂ),
    let L := fun i => full (lift i) * adjointDeletion E (β i)
    (∀ i ∈ Ω \ Y, cuspidal (lift i) ∧ (∀ t : ℝ, 0 < t → central (lift i) t = 1) ∧
      (∀ j, j.1 ∈ E → ‖β i j‖ ≤ 1) ∧ adjointTripleMatch E (a i) (β i) ∧
      adjointFullRay (β i) (full (lift i)) ∧
      (W i:ℂ) * adjointZetaDen E 0 = L i 1 ∧
      ∃ (T : Finset P) (A : P → ℝ) (ε : ℂ) (U u : ℝ),
      E ⊆ T ∧ (∀ w ∈ T, adjointWDRealization (A w) (if w ∈ E then level w else 0)) ∧
      let N := ((NumberField.discr F).natAbs:ℝ)^3 * adjointFiniteCost T A
      conduct (lift i) = N * (∏ v, adjointArchCost 3 (k v)) ∧
      ‖ε‖ = 1 ∧ 1 ≤ N ∧ (∀ s : ℂ, s.re = -1 → full (lift i) s = ε * (N:ℂ)^(1/2 - s) *
        (∏ v, adjointGammaQuotient (k v) s) * full (lift i) (1-s)) ∧
      0 ≤ u ∧ ∀ z : ℂ, -1 < z.re → z.re < 2 → ‖full (lift i) z‖ ≤ U * exp (u * ‖z‖^2)) →
    let bad := Ω.filter fun i => i ∈ Y ∨
      ∃ z : ℂ, L i z = 0 ∧ 1-η ≤ z.re ∧ |z.im| ≤ adjointTZHeight K
    let Δ := fun i => (W i:ℂ) - adjointShortValue E K (a i)
    bad ⊆ Ω ∧ (bad.card:ℝ) ≤ (H + B*J) * K^(1/16:ℝ) ∧
    (∀ i ∈ Ω \ bad, ‖Δ i‖ ≤ e K) ∧
    (∑ i ∈ Ω, d i * ‖Δ i‖ ≤ f K) ∧
    ∀ b : ι → ℂ, (∀ i ∈ Ω, ‖b i‖ ≤ 1) → ‖∑ i ∈ Ω, b i * (d i:ℂ) * Δ i‖ ≤ f K := by
  intro η
  obtain ⟨hη,hs⟩ := adjoint_eta_bound 2 adjointTZPower (Module.finrank ℚ F)
    (by norm_num) (by unfold adjointTZPower; positivity)
  obtain ⟨e,he,row⟩ := adjoint_ray_short_rows (ι:=ι) E η hη hs
  refine ⟨e,fun K => adjointShortCost F (H+B*J) C D c K (e K),he,
    adjoint_short_cost_zero _ _ _ _ he,?_⟩
  filter_upwards [row,adjoint_joint_cutoff E level,eventually_ge_atTop (3:ℝ)]
    with K hr cutoff hK
  intro k hk weight Χ Ω Y X lift tw hY hX ht a d W sv hw ha β L data bad Δ
  have hk1 (v) : 1 ≤ k v := le_trans (by decide) (hk v)
  have hu (i) (hi : i ∈ Ω \ Y) : lift i ∈ family (K^(2+1:ℝ)) := by
    obtain ⟨cus,cen,_,_,_,_,T,A,_,_,_,sub,wd,eq,_⟩ := data i hi
    exact (univLaw _ _).mpr ⟨cus,cen,eq.le.trans (cutoff T sub A wd k hk1 weight).2⟩
  have hbad := (adjoint_deleted_zero_density E family full B hB
    (fun Q u h => analytic u ((univLaw Q u).mp h).1) tz K hK Ω Y X lift tw hu ht β
    (fun i hi => (data i hi).2.2.1)).2
  have sub : bad ⊆ Ω := filter_subset _ _
  have card : (bad.card:ℝ) ≤ (H + B*J) * K^(1/16:ℝ) := by
    rw [add_mul]
    have hp := one_le_rpow (show 1 ≤ K by linarith) (show (0:ℝ) ≤ 1/16 by norm_num)
    exact hbad.trans (add_le_add (hY.trans (le_mul_of_one_le_right
      ((Nat.cast_nonneg _).trans hY) hp))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX hB) (by linarith)))
  have short : ∀ i ∈ Ω \ bad, ‖Δ i‖ ≤ e K := by
    apply hr k Ω bad a W hk weight ha
    intro i hi
    obtain ⟨hΩ,hnot⟩ := mem_sdiff.mp hi
    have hiy := mem_sdiff.mpr ⟨hΩ,fun hy : i ∈ Y => hnot (mem_filter.mpr ⟨hΩ,Or.inl hy⟩)⟩
    obtain ⟨cus,_,hb,hm,ray,hW,T,A,ε,U,u,hT,wd,_,hε,hN,fe,hc',ord⟩ := data i hiy
    refine ⟨β i,full (lift i),ε,_,U,u,hb,hm,(analytic _ cus).1,ray,hε,hN,
      (cutoff T hT A wd k hk1 weight).1,fe,hc',ord,?_,hW⟩
    intro z hz _ ht' heq
    exact hnot (mem_filter.mpr ⟨hΩ,Or.inr ⟨z,mul_eq_zero_of_left heq _,hz,ht'⟩⟩)
  exact ⟨sub,card,short,adjoint_short_transfer E (by linarith) hC hc k
    (fun v => le_trans (by decide) (hk v)) weight sv hw sub card short⟩

end QuadraticTwists.Hilbert.Hecke
