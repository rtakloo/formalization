import HilbertAdjointFiniteSeries
import HilbertAdjointCoefficientLimit

/-! §29 lines 6960–6974. Identify the prime coefficient and obtain a
uniform error function valid for the varying packets in the sieve. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter Topology IsDedekindDomain
open scoped Classical
set_option maxHeartbeats 650000
variable {F : Type} [Field F] [NumberField F]
local notation "I" => Ideal (𝓞 F)
local notation "N" => Ideal.absNorm
variable (E : Finset (FinitePlace F)) (R : ℝ)

theorem adjoint_supported_iff (b : adjointAway (mixedPrimeSet E)) :
    b ∈ adjointSupported E R ↔ ∀ p : I, p ≠ ⊥ → p.IsPrime → p ∣ b.val → (N p:ℝ) ≤ R := by
  constructor
  · rintro ⟨k,rfl⟩ p hp hpr hd
    have hh := Ideal.prime_of_isPrime hp hpr
    obtain ⟨q,_,hq⟩ := (hh.dvd_finset_prod_iff (fun q => q.val ^ k q)).mp hd
    have he := (q.property.2.1.isMaximal q.property.1).eq_of_le hpr.ne_top
      (Ideal.dvd_iff_le.mp (hh.dvd_of_dvd_pow hq))
    rw [← he]
    exact q.property.2.2.2
  intro h
  refine ⟨heckeExponents b.val,Subtype.ext ?_⟩
  change idealIndex (heckeExponents (S:=mixedPrimeSet E) (K:=R) b.val) = b.val
  let G := univ.image (goodPlace (S:=mixedPrimeSet E) (K:=R))
  have hs (w : FinitePlace F) (hw : w ∉ G) : localExponent b.val w = 0 := by
    by_contra hh
    have hd := (Associates.count_ne_zero_iff_dvd b.property.1 w.maximalIdeal.irreducible).mp hh
    let q : Places (mixedPrimeSet E) R := ⟨_,w.maximalIdeal.ne_bot,w.maximalIdeal.isPrime,
      fun hw => b.property.2 _ hw hd,h _ w.maximalIdeal.ne_bot w.maximalIdeal.isPrime hd⟩
    exact hw (mem_image.mpr ⟨q,mem_univ _,FinitePlace.mk_maximalIdeal w⟩)
  obtain ⟨t,he,hp⟩ := ideal_places b.property.1
  let f := fun w : FinitePlace F => w.maximalIdeal.asIdeal ^ localExponent b.val w
  calc
    idealIndex (heckeExponents (S:=mixedPrimeSet E) (K:=R) b.val) = ∏ w ∈ G, f w := by
      unfold G
      rw [prod_image good_inj.injOn]
      apply prod_congr rfl
      intro q _
      unfold f
      rw [show (goodPlace q).maximalIdeal.asIdeal = q.val from
        congrArg HeightOneSpectrum.asIdeal (FinitePlace.maximalIdeal_mk (goodPrime q))]
      rfl
    _ = ∏ w ∈ G ∪ t, f w := prod_subset subset_union_left (fun w _ hw => by simp [f,hs w hw])
    _ = ∏ w ∈ t, f w := (prod_subset subset_union_right (fun w _ hw => by simp [f,he w hw])).symm
    _ = b.val := hp

theorem adjoint_trunc_reindex (a : FinitePlace F → ℂˣ) {Y : ℝ} (hy : 0 ≤ Y) :
    ∑ b ∈ adjointTrunc E R Y, adjointTerm E a 1 b.val =
      ∑ b ∈ awayIdeals (mixedPrimeSet E) Y, adjointPrimeCoeff R b *
        wwEulerCoeff E (fun w => (a w:ℂ)) (b^2) := by
  let p := fun b : I => ∀ q : I, q ≠ ⊥ → q.IsPrime → q ∣ b → (N q:ℝ) ≤ R
  have hm (b : adjointSupported E R) : b ∈ adjointTrunc E R Y ↔ (N b.val.val:ℝ) ≤ Y := by
    rw [adjointTrunc,Set.Finite.mem_toFinset]
    exact Nat.le_floor_iff hy
  have he : (adjointTrunc E R Y).image (fun b => b.val.val) =
      (awayIdeals (mixedPrimeSet E) Y).filter p := by
    ext b
    rw [mem_image,mem_filter,awayIdeals_mem]
    constructor
    · rintro ⟨c,hc,rfl⟩
      exact ⟨⟨c.val.property.1,(hm c).mp hc,c.val.property.2⟩,
        (adjoint_supported_iff E R _).mp c.property⟩
    · rintro ⟨⟨hn,hu,hc⟩,hp⟩
      let c : adjointSupported E R := ⟨⟨b,hn,hc⟩,(adjoint_supported_iff E R _).mpr hp⟩
      exact ⟨c,(hm c).mpr hu,rfl⟩
  simp only [adjointPrimeCoeff,ite_mul,zero_mul]
  rw [← sum_filter,← he,sum_image (show Function.Injective
    (fun b : adjointSupported E R => b.val.val) from fun _ _ h => Subtype.ext (Subtype.ext h)).injOn]
  exact sum_congr rfl fun b _ => by simp [adjointTerm,Complex.cpow_neg,mul_comm]

theorem adjoint_sharp_approx (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ K : ℝ in atTop, ∀ a : FinitePlace F → ℂˣ, (∀ w ∉ E, ‖(a w:ℂ)‖ = 1) →
      ‖(↑(∏ w ∈ adjointCutoff E R \ E, adjointWeight (adjointQ w) (2*(a w:ℂ).re) : ℝ) : ℂ) -
        ∑ b ∈ awayIdeals (mixedPrimeSet E) (K^(1/8:ℝ)), adjointPrimeCoeff R b *
          wwEulerCoeff E (fun w => (a w:ℂ)) (b^2)‖ < ε := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).eventually
    (adjoint_uniform_tail E R ε hε),eventually_ge_atTop (0:ℝ)] with K h hk
  intro a ha
  rw [← adjoint_trunc_reindex E R a (by positivity)]
  exact h a ha


def adjointSharpError (K : ℝ) : ℝ :=
  let g := fun b : adjointSupported E R => ‖adjointTerm E (fun _ => 1) 1 b.val‖
  (∑' b, g b) - ∑ b ∈ adjointTrunc E R (K^(1/8:ℝ)), g b

theorem adjoint_sharp_error_limit : Tendsto (adjointSharpError E R) atTop (𝓝 0) := by
  let g := fun b : adjointSupported E R => ‖adjointTerm E (fun _ => 1) 1 b.val‖
  have hg : Summable g := (adjoint_finite_series E R (fun _ => 1) (by simp)).summable.norm
  have ht : Tendsto (adjointTrunc E R) atTop atTop := by
    apply tendsto_atTop.2
    intro u
    refine (eventually_all_finset u (p:=fun b Y => b ∈ adjointTrunc E R Y)).mpr ?_
    intro b _
    filter_upwards [eventually_ge_atTop (Ideal.absNorm b.val.val : ℝ)] with Y hY
    rw [adjointTrunc,Set.Finite.mem_toFinset]
    exact Nat.le_floor hY
  have h := (hg.hasSum.comp ht).comp (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8))
  simpa only [sub_self] using h.const_sub (∑' b, g b)

theorem adjoint_sharp_error_bound (K : ℝ) (hk : 0 ≤ K) (a : FinitePlace F → ℂˣ)
    (ha : ∀ w ∉ E, ‖(a w:ℂ)‖ = 1) :
    ‖(↑(∏ w ∈ adjointCutoff E R \ E, adjointWeight (adjointQ w) (2*(a w:ℂ).re) : ℝ) : ℂ) -
      ∑ b ∈ awayIdeals (mixedPrimeSet E) (K^(1/8:ℝ)), adjointPrimeCoeff R b *
        wwEulerCoeff E (fun w => (a w:ℂ)) (b^2)‖ ≤ adjointSharpError E R K := by
  rw [← adjoint_trunc_reindex E R a (by positivity)]
  let t := adjointTrunc E R (K^(1/8:ℝ))
  let f := fun b : adjointSupported E R => adjointTerm E a 1 b.val
  let g := fun b : adjointSupported E R => ‖adjointTerm E (fun _ => 1) 1 b.val‖
  have hg : Summable g := (adjoint_finite_series E R (fun _ => 1) (by simp)).summable.norm
  have hf := adjoint_finite_series E R a ha
  unfold HasSum at hf
  have hg' := hg.hasSum
  unfold HasSum at hg'
  apply le_of_tendsto_of_tendsto ((hf.sub (tendsto_const_nhds (x:=∑ b ∈ t, f b))).norm)
    (hg'.sub (tendsto_const_nhds (x:=∑ b ∈ t, g b)))
  filter_upwards [eventually_ge_atTop t] with u hu
  change ‖∑ b ∈ u, f b - ∑ b ∈ t, f b‖ ≤ ∑ b ∈ u, g b - ∑ b ∈ t, g b
  rw [← sum_sdiff_eq_sub hu,← sum_sdiff_eq_sub hu]
  exact (norm_sum_le _ _).trans (sum_le_sum fun b _ => adjoint_finite_dom E R a ha b)

end QuadraticTwists.Hilbert.Hecke
