import HilbertAdjointDirichletRatio
import HilbertWWFixedSieve

/-! §29, lines 6940–6950. Rectangular exhaustion by the prime norm
cutoff and the exponent cutoff, retaining the actual integral ideals. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset IsDedekindDomain Filter Topology
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "I" => Ideal (𝓞 F)
local notation "N" => Ideal.absNorm
variable {S : Set (Ideal (𝓞 F))} {X : ℝ} (E : Finset (FinitePlace F))
  (he : ∀ w : (FinitePlace F), w ∈ E ↔ w.maximalIdeal.asIdeal ∈ S)
  (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
  (a : (FinitePlace F) → ℂˣ) (s : ℂ)

abbrev adjointAway (S : Set (Ideal (𝓞 F))) := {b : Ideal (𝓞 F) // b ≠ 0 ∧ ∀ p ∈ S, ¬p ∣ b}

def adjointTerm (b : adjointAway S) :=
  wwEulerCoeff E (fun w => (a w:ℂ)) (b.val^2) * (N b.val:ℂ)^(-s)

def adjointIndex (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime) (k : Places S X → ℕ) :
    adjointAway S :=
  ⟨idealIndex k,prod_ne_zero_iff.mpr (fun q _ => pow_ne_zero _ q.property.1),
    fun p hp => index_good k p hp (hs p hp).1 (hs p hp).2⟩

theorem adjoint_index_inj (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime) :
    Function.Injective (adjointIndex (X:=X) hs) := by
  intro k l h
  have e : idealIndex k = idealIndex l := congrArg Subtype.val h
  exact funext fun i => le_antisymm ((idealIndex_dvd k l).mp (dvd_of_eq e) i)
    ((idealIndex_dvd l k).mp (dvd_of_eq e.symm) i)

def adjointPlace (he : ∀ w : P, w ∈ E ↔ w.maximalIdeal.asIdeal ∈ S)
    (q : Places S X) : {w : P // w ∉ E} :=
  ⟨goodPlace q,fun h => q.property.2.2.1 (by
    have t := (he _).mp h
    unfold goodPlace at t
    rwa [FinitePlace.maximalIdeal_mk] at t)⟩

theorem adjoint_place_inj (he : ∀ w : P, w ∈ E ↔ w.maximalIdeal.asIdeal ∈ S) :
    Function.Injective (adjointPlace (X:=X) E he) :=
  fun _ _ h => good_inj (congrArg Subtype.val h)

include he hs in
theorem adjoint_term_prod (k : Places S X → ℕ) :
    adjointTerm E a s (adjointIndex hs k) =
      ∏ q, adjointEulerSeries (goodPlace q) (a (goodPlace q)) s (k q) := by
  let f := wwEulerCoeff E (fun w => (a w:ℂ))
  have eq : (idealIndex k)^2 = idealIndex (fun q => 2*k q) := by
    unfold idealIndex
    rw [← prod_pow]
    exact prod_congr rfl fun i _ => by rw [← pow_mul,mul_comm]
  change f ((idealIndex k)^2) * (N (idealIndex k):ℂ)^(-s) = _
  rw [eq,hecke_index_product f (wwEulerCoeff_one _ _) (wwEulerCoeff_mul _ _)]
  let g : I → ℂ := fun b => (N b:ℂ)^(-s)
  have gm (u v : I) (_ : IsCoprime u v) : g (u*v) = g u * g v := by
    unfold g
    rw [map_mul,Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
  rw [show (N (idealIndex k):ℂ)^(-s) = ∏ q, g (q.val^k q) from
    hecke_index_product g (by simp [g]) gm k,← prod_mul_distrib]
  refine prod_congr rfl fun q _ => ?_
  have hq : (goodPlace q).maximalIdeal.asIdeal = q.val :=
    congrArg HeightOneSpectrum.asIdeal (FinitePlace.maximalIdeal_mk (goodPrime q))
  have hne : goodPlace q ∉ E := (adjointPlace E he q).property
  unfold f g adjointEulerSeries adjointPrimePower
  rw [← hq,wwEulerCoeff_pow,wwEulerFactor,if_neg hne,
    satake_laurent _ (a _).ne_zero,map_pow,Nat.cast_pow,← Complex.natCast_cpow_natCast_mul,
    Complex.cpow_nat_mul]

def adjointBox (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime) (X : ℝ) (n : ℕ) :=
  (Fintype.piFinset (fun _ : Places S X => range n)).image (adjointIndex hs)

include hs in
theorem adjoint_box_exhaust (t : Finset (adjointAway S)) :
    ∀ᶠ X : ℝ in atTop, ∀ᶠ n : ℕ in atTop, t ⊆ adjointBox hs X n := by
  have h : ∀ᶠ X : ℝ in atTop, ∀ b ∈ t, (N b.val:ℝ) ≤ X :=
    (eventually_all_finset t).mpr fun b _ => eventually_ge_atTop _
  filter_upwards [h] with X hx
  refine (eventually_all_finset t (p:=fun b n => b ∈ adjointBox hs X n)).mpr ?_
  intro b hb
  let k := heckeExponents (S:=S) (K:=X) b.val
  have hk : idealIndex k = b.val := ww_away_index
    ((awayIdeals_mem _).mpr ⟨b.property.1,hx b hb,b.property.2⟩)
  filter_upwards [eventually_gt_atTop (univ.sup k)] with n hn
  refine mem_image.mpr ⟨k,Fintype.mem_piFinset.mpr ?_,Subtype.ext hk⟩
  exact fun i => mem_range.mpr ((le_sup (f:=k) (mem_univ i)).trans_lt hn)

include he in
theorem adjoint_places_exhaust :
    Tendsto (fun X : ℝ => univ.image (adjointPlace (X:=X) E he)) atTop atTop := by
  apply tendsto_atTop.2
  intro t
  refine (eventually_all_finset t (p:=fun w X => w ∈ univ.image (adjointPlace (X:=X) E he))).mpr ?_
  intro w _
  filter_upwards [eventually_ge_atTop (N w.val.maximalIdeal.asIdeal:ℝ)] with X hx
  let q : Places S X := ⟨_,w.val.maximalIdeal.ne_bot,w.val.maximalIdeal.isPrime,
    fun h => w.property ((he _).mpr h),hx⟩
  exact mem_image.mpr ⟨q,mem_univ _,Subtype.ext (FinitePlace.mk_maximalIdeal w.val)⟩

variable (ha : ∀ w, ‖(a w:ℂ)‖ = 1) (hu : 1 < s.re)
include he hs ha hu

theorem adjoint_ideal_summable : Summable (adjointTerm (S:=S) E a s) := by
  obtain ⟨C,hC⟩ := adjoint_ratio_uniform E s hu
  apply Summable.of_norm
  apply summable_of_sum_le (fun _ => norm_nonneg _) (c:=C)
  intro t
  obtain ⟨Y,hy⟩ := (adjoint_box_exhaust hs t).exists
  obtain ⟨n,hn⟩ := hy.exists
  refine le_trans (sum_le_sum_of_subset_of_nonneg hn (fun _ _ _ => norm_nonneg _)) ?_
  have h := hC (fun w => a w.val) (fun w => ha w.val)
    (univ.image (adjointPlace (X:=Y) E he))
  rw [prod_image (adjoint_place_inj E he).injOn] at h
  rw [adjointBox,sum_image (adjoint_index_inj hs).injOn]
  simp_rw [adjoint_term_prod E he hs a s,norm_prod]
  rw [sum_prod_piFinset (range n) (fun (q : Places S Y) j => ‖adjointEulerSeries (goodPlace q) (a (goodPlace q)) s j‖)]
  refine le_trans (prod_le_prod (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) ?_) h
  intro q _
  exact (adjoint_ratio_local (goodPlace q) _ (ha _) s hu).summable.norm.sum_le_tsum _
    (fun _ _ => norm_nonneg _)

theorem adjoint_ideal_series :
    ∃ L Z : ℂ, L ≠ 0 ∧ Z ≠ 0 ∧
      HasProd (fun w : {w : P // w ∉ E} => adjointEulerFactor w.val (a w.val) s) L ∧
      HasProd (fun w : {w : P // w ∉ E} => (1-adjointPrimePower w.val (2*s))⁻¹) Z ∧
      HasSum (adjointTerm (S:=S) E a s) (L/Z) := by
  obtain ⟨L,Z,hL,hZ,hp,hq,hr⟩ := adjoint_dirichlet_ratio E (fun w => a w.val)
    (fun w => ha w.val) s hu
  refine ⟨L,Z,hL,hZ,hp,hq,?_⟩
  let f := adjointTerm (S:=S) E a s
  let g := fun w : {w : P // w ∉ E} => ∑' n, adjointEulerSeries w.val (a w.val) s n
  let T := fun Y : ℝ => univ.image (adjointPlace (X:=Y) E he)
  have lim : Tendsto (fun Y => ∏ w ∈ T Y, g w) atTop (𝓝 (L/Z)) :=
    by unfold HasProd at hr; exact hr.comp (adjoint_places_exhaust E he)
  have inner (Y : ℝ) : Tendsto (fun n => ∑ b ∈ adjointBox hs Y n, f b) atTop
      (𝓝 (∏ w ∈ T Y, g w)) := by
    unfold T f
    rw [prod_image (adjoint_place_inj E he).injOn]
    simp_rw [adjointBox,sum_image (adjoint_index_inj hs).injOn,adjoint_term_prod E he hs a s,
      sum_prod_piFinset]
    apply tendsto_finset_prod
    intro q _
    exact (adjoint_ratio_local (goodPlace q) _ (ha _) s hu).summable.hasSum.tendsto_sum_nat
  have hf : Summable f := adjoint_ideal_summable E he hs a s ha hu
  suffices (∑' b, f b) = L/Z by rw [← this]; exact hf.hasSum
  apply tendsto_nhds_unique _ lim
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨t,ht⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hf.hasSum) _ (half_pos hε))
  filter_upwards [adjoint_box_exhaust hs t] with Y hY
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply le_of_tendsto ((inner Y).dist tendsto_const_nhds)
  filter_upwards [hY] with n hn
  exact (ht _ hn).le

end QuadraticTwists.Hilbert.Hecke
