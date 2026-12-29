import HilbertHarmonicRamifiedCharacter
import HilbertMixedCylinderOpen
import HilbertHarmonicDeterminantCharacter
import HilbertMixedIdeleProj

/-! §22, lines 5108–5112. The rational quadratic character as a
continuous character of the actual idèle class group. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Topology Finset
open scoped Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000

local notation "P" => FinitePlace ℚ
local notation "A" => AdeleRing (𝓞 ℚ) ℚ
local notation "W" => harmonicRatPlace
variable {p : ℕ} [Fact p.Prime]
local notation "K" => fieldAt (W p)

theorem harmonic_norm_nat (n : ℕ) : ‖(n:K)‖ = ‖(n:ℚ_[p])‖ := by
  have hp := (Fact.out : p.Prime)
  have he := (harmonic_rat_place p hp).2
  induction n using Nat.recOnMul with
  | h0 => simp
  | h1 => simp
  | hp r hr =>
    by_cases h : p = r
    · subst r
      have h := harmonic_local_generator (W p)
      rw [he] at h
      rw [h,padicNormE.norm_p]
    rw [harmonic_local_other (W p) r hr (by rwa [he])]
    symm
    have hh : ¬(p:ℤ) ∣ (r:ℤ) := by
      exact_mod_cast (mt (Nat.prime_dvd_prime_iff_eq hp hr).mp h)
    have t := (padicNormE.norm_int_lt_one_iff_dvd (p:=p) r).not.mpr hh
    have e := le_antisymm (padicNormE.norm_int_le_one (p:=p) r) (le_of_not_gt t)
    simpa using e
  | h a b ha hb => rw [Nat.cast_mul,Nat.cast_mul,norm_mul,norm_mul,ha,hb]

theorem harmonic_norm_rat (x : ℚ) : ‖(x:K)‖ = ‖(x:ℚ_[p])‖ := by
  rw [Rat.cast_def,Rat.cast_def,norm_div,norm_div,harmonic_norm_nat]
  congr 1
  cases x.num with
  | ofNat n => simpa using harmonic_norm_nat (p:=p) n
  | negSucc n => simpa only [Int.cast_negSucc,norm_neg,Nat.cast_add,Nat.cast_one] using harmonic_norm_nat (p:=p) (n+1)

theorem harmonic_completion :
    ∃ e : K →+* ℚ_[p], ∀ x, ‖e x‖ = ‖x‖ := by
  let i := finiteEmbedding (W p)
  let f := Rat.castHom ℚ_[p]
  have hd : DenseRange i := by
    change DenseRange (FinitePlace.embedding (W p).maximalIdeal)
    exact UniformSpace.Completion.denseRange_coe
  letI : UniformSpace ℚ := UniformSpace.comap i inferInstance
  have hi : IsUniformInducing i := ⟨rfl⟩
  have hf : UniformContinuous f := by
    have hu := hi.uniformContinuous
    rw [UniformContinuous,Metric.uniformity_basis_dist.tendsto_right_iff] at hu ⊢
    intro ε hε
    filter_upwards [hu ε hε] with x hx
    change dist (f x.1) (f x.2) < ε
    change dist (i x.1) (i x.2) < ε at hx
    rw [dist_eq_norm,← map_sub] at hx ⊢
    have eq (t : ℚ) : i t = (t:K) := by simp
    rw [eq,harmonic_norm_rat] at hx
    exact hx
  let e := IsDenseInducing.extendRingHom hi hd hf
  have hc : Continuous e := (uniformContinuous_uniformly_extend hi hd hf).continuous
  refine ⟨e,fun x => hd.induction_on x (isClosed_eq hc.norm continuous_norm) ?_⟩
  intro a
  change ‖e (i a)‖ = ‖i a‖
  rw [show i a = (a:K) by simp,map_ratCast,harmonic_norm_rat]


variable {D : ℤ} (hD : rationalFundamental D) (j : InfinitePlace ℚ)
local notation "B" => D.natAbs.primeFactors

def harmonicOutside (hD : rationalFundamental D) (v : P) : Aˣ →* ℂ :=
  if h : ¬ (harmonicRatNorm v:ℤ) ∣ D then
    ((harmonicRatUnram v (harmonic_rat_unit D hD v h).unit).toMonoidHom.comp
      (Units.coeHom _)).comp (Units.map (finiteAxisCoord v).toMonoidHom)
  else 1

theorem harmonic_outside_unit (v : P) (y : Aˣ)
    (hy : ‖(mellinFiniteUnit v y).val‖ = 1) : harmonicOutside hD v y = 1 := by
  unfold harmonicOutside
  split
  · exact (harmonic_rat_unram v _).2.1 _ hy
  rfl

theorem harmonic_outside_support (y : Aˣ) :
    (Function.mulSupport (fun v => harmonicOutside hD v y)).Finite := by
  apply eventually_cofinite.mp
  filter_upwards [mellinFinite_norm y] with v hv
  exact harmonic_outside_unit hD v y hv

def harmonicInertia (hD : rationalFundamental D) (r : B) : Aˣ →* ℂ :=
  letI : Fact r.val.Prime := ⟨Nat.prime_of_mem_primeFactors r.property⟩
  let e := (harmonic_completion (p:=r.val)).choose
  ((harmonicPadicChar hD r.property).toMonoidHom.comp
    (e.toMonoidHom.comp (Units.coeHom _))).comp
    (Units.map (finiteAxisCoord (W r.val)).toMonoidHom)

theorem harmonic_inertia_apply (r : B) (y : Aˣ) :
    letI : Fact r.val.Prime := ⟨Nat.prime_of_mem_primeFactors r.property⟩
    harmonicInertia hD r y = harmonicPadicChar hD r.property
      ((harmonic_completion (p:=r.val)).choose (mellinFiniteUnit (W r.val) y).val) := rfl

include hD in
theorem harmonic_sign_sq : (D.sign:ℂ)^2 = 1 := by
  have hd : D ≠ 0 := by
    rcases hD with h | ⟨d,rfl,_,hd⟩
    · exact Int.natAbs_ne_zero.mp h.2.ne_zero
    exact mul_ne_zero (by decide) (Int.natAbs_ne_zero.mp hd.ne_zero)
  rcases lt_or_gt_of_ne hd with h|h
  · rw [Int.sign_eq_neg_one_of_neg h]; norm_num
  rw [Int.sign_eq_one_of_pos h]; norm_num

def harmonicInfinitySign (hD : rationalFundamental D) (j : InfinitePlace ℚ) : Aˣ →* ℂ where
  toFun y := if 0 < (mellinRealUnit j y).val then 1 else (D.sign:ℂ)
  map_one' := by simp [mellinRealUnit]
  map_mul' x y := by
    rw [show mellinRealUnit j (x*y) = mellinRealUnit j x * mellinRealUnit j y from map_mul _ _ _,
      Units.val_mul]
    rcases lt_or_gt_of_ne (mellinRealUnit j x).ne_zero with hx|hx <;>
      rcases lt_or_gt_of_ne (mellinRealUnit j y).ne_zero with hy|hy
    · rw [if_pos (mul_pos_of_neg_of_neg hx hy),if_neg (not_lt.mpr hx.le),if_neg (not_lt.mpr hy.le),
        ← sq,harmonic_sign_sq hD]
    · rw [if_neg (not_lt.mpr (mul_neg_of_neg_of_pos hx hy).le),if_neg (not_lt.mpr hx.le),if_pos hy,mul_one]
    · rw [if_neg (not_lt.mpr (mul_neg_of_pos_of_neg hx hy).le),if_pos hx,if_neg (not_lt.mpr hy.le),one_mul]
    rw [if_pos (mul_pos hx hy),if_pos hx,if_pos hy,one_mul]

def harmonicIdele (hD : rationalFundamental D) (j : InfinitePlace ℚ) : Aˣ →* ℂ where
  toFun y := harmonicInfinitySign hD j y * (∏ r : B, harmonicInertia hD r y) *
    ∏ᶠ v, harmonicOutside hD v y
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul,prod_mul_distrib]
    rw [finprod_mul_distrib (harmonic_outside_support hD x) (harmonic_outside_support hD y)]
    ring

theorem harmonic_idele_sq (y : Aˣ) : harmonicIdele hD j y ^ 2 = 1 := by
  rw [← map_pow]
  change harmonicInfinitySign hD j (y^2) * (∏ r : B, harmonicInertia hD r (y^2)) *
    (∏ᶠ v, harmonicOutside hD v (y^2)) = 1
  have ha : harmonicInfinitySign hD j (y^2) = 1 := by
    rw [map_pow]
    change (if 0 < (mellinRealUnit j y).val then (1:ℂ) else (D.sign:ℂ))^2 = 1
    split
    · exact one_pow _
    exact harmonic_sign_sq hD
  rw [ha,one_mul,prod_eq_one (fun r _ => ?_),one_mul]
  · apply finprod_eq_one_of_forall_eq_one
    intro v
    rw [map_pow]
    unfold harmonicOutside
    split
    · exact (harmonic_rat_unram v _).1 _ (mellinFiniteUnit v y).ne_zero
    exact one_pow _
  rw [map_pow,harmonic_inertia_apply]
  letI : Fact r.val.Prime := ⟨Nat.prime_of_mem_primeFactors r.property⟩
  exact harmonic_padic_sq hD r.property _ ((map_ne_zero _).mpr (mellinFiniteUnit _ y).ne_zero)

theorem harmonic_idele_nat (n : ℕ) (hn : n ≠ 0) (y : Aˣ) (hy : y.val = n) :
    harmonicIdele hD j y = 1 := by
  have ha : harmonicInfinitySign hD j y = 1 := by
    change (if 0 < realAxisCoord j y.val then (1:ℂ) else _) = _
    rw [hy,map_natCast,if_pos (by positivity)]
  have hb (r : B) : harmonicInertia hD r y = harmonicRamifiedAt hD n r.val := by
    letI : Fact r.val.Prime := ⟨Nat.prime_of_mem_primeFactors r.property⟩
    have e : (mellinFiniteUnit (W r.val) y).val = n := by
      change finiteAxisCoord _ y.val = _
      rw [hy,map_natCast]
    rw [harmonic_inertia_apply,e,map_natCast (harmonic_completion (p:=r.val)).choose,
      harmonicRamifiedAt,dif_pos r.property]
  have hc (v : P) : harmonicOutside hD v y = harmonicAwayAt hD n v := by
    unfold harmonicOutside harmonicAwayAt
    split
    · change harmonicRatUnram v _ (finiteAxisCoord v y.val) = _
      rw [hy,map_natCast (finiteAxisCoord v)]
    rfl
  change harmonicInfinitySign hD j y * (∏ r : B, harmonicInertia hD r y) *
    (∏ᶠ v, harmonicOutside hD v y) = 1
  rw [ha,one_mul,prod_congr rfl (fun p _ => hb p),prod_coe_sort B (harmonicRamifiedAt hD n),
    ← tprod_eq_finprod (harmonic_outside_support hD y),funext hc]
  exact harmonic_diagonal_cancel hD n hn

theorem harmonic_idele_neg (y : Aˣ) (hy : y.val = -1) :
    harmonicIdele hD j y = 1 := by
  have ha : harmonicInfinitySign hD j y = (D.sign:ℂ) := by
    change (if 0 < realAxisCoord j y.val then (1:ℂ) else _) = _
    rw [hy,map_neg,map_one,if_neg (by norm_num)]
  have hb : (∏ r : B, harmonicInertia hD r y) = (D.sign:ℂ) := by
    rw [← harmonic_ramified_sign hD]
    refine prod_congr rfl fun r _ => ?_
    letI : Fact r.val.Prime := ⟨Nat.prime_of_mem_primeFactors r.property⟩
    have e : (mellinFiniteUnit (W r.val) y).val = -1 := by
      change finiteAxisCoord _ y.val = _
      rw [hy,map_neg,map_one]
    rw [harmonic_inertia_apply,e,map_neg (harmonic_completion (p:=r.val)).choose,map_one]
  have hc (v : P) : harmonicOutside hD v y = 1 := by
    apply harmonic_outside_unit
    change ‖finiteAxisCoord v y.val‖ = 1
    rw [hy,map_neg,map_one,norm_neg,norm_one]
  change harmonicInfinitySign hD j y * (∏ r : B, harmonicInertia hD r y) *
    (∏ᶠ v, harmonicOutside hD v y) = 1
  rw [ha,hb,finprod_eq_one_of_forall_eq_one hc,mul_one,← sq,harmonic_sign_sq hD]

local notation "ι" => Units.map (RingHom.toMonoidHom (algebraMap ℚ A))

theorem harmonic_idele_rational (x : ℚˣ) : harmonicIdele hD j (ι x) = 1 := by
  have hz (z : ℚˣ) (n : ℕ) (hn : n ≠ 0) (h : z.val = n) : harmonicIdele hD j (ι z) = 1 := by
    apply harmonic_idele_nat hD j n hn
    change algebraMap ℚ A z.val = _
    rw [h,map_natCast]
  let d := Units.mk0 (x.val.den : ℚ) (by exact_mod_cast x.val.den_ne_zero)
  have hd := hz d _ x.val.den_ne_zero rfl
  have he : (x*d).val = (x.val.num:ℚ) := by
    change x.val * (x.val.den:ℚ) = _
    exact Rat.mul_den_eq_num _
  have h : harmonicIdele hD j (ι (x*d)) = 1 := by
    generalize x.val.num = k at he
    cases k with
    | ofNat n =>
      have hn : (x*d).val = n := by simpa using he
      exact hz _ n (fun e => (x*d).ne_zero (by rw [hn,e,Nat.cast_zero])) hn
    | negSucc n =>
      have ht := harmonic_idele_neg hD j (ι (-1)) (by
        change algebraMap ℚ A (-1) = _
        rw [map_neg,map_one])
      have hn : ((-1:ℚˣ)*(x*d)).val = (↑(n+1:ℕ):ℚ) := by
        rw [Units.val_mul,he]; simp [Int.negSucc_eq]
      have hh := hz _ _ (Nat.succ_ne_zero n) hn
      rwa [map_mul,map_mul,ht,one_mul] at hh
  rwa [map_mul,map_mul,hd,mul_one] at h


def harmonicIdeleClass (hD : rationalFundamental D) (j : InfinitePlace ℚ) :
    mellinClass ℚ →* ℂˣ :=
  QuotientGroup.lift (ι).range (harmonicIdele hD j).toHomUnits (by
    rintro y ⟨x,rfl⟩
    exact Units.ext (harmonic_idele_rational hD j x))

theorem harmonic_idele_class_sq (z : mellinClass ℚ) :
    harmonicIdeleClass hD j z ^ 2 = 1 := by
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective z
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact harmonic_idele_sq hD j y

def harmonicRay (D : ℤ) (v : P) : ℕ :=
  if harmonicRatNorm v ∈ D.natAbs.primeFactors then rationalExponent D (harmonicRatNorm v) else 0

theorem harmonic_ray_support (v : P) (hv : v ∉ (B).image W) : harmonicRay D v = 0 := by
  unfold harmonicRay
  exact if_neg fun h => hv (mem_image.mpr ⟨_,h,harmonic_rat_inverse v⟩)

theorem harmonic_inertia_congr (r : B) (y : Aˣ)
    (hu : ‖(mellinFiniteUnit (W r.val) y).val‖ = 1)
    (hd : ‖(mellinFiniteUnit (W r.val) y).val - 1‖ ≤
      ((r.val:ℝ)⁻¹)^(rationalExponent D r.val)) : harmonicInertia hD r y = 1 := by
  letI : Fact r.val.Prime := ⟨Nat.prime_of_mem_primeFactors r.property⟩
  let e := (harmonic_completion (p:=r.val)).choose
  have he (x : fieldAt (W r.val)) : ‖e x‖ = ‖x‖ := (harmonic_completion (p:=r.val)).choose_spec x
  let t := (mellinFiniteUnit (W r.val) y).val
  let u := PadicInt.mkUnits ((he t).trans hu)
  have hh : ‖e t - 1‖ ≤ (r.val:ℝ)^(-(rationalExponent D r.val:ℤ)) := by
    rw [← map_one e,← map_sub,he,zpow_neg,zpow_natCast]
    rwa [inv_pow] at hd
  have hm := (PadicInt.norm_le_pow_iff_mem_span_pow (u.val-1) (rationalExponent D r.val)).mp hh
  rw [← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,map_one,sub_eq_zero] at hm
  exact (harmonic_padic_conductor hD r.property _).mpr le_rfl u hm

theorem harmonic_idele_kernel (y : Aˣ)
    (ha : 0 < (mellinRealUnit j y).val)
    (hu : ∀ v, ‖(mellinFiniteUnit v y).val‖ = 1)
    (hd : ∀ r : B, ‖(mellinFiniteUnit (W r.val) y).val - 1‖ ≤
      ((r.val:ℝ)⁻¹)^(rationalExponent D r.val)) :
    harmonicIdele hD j y = 1 := by
  change (if 0 < (mellinRealUnit j y).val then (1:ℂ) else (D.sign:ℂ)) *
    (∏ r : B, harmonicInertia hD r y) * (∏ᶠ v, harmonicOutside hD v y) = 1
  rw [if_pos ha,prod_eq_one (fun r _ => harmonic_inertia_congr hD r y (hu _) (hd r)),
    finprod_eq_one_of_forall_eq_one (fun v => harmonic_outside_unit hD v y (hu v)),one_mul,one_mul]

theorem harmonic_idele_ray (y : Aˣ) (hy : adjointRayIdele (harmonicRay D) y) :
    harmonicIdeleClass hD j (y:mellinClass ℚ) = 1 := by
  apply Units.ext
  refine harmonic_idele_kernel hD j y (hy.1 j) (fun v => (hy.2 v).1) ?_
  intro r
  have h := (hy.2 (W r.val)).2
  have he := (harmonic_rat_place _ (Nat.prime_of_mem_primeFactors r.property)).2
  unfold harmonicRay at h
  unfold harmonicRatNorm at he h
  rw [he,if_pos r.property] at h
  exact h

theorem harmonic_idele_continuous : Continuous (harmonicIdeleClass hD j) := by
  apply (QuotientGroup.isQuotientMap_mk (ι).range).continuous_iff.mpr
  change Continuous (harmonicIdele hD j).toHomUnits
  apply continuous_of_continuousAt_one
  apply (continuousAt_const (y := (harmonicIdele hD j).toHomUnits 1)).congr_of_eventuallyEq
  have ha : ∀ᶠ y : Aˣ in 𝓝 1, 0 < (mellinRealUnit j y).val := by
    have hc : Continuous fun y : Aˣ => (mellinRealUnit j y).val :=
      ((continuous_apply j).comp upper_proj_continuous).comp Units.continuous_val
    exact hc.continuousAt.eventually (lt_mem_nhds (by simp [mellinRealUnit]))
  have hd : ∀ᶠ y : Aˣ in 𝓝 1, ∀ r : B, ‖(mellinFiniteUnit (W r.val) y).val - 1‖ ≤
      ((r.val:ℝ)⁻¹)^(rationalExponent D r.val) := by
    apply eventually_all.mpr
    intro r
    have hc : Continuous fun y : Aˣ => (mellinFiniteUnit (W r.val) y).val :=
      ((continuous_apply (W r.val).maximalIdeal).comp
        (RestrictedProduct.continuous_coe.comp continuous_snd)).comp Units.continuous_val
    have hp := (Nat.prime_of_mem_primeFactors r.property).pos
    exact ((hc.sub continuous_const).norm.continuousAt.eventually
      (gt_mem_nhds (by simp only [mellinFiniteUnit,map_one,Units.val_one,sub_self,norm_zero]
                       positivity))).mono (fun _ h => le_of_lt h)
  filter_upwards [ha,hd,(mixed_cylinder_open (F:=ℚ) ∅).mem_nhds (mixedCylinder _).one_mem] with y hy hd' hu
  rw [map_one]
  exact Units.ext (harmonic_idele_kernel hD j y hy (fun v => hu v (by simp)) hd')


include hD in
theorem harmonic_ray_level (N : ℕ) (hN : Squarefree N) (v : P)
    (hv : v ∉ harmonicRatSupport N D) : harmonicRay D v = 0 := by
  rw [harmonic_rat_support N D hN hD] at hv
  apply harmonic_ray_support
  intro h
  obtain ⟨r,hr,he⟩ := mem_image.mp h
  exact hv (mem_image.mpr ⟨r,mem_union_left _ hr,he⟩)

theorem harmonic_class_single (y : Aˣ) (v : P)
    (ha : 0 < (mellinRealUnit j y).val) (ho : ∀ w ≠ v, mellinFiniteUnit w y = 1) :
    (harmonicIdeleClass hD j (y:mellinClass ℚ)).val =
      (∏ r : B, harmonicInertia hD r y) * harmonicOutside hD v y := by
  have hc : Function.mulSupport (fun w => harmonicOutside hD w y) ⊆
      (↑({v} : Finset P) : Set P) := by
    intro w hw
    by_contra h
    apply hw
    apply harmonic_outside_unit
    rw [ho w (fun e => h (mem_singleton.mpr e)),Units.val_one,norm_one]
  change (if 0 < (mellinRealUnit j y).val then (1:ℂ) else (D.sign:ℂ)) *
    (∏ r : B, harmonicInertia hD r y) * (∏ᶠ w, harmonicOutside hD w y) = _
  rw [if_pos ha,one_mul,finprod_eq_prod_of_mulSupport_subset _ hc,prod_singleton]

theorem harmonic_class_unramified (y : Aˣ) (v : P) (hd : ¬ (harmonicRatNorm v:ℤ) ∣ D)
    (ha : 0 < (mellinRealUnit j y).val) (ho : ∀ w ≠ v, mellinFiniteUnit w y = 1) :
    (harmonicIdeleClass hD j (y:mellinClass ℚ)).val =
      harmonicRatUnram v (harmonic_rat_unit D hD v hd).unit (mellinFiniteUnit v y).val := by
  rw [harmonic_class_single hD j y v ha ho,prod_eq_one (fun r _ => ?_),one_mul]
  · rw [harmonicOutside,dif_pos hd]
    rfl
  have hn : W r.val ≠ v := by
    rintro rfl
    apply hd
    rw [(harmonic_rat_place _ (Nat.prime_of_mem_primeFactors r.property)).2]
    exact Int.natAbs_dvd_natAbs.mp (by simpa using Nat.dvd_of_mem_primeFactors r.property)
  rw [harmonic_inertia_apply,ho _ hn,Units.val_one,map_one,map_one]

theorem harmonic_class_ramified (y : Aˣ) (r : B)
    (ha : 0 < (mellinRealUnit j y).val) (ho : ∀ w ≠ W r.val, mellinFiniteUnit w y = 1) :
    letI : Fact r.val.Prime := ⟨Nat.prime_of_mem_primeFactors r.property⟩
    (harmonicIdeleClass hD j (y:mellinClass ℚ)).val =
      harmonicPadicChar hD r.property
        ((harmonic_completion (p:=r.val)).choose (mellinFiniteUnit (W r.val) y).val) := by
  have hd : (harmonicRatNorm (W r.val):ℤ) ∣ D := by
    rw [(harmonic_rat_place _ (Nat.prime_of_mem_primeFactors r.property)).2]
    exact Int.natAbs_dvd_natAbs.mp (by simpa using Nat.dvd_of_mem_primeFactors r.property)
  rw [harmonic_class_single hD j y _ ha ho,prod_eq_single_of_mem r (mem_univ _) ?_,
    harmonicOutside,dif_neg (not_not.mpr hd),MonoidHom.one_apply,mul_one]
  · rfl
  intro s _ hs
  have hn : W s.val ≠ W r.val := by
    intro he
    apply hs
    apply Subtype.ext
    have hh := congrArg harmonicRatNorm he
    rwa [(harmonic_rat_place _ (Nat.prime_of_mem_primeFactors s.property)).2,
      (harmonic_rat_place _ (Nat.prime_of_mem_primeFactors r.property)).2] at hh
  rw [harmonic_inertia_apply,ho _ hn,Units.val_one,map_one,map_one]

/-- The chosen comparison with the p-adic field is onto. -/
theorem harmonic_completion_bijective :
    Isometry (harmonic_completion (p:=p)).choose ∧
    Function.Bijective (harmonic_completion (p:=p)).choose := by
  let e := (harmonic_completion (p:=p)).choose
  have hi : Isometry e := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact (harmonic_completion (p:=p)).choose_spec _
  refine ⟨hi,hi.injective,?_⟩
  intro y
  have hd : DenseRange e := by
    apply Metric.denseRange_iff.mpr
    intro z ε hε
    obtain ⟨r,hr⟩ := Padic.rat_dense p z hε
    exact ⟨(r:K),by rwa [dist_eq_norm,map_ratCast]⟩
  have hc : IsClosed (Set.range e) := hi.isClosedEmbedding.isClosed_range
  have hy := hd y
  rw [hc.closure_eq] at hy
  exact hy

theorem harmonic_class_infinity (y : Aˣ) (h : ∀ v, mellinFiniteUnit v y = 1) :
    (harmonicIdeleClass hD j (y:mellinClass ℚ)).val =
      if 0 < (mellinRealUnit j y).val then 1 else (D.sign:ℂ) := by
  have ho (v : P) : harmonicOutside hD v y = 1 :=
    harmonic_outside_unit hD _ _ (by rw [h,Units.val_one,norm_one])
  have hr (r : B) : harmonicInertia hD r y = 1 := by
    rw [harmonic_inertia_apply,h,Units.val_one,map_one,map_one]
  change harmonicInfinitySign hD j y * (∏ r : B, harmonicInertia hD r y) *
    (∏ᶠ v, harmonicOutside hD v y) = _
  rw [prod_eq_one (fun r _ => hr r),finprod_eq_one_of_forall_eq_one ho,mul_one,mul_one]
  rfl

end QuadraticTwists.Hilbert.Hecke
