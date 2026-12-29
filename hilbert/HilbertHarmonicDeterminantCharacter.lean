import HilbertHarmonicSliceTotal
import HilbertAdjointHeckeComponents
import HilbertHarmonicShellRecurrence

/-! §29, lines 7013–7016. Pull a quadratic idèle class character back
to the entire adelic projective group via determinants. Recover the
same character on the idèle torus and on every single-place insertion.
The real components are retained when checking rational triviality. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter Topology
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
section Local
variable {K : Type} [Field K]

def harmonicUnitDet : (LocalMat K)ˣ →* Kˣ where
  toFun g := Units.mk0 _ (local_det_ne g)
  map_one' := Units.ext Matrix.det_one
  map_mul' g h := Units.ext (Matrix.det_mul g.val h.val)

def harmonicLocalDet (ψ : Kˣ →* ℂ) (sq : ∀ x, ψ x ^ 2 = 1) : LocalPGL K →* ℂ :=
  QuotientGroup.lift (localScalars K) (ψ.comp harmonicUnitDet) (by
    rintro g ⟨a,ha⟩
    have e : harmonicUnitDet g = a^2 := by
      apply Units.ext
      change g.val.det = _
      rw [ha,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin,Units.val_pow_eq_pow_val]
    change ψ (harmonicUnitDet g) = 1
    rw [e,map_pow,sq])

theorem harmonic_local_square (ψ : Kˣ →* ℂ) (sq : ∀ x, ψ x ^ 2 = 1)
    (g : LocalPGL K) : harmonicLocalDet ψ sq g ^ 2 = 1 := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective g
  exact sq (harmonicUnitDet a)

theorem harmonic_local_torus (ψ : Kˣ →* ℂ) (sq : ∀ x, ψ x ^ 2 = 1) (u : Kˣ) :
    harmonicLocalDet ψ sq (localClass (mellinUnit u)) = ψ u := by
  change ψ (harmonicUnitDet (mellinUnit u)) = ψ u
  apply congrArg ψ
  apply Units.ext
  change (!![u.val,0;0,1] : LocalMat K).det = _
  simp [Matrix.det_fin_two]

theorem harmonic_local_cont_det [TopologicalSpace K] [IsTopologicalRing K]
    (ψ : Kˣ →* ℂ) (sq : ∀ x, ψ x ^ 2 = 1) (hc : Continuous ψ) :
    Continuous (harmonicLocalDet ψ sq) := by
  apply (QuotientGroup.isQuotientMap_mk (localScalars K)).continuous_iff.mpr
  change Continuous (fun g : (LocalMat K)ˣ => ψ (harmonicUnitDet g))
  apply hc.comp
  apply Units.continuous_iff.mpr
  constructor
  · exact Units.continuous_val.matrix_det
  simp only [← map_inv]
  exact (Units.continuous_val.comp continuous_inv).matrix_det

def harmonicExtend (ψ : Kˣ →* ℂ) : K →*₀ ℂ where
  toFun z := if h : z = 0 then 0 else ψ (Units.mk0 z h)
  map_zero' := dif_pos rfl
  map_one' := by simp
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [dif_neg hx,dif_neg hy,dif_neg (mul_ne_zero hx hy)]
    rw [← map_mul]; exact congrArg ψ (Units.ext rfl)

theorem harmonic_extend_eval (ψ : Kˣ →* ℂ) (u : Kˣ) :
    harmonicExtend ψ u.val = ψ u := by
  simp [harmonicExtend,u.ne_zero]
end Local

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "A" => AdeleRing (𝓞 F) F

def harmonicInfinity : (V → ℝˣ) →* Aˣ where
  toFun y :=
    let z : A := (fun j => (archCoord j).symm (y j).val,1)
    let u : A := (fun j => (archCoord j).symm ((y j)⁻¹).val,1)
    have hz : z * u = 1 := by
      refine Prod.ext (funext fun j => ?_) (one_mul _)
      change (archCoord j).symm (y j).val * (archCoord j).symm ((y j)⁻¹).val = 1
      rw [← map_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,map_one]
    ⟨z,u,hz,by rw [mul_comm,hz]⟩
  map_one' := by
    apply Units.ext
    refine Prod.ext (funext fun j => ?_) rfl
    exact map_one (archCoord j).symm
  map_mul' a b := by
    apply Units.ext
    refine Prod.ext (funext fun j => ?_) (one_mul _).symm
    exact map_mul (archCoord j).symm (a j).val (b j).val

theorem harmonic_infinity_real (y : V → ℝˣ) (j : V) :
    mellinRealUnit j (harmonicInfinity y) = y j :=
  Units.ext ((archCoord j).apply_symm_apply _)

theorem harmonic_infinity_finite (y : V → ℝˣ) (w : P) :
    mellinFiniteUnit w (harmonicInfinity y) = 1 := rfl


section Restricted
omit [IsTotallyReal F]
variable (T : Finset (FinitePlace F))
    (ξ : ∀ w : (FinitePlace F), LocalPGL (fieldAt w) →* ℂ)
    (hu : ∀ w ∉ T, ∀ g ∈ unitAt w, ξ w g = 1)

include hu in
theorem harmonic_det_support (x : FinitePGL F) :
    (Function.mulSupport fun w => ξ w (x w)).Finite := by
  have hx : {w | x w ∉ unitAt w}.Finite := x.2
  refine (T.finite_toSet.union hx).subset ?_
  intro w hw
  by_cases h : w ∈ T
  · exact Or.inl h
  exact Or.inr fun e => hw (hu w h _ e)

include hu in
def harmonicFiniteDet : FinitePGL F →* ℂ where
  toFun x := ∏ᶠ w, ξ w (x w)
  map_one' := finprod_eq_one_of_forall_eq_one fun w => map_one _
  map_mul' x y := by
    change (∏ᶠ w, ξ w (x w * y w)) = _
    simp only [map_mul]
    exact finprod_mul_distrib (harmonic_det_support T ξ hu x) (harmonic_det_support T ξ hu y)

theorem harmonic_finite_cont (hc : ∀ w, Continuous (ξ w)) :
    Continuous (harmonicFiniteDet T ξ hu) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hx : {w | x w ∉ unitAt w}.Finite := x.2
  let S := T ∪ hx.toFinset
  have ho : IsOpen (restrictedWindow unitAt S) :=
    RestrictedProduct.isOpen_forall_imp_mem (p:=fun w => w ∉ S) integralPGL_open
  have hm : x ∈ restrictedWindow unitAt S := by
    intro w hw
    by_contra h
    exact hw (mem_union_right _ (hx.mem_toFinset.mpr h))
  apply (continuous_finset_prod S (fun w _ => (hc w).comp (restricted_eval unitAt w))).continuousAt.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hm] with y hy
  change (∏ᶠ w, ξ w (y w)) = ∏ w ∈ S, ξ w (y w)
  apply finprod_eq_prod_of_mulSupport_subset
  intro w hw
  by_contra h
  exact hw (hu w (fun e => h (mem_union_left _ e)) _ (hy w h))

theorem harmonic_finite_square (hs : ∀ w g, ξ w g ^ 2 = 1) (x : FinitePGL F) :
    harmonicFiniteDet T ξ hu x ^ 2 = 1 := by
  rw [← map_pow]
  apply finprod_eq_one_of_forall_eq_one
  intro w
  rw [sq]
  change ξ w (x w * x w) = 1
  rw [map_mul,← sq,hs]

theorem harmonic_finite_insert (w : P) (m : InvertibleAt w) :
    harmonicFiniteDet T ξ hu (harmonicInsert w m).1 = ξ w (localClass (detUnit m)) := by
  have hs : Function.mulSupport (fun j => ξ j ((harmonicInsert w m).1 j)) ⊆
      (↑({w} : Finset P) : Set P) := by
    intro j hj
    by_contra h
    have hn : j ≠ w := fun he => h (mem_singleton.mpr he)
    exact hj (by dsimp only; rw [harmonic_insert_other w m j hn,map_one])
  change (∏ᶠ j, ξ j ((harmonicInsert w m).1 j)) = _
  rw [finprod_eq_prod_of_mulSupport_subset _ hs,prod_singleton]
  apply congrArg (ξ w)
  exact Pi.mulSingle_eq_same (f:=fun j : P => LocalPGL (fieldAt j)) w (localClass (detUnit m))
end Restricted


omit [IsTotallyReal F] in
theorem harmonic_ray_cont (w : P) (m : ℕ) (ψ : (fieldAt w)ˣ →* ℂ)
    (h : ∀ u, adjointRayUnit w m u → ψ u = 1) : Continuous ψ := by
  apply continuous_of_continuousAt_one
  apply (continuousAt_const (y:=ψ 1)).congr_of_eventuallyEq
  have hq : 0 < (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  let r := ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹)^m
  have hr : 0 < r := pow_pos (inv_pos.mpr hq) _
  have H : ∀ᶠ u : (fieldAt w)ˣ in 𝓝 1, ‖u.val-1‖ < min 1 r :=
    ((Units.continuous_val.sub continuous_const).norm.continuousAt.eventually
      (gt_mem_nhds (by dsimp only; rw [Units.val_one,sub_self,norm_zero]; exact lt_min zero_lt_one hr)))
  filter_upwards [H] with u hu
  rw [map_one]
  apply h
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hu
  refine ⟨le_antisymm ?_ ?_,hb.le⟩
  · have he := IsUltrametricDist.norm_add_le_max (u.val-1) 1
    rw [sub_add_cancel,norm_one] at he
    exact he.trans (max_le ha.le le_rfl)
  have he := IsUltrametricDist.norm_add_le_max (-(u.val-1)) u.val
  rw [norm_neg,neg_sub,sub_add_cancel,norm_one] at he
  exact (le_max_iff.mp he).resolve_left (not_le.mpr ha)


def harmonicRealComponent (δ : Aˣ →* ℂ) (v : V) : ℝˣ →* ℂ :=
  (δ.comp harmonicInfinity).comp (MonoidHom.mulSingle (fun _ : V => ℝˣ) v)

theorem harmonic_real_cont (δ : Aˣ →* ℂ) (m : P → ℕ)
    (fc : ∀ y, adjointRayIdele m y → δ y = 1) (v : V) :
    Continuous (harmonicRealComponent δ v) := by
  apply continuous_of_continuousAt_one
  apply (continuousAt_const (y:=(harmonicRealComponent δ v) 1)).congr_of_eventuallyEq
  have H : ∀ᶠ t : ℝˣ in 𝓝 1, 0 < t.val :=
    Units.continuous_val.continuousAt.eventually (lt_mem_nhds zero_lt_one)
  filter_upwards [H] with t ht
  rw [map_one]
  apply fc
  constructor
  · intro j
    rw [harmonic_infinity_real,MonoidHom.mulSingle_apply]
    by_cases e : j = v
    · rw [e,Pi.mulSingle_eq_same]; exact ht
    rw [Pi.mulSingle_eq_of_ne e,Units.val_one]
    exact zero_lt_one
  intro w
  rw [harmonic_infinity_finite]
  exact adjoint_ray_one _ _

theorem harmonic_idele_factor (δ : Aˣ →* ℂ) (ν : ∀ w : P, (fieldAt w)ˣ →* ℂ)
    (hf : ∀ y : Aˣ, (∀ v, 0 < (mellinRealUnit v y).val) →
      δ y = ∏ᶠ w, ν w (mellinFiniteUnit w y)) (y : Aˣ) :
    δ y = (∏ᶠ w, ν w (mellinFiniteUnit w y)) *
      ∏ j, harmonicRealComponent δ j (mellinRealUnit j y) := by
  let u := fun j => mellinRealUnit j y
  let z := harmonicInfinity u
  have hz : ∀ v, 0 < (mellinRealUnit v (z⁻¹*y)).val := by
    intro v
    rw [adjoint_real_div,harmonic_infinity_real,show u v = _ from rfl,inv_mul_cancel,Units.val_one]
    exact zero_lt_one
  have he : ∀ w, mellinFiniteUnit w (z⁻¹*y) = mellinFiniteUnit w y := by
    intro w
    rw [adjoint_finite_div,harmonic_infinity_finite,inv_one,one_mul]
  have h := hf _ hz
  simp_rw [he] at h
  have hr : (∏ j, harmonicRealComponent δ j (u j)) = δ z := by
    change (∏ j, (δ.comp harmonicInfinity) (Pi.mulSingle j (u j))) = _
    rw [← map_prod,Finset.univ_prod_mulSingle]
    rfl
  change _ = _ * (∏ j, harmonicRealComponent δ j (u j))
  rw [← h,hr,← map_mul,mul_comm _ z,mul_inv_cancel_left]


def harmonicClassPull (χ : mellinClass F →* ℂˣ) : Aˣ →* ℂ :=
  (Units.coeHom ℂ).comp (χ.comp (QuotientGroup.mk'
    (Units.map (algebraMap F A).toMonoidHom).range))

theorem harmonic_det_components (χ : mellinClass F →* ℂˣ)
    (hs : ∀ x, χ x ^ 2 = 1) (T : Finset P) (n : P → ℕ) (hn : ∀ w ∉ T, n w = 0)
    (fc : ∀ y : Aˣ, adjointRayIdele n y → χ (y : mellinClass F) = 1) :
    let δ := harmonicClassPull χ
    ∃ ν : ∀ w : P, (fieldAt w)ˣ →* ℂ,
      (∀ w u, ν w u ^ 2 = 1) ∧ (∀ w, Continuous (ν w)) ∧
      (∀ w ∉ T, ∀ u : (fieldAt w)ˣ, ‖u.val‖ = 1 → ν w u = 1) ∧
      (∀ y : Aˣ, δ y = (∏ᶠ w, ν w (mellinFiniteUnit w y)) *
        ∏ v, harmonicRealComponent δ v (mellinRealUnit v y)) ∧
      ∀ (w : P) (y : Aˣ), (∀ v, 0 < (mellinRealUnit v y).val) →
        (∀ j : P, j ≠ w → mellinFiniteUnit j y = 1) →
        ν w (mellinFiniteUnit w y) = δ y := by
  intro δ
  obtain ⟨φ,prod,one,unit⟩ := adjoint_hecke_components χ T n hn fc
  let ν := fun w => (Units.coeHom ℂ).comp (φ w)
  have e (w : P) (u : (fieldAt w)ˣ) (y : Aˣ)
      (hy : ∀ v, 0 < (mellinRealUnit v y).val) (hu : mellinFiniteUnit w y = u)
      (ho : ∀ j : P, j ≠ w → mellinFiniteUnit j y = 1) :
      ν w u = (χ (y : mellinClass F)).val :=
    congrArg Units.val (one w u y hy hu ho)
  refine ⟨ν,?_,?_,?_,harmonic_idele_factor δ ν ?_,fun w y hy ho => e w _ y hy rfl ho⟩
  · intro w u
    obtain ⟨y,hy,hu,ho⟩ := adjoint_local_idele w u
    rw [e w u y (by simp [hy]) hu ho,← Units.val_pow_eq_pow_val,hs,Units.val_one]
  · intro w
    apply harmonic_ray_cont w (n w)
    intro u h
    obtain ⟨y,hy,hu,ho⟩ := adjoint_local_idele w u
    have hr : adjointRayIdele n y := by
      refine ⟨by simp [hy],?_⟩
      intro j
      by_cases hj : j = w
      · subst j; rwa [hu]
      rw [ho j hj]
      exact adjoint_ray_one _ _
    rw [e w u y hr.1 hu ho,fc y hr,Units.val_one]
  · intro w hw u h
    exact congrArg Units.val (unit w hw u h)
  intro y hy
  change (Units.coeHom ℂ) (χ (y : mellinClass F)) = _
  rw [prod y hy]
  exact MonoidHom.map_finprod_of_injective (Units.coeHom ℂ) (fun _ _ h => Units.ext h) _

omit [NumberField F] [IsTotallyReal F] in
theorem harmonic_det_map {K : Type} [Field K] (φ : F →+* K)
    (g : (LocalMat F)ˣ) (ψ : Kˣ →* ℂ) (hs : ∀ u, ψ u ^ 2 = 1) :
    harmonicLocalDet ψ hs (pglMap φ (localClass g)) =
    harmonicLocalDet ψ hs (pglMap φ (localClass (mellinUnit (harmonicUnitDet g)))) := by
  rw [pglMap_lift,pglMap_lift,mellinUnit_map,harmonic_local_torus]
  change ψ (harmonicUnitDet (mapUnits₂ φ g)) = _
  apply congrArg ψ
  apply Units.ext
  change (mapUnits₂ φ g).val.det = φ g.val.det
  rw [mapUnits₂_val,← RingHom.map_det]


/-- One continuous automorphic multiplier, with the finite characters
identified by the actual idèles supported at a single place. -/
theorem harmonic_determinant_character (χ : mellinClass F →* ℂˣ)
    (hs : ∀ x, χ x ^ 2 = 1) (T : Finset P) (n : P → ℕ) (hn : ∀ w ∉ T, n w = 0)
    (fc : ∀ y : Aˣ, adjointRayIdele n y → χ (y : mellinClass F) = 1) :
    ∃ (Ξ : TraceGroup F →* ℂ) (ψ : ∀ w : P, fieldAt w →*₀ ℂ),
      Continuous Ξ ∧ (∀ x, Ξ x ^ 2 = 1) ∧
      (∀ x ∈ (diagonalPGL F).range, Ξ x = 1) ∧
      (∀ y : Aˣ, Ξ (mellinRepresentative y) = (χ (y : mellinClass F)).val) ∧
      (∀ w m, Ξ (harmonicInsert w m) = ψ w m.val.det) ∧
      (∀ w z, z ≠ 0 → ψ w z ^ 2 = 1) ∧
      (∀ w ∉ T, ∀ z, ‖z‖ = 1 → ψ w z = 1) ∧
      ∀ (w : P) (y : Aˣ), (∀ v, 0 < (mellinRealUnit v y).val) →
        (∀ j : P, j ≠ w → mellinFiniteUnit j y = 1) →
        ψ w (mellinFiniteUnit w y).val = (χ (y : mellinClass F)).val := by
  let δ := harmonicClassPull χ
  obtain ⟨ν,hsν,hcν,hu,hf,he⟩ := harmonic_det_components χ hs T n hn fc
  let ξ := fun w => harmonicLocalDet (ν w) (hsν w)
  have hk : ∀ w ∉ T, ∀ g ∈ unitAt w, ξ w g = 1 := by
    rintro w hw _ ⟨a,ha,rfl⟩
    exact hu w hw (harmonicUnitDet a) ha.2
  let f := harmonicFiniteDet T ξ hk
  have hf' : Continuous f := harmonic_finite_cont T ξ hk
    (fun w => harmonic_local_cont_det (ν w) (hsν w) (hcν w))
  have sd (y) : δ y ^ 2 = 1 := by
    change (χ (y : mellinClass F)).val ^ 2 = 1
    rw [← Units.val_pow_eq_pow_val,hs,Units.val_one]
  have hp : ∀ y, adjointRayIdele n y → δ y = 1 :=
    fun y h => congrArg Units.val (fc y h)
  let η := harmonicRealComponent δ
  have hη (v : V) (x) : η v x ^ 2 = 1 := sd _
  let ι := fun v => harmonicLocalDet (η v) (hη v)
  have hι (v) : Continuous (ι v) :=
    harmonic_local_cont_det _ _ (harmonic_real_cont δ n hp v)
  let Ξ : TraceGroup F →* ℂ :=
    { toFun := fun x => f x.1 * ∏ v, ι v (x.2 v)
      map_one' := by simp
      map_mul' := by
        intro x y
        simp only [Prod.fst_mul,Prod.snd_mul,Pi.mul_apply,map_mul,prod_mul_distrib]
        ring }
  have ht (y : Aˣ) : Ξ (mellinRepresentative y) = δ y := by
    rw [show δ y = _ from hf y]
    change (∏ᶠ w, harmonicLocalDet (ν w) (hsν w)
        (localClass (mellinUnit (mellinFiniteUnit w y)))) *
      (∏ v, harmonicLocalDet (η v) (hη v)
        (localClass (mellinUnit (mellinRealUnit v y)))) = _
    simp only [harmonic_local_torus]
    rfl
  refine ⟨Ξ,fun w => harmonicExtend (ν w),?_,?_,?_,ht,?_,?_,?_,?_⟩
  · exact (hf'.comp continuous_fst).mul (continuous_finset_prod _ (fun v _ =>
      (hι v).comp ((continuous_apply v).comp continuous_snd)))
  · intro x
    change (f x.1 * ∏ v, ι v (x.2 v)) ^ 2 = 1
    rw [mul_pow,harmonic_finite_square T ξ hk (fun w => harmonic_local_square _ _),
      one_mul,← prod_pow]
    exact prod_eq_one (fun v _ => harmonic_local_square _ _ _)
  · rintro _ ⟨b,rfl⟩
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective b
    let u := harmonicUnitDet a
    let y := Units.map (algebraMap F A).toMonoidHom u
    have hy : (y : mellinClass F) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩
    have h : Ξ (mellinRepresentative y) = 1 := by
      rw [ht]
      change (χ (y : mellinClass F)).val = 1
      rw [hy,map_one,Units.val_one]
    rw [mellinRepresentative_rational] at h
    refine Eq.trans ?_ h
    change f (finiteDiagonal F (localClass a)) * (∏ v, ι v (realDiagonalPGL F (localClass a) v)) =
      f (finiteDiagonal F (localClass (mellinUnit u))) *
        (∏ v, ι v (realDiagonalPGL F (localClass (mellinUnit u)) v))
    apply congrArg₂ (· * ·)
    · exact finprod_congr fun w => harmonic_det_map (finiteEmbedding w) a (ν w) (hsν w)
    exact prod_congr rfl fun v _ => harmonic_det_map (realEmbedding v) a (η v) (hη v)
  · intro w m
    change f (harmonicInsert w m).1 * (∏ v, ι v 1) = _
    rw [harmonic_finite_insert T ξ hk]
    simp only [map_one,prod_const_one,mul_one]
    exact (harmonic_extend_eval (ν w) (harmonicUnitDet (detUnit m))).symm
  · intro w z hz
    exact (congrArg (fun t : ℂ => t^2) (harmonic_extend_eval (ν w) (Units.mk0 z hz))).trans
      (hsν w _)
  · intro w hw z hz
    let a := Units.mk0 z (norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero))
    exact (harmonic_extend_eval (ν w) a).trans (hu w hw a hz)
  intro w y hy ho
  exact (harmonic_extend_eval (ν w) _).trans (he w y hy ho)



omit [IsTotallyReal F] in
theorem harmonic_uniformizer_sign (w : P) (ψ : fieldAt w →*₀ ℂ)
    (hs : ∀ x ≠ 0, ψ x ^ 2 = 1) (hu : ∀ x, ‖x‖ = 1 → ψ x = 1) :
    ∃ ε : ℝ, |ε| = 1 ∧
      (∀ x, ‖x‖ = (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹ → ψ x = (ε:ℂ)) ∧
      ∀ r (m : InvertibleAt w), integralMatrix w m.val r → ψ m.val.det = (ε:ℂ)^r := by
  obtain ⟨p,hp⟩ := completion_generator w.maximalIdeal
  have h := prime_norm _ _ hp
  have hq : 0 < (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hp' : (p : fieldAt w) ≠ 0 := norm_pos_iff.mp (h.symm ▸ inv_pos.mpr hq)
  obtain ⟨ε,hε,hv⟩ : ∃ ε : ℝ, |ε| = 1 ∧ ψ (p:fieldAt w) = (ε:ℂ) := by
    rcases sq_eq_one_iff.mp (hs _ hp') with e|e
    · exact ⟨1,abs_one,by simpa using e⟩
    exact ⟨-1,by simp,by simpa using e⟩
  refine ⟨ε,hε,?_,?_⟩
  · intro x hx
    have e := hu (x/(p:fieldAt w)) (by rw [norm_div,h,hx,div_self (inv_pos.mpr hq).ne'])
    rw [map_div₀] at e
    exact ((div_eq_one_iff_eq ((map_ne_zero ψ).mpr hp')).mp e).trans hv
  intro r m hm
  rw [harmonic_shell_determinant w ψ hs hu _ h r m hm,hv]

theorem harmonic_signed_chebyshev (ε x : ℝ) (he : |ε| = 1) (r : ℕ) :
    Typical.U r (ε*x) = ε^r * Typical.U r x := by
  have h : ε^2 = 1 := by rw [← sq_abs,he,one_pow]
  induction r using Nat.twoStepInduction with
  | zero => simp [Typical.U]
  | one => simp [Typical.U]
  | more n ih ih' =>
    conv_rhs => rhs; rw [Typical.U]
    rw [Typical.U,ih,ih',pow_add ε n 2,h,pow_succ ε n]
    linear_combination ε^n * x * Typical.U (n+1) x * h

section Quotient
open MeasureTheory
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable trace_product_haar trace_product_right
  localMeas localBorel localProper hHaar
variable [Countable F]
    (μ : Measure (FinitePGL F)) (ν : InfinitePlace F → Measure RealPGL)
    [μ.IsHaarMeasure] [∀ j, (ν j).IsHaarMeasure]
local notation "Ω" => traceVolume μ ν
local notation "H" => Lp ℂ 2 Ω
local notation "R" => traceRight μ ν

omit [IsTotallyReal F] [Countable F] in
def harmonicLocalInsert (w : P) {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
    (g : L.D.G) : TraceGroup F :=
  (⟨Pi.mulSingle (f:=fun j : P => LocalPGL (fieldAt j)) w ((originalEquiv w L).symm g),by
    filter_upwards [eventually_cofinite_ne w] with j hj
    rw [Pi.mulSingle_eq_of_ne hj]
    exact (integralPGL (fieldAt j)).one_mem⟩,1)

omit [IsTotallyReal F] [Countable F] in
theorem harmonic_local_insert (w : P) {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
    (m : InvertibleAt w) :
    harmonicLocalInsert w L (L.H.e (projAt w m)) = harmonicInsert w m := by
  have e : (originalEquiv w L).symm (L.H.e (projAt w m)) = pglAtHomeo w (projAt w m) := by
    apply (originalEquiv w L).injective
    rw [ContinuousMulEquiv.apply_symm_apply]
    change _ = L.H.e ((pglAtHomeo w).symm (pglAtHomeo w (projAt w m)))
    rw [Homeomorph.symm_apply_apply]
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  exact congrArg (Pi.mulSingle (f:=fun j : P => LocalPGL (fieldAt j)) w) e


/-- The same involution works at every auxiliary place. Its action
on any locally equivariant spherical slice has the full signed
Chebyshev sequence; no target representation is required here. -/
theorem harmonic_idelic_shell_twist (χ : mellinClass F →* ℂˣ)
    (hs : ∀ x, χ x ^ 2 = 1) (T : Finset P) (n : P → ℕ) (hn : ∀ w ∉ T, n w = 0)
    (fc : ∀ y : Aˣ, adjointRayIdele n y → χ (y : mellinClass F) = 1) :
    ∃ (f : TraceQuotient F → ℂ) (U : H ≃ₗᵢ[ℂ] H) (ε : P → ℝ),
      Continuous f ∧ Function.Involutive U ∧ (∀ z, ∀ᵐ y ∂Ω, U z y = f y * z y) ∧
      (∀ y : Aˣ, f (leftProjection (diagonalPGL F).range (mellinRepresentative y)) =
        (χ (y : mellinClass F)).val) ∧
      (∀ w, |ε w| = 1) ∧
      (∀ w ∉ T, ∀ y : Aˣ, (∀ v, 0 < (mellinRealUnit v y).val) →
        (∀ j : P, j ≠ w → mellinFiniteUnit j y = 1) →
        ‖(mellinFiniteUnit w y).val‖ = (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹ →
        (χ (y : mellinClass F)).val = (ε w:ℂ)) ∧
      ∀ w ∉ T, ∀ {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d) (D : MixedFamily w L),
        L.D.μ (D.family.levels 0) = 1 → BallConductor (F:=F) w τ d →
        ∀ (σ : L.D.Ω) (B : L.D.X σ →ₗᵢ[ℂ] H),
          (∀ m z, B (L.D.ρ σ (L.H.e (projAt w m)) z) = R (harmonicInsert w m) (B z)) →
          ∀ u ∈ invariantSpace L.D (D.family.levels 0) σ, ∀ r,
          (∫ g, harmonicShell w L r g • R (harmonicLocalInsert w L g) (U (B u)) ∂L.D.μ) =
            (Typical.U r (ε w * harmonicEigen w L D σ):ℂ) • U (B u) := by
  obtain ⟨Ξ,ψ,hc,sqΞ,hd,ht,hi,hsψ,hu,he⟩ :=
    harmonic_determinant_character χ hs T n hn fc
  obtain ⟨f,U,hf,hl,hU,hm,tr,_⟩ := harmonic_automorphic_twist (diagonalPGL F).range
    (μ.prod (Measure.pi ν)) Ξ hc sqΞ hd
  choose ε hε hv hpow using (show ∀ w : P, ∃ e : ℝ, |e| = 1 ∧
      (w ∉ T → ∀ x, ‖x‖ = (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹ → ψ w x = (e:ℂ)) ∧
      (w ∉ T → ∀ r (m : InvertibleAt w), integralMatrix w m.val r → ψ w m.val.det = (e:ℂ)^r) by
    intro w
    by_cases hw : w ∈ T
    · exact ⟨1,abs_one,fun h => (h hw).elim,fun h => (h hw).elim⟩
    obtain ⟨e,h,h',h''⟩ := harmonic_uniformizer_sign w (ψ w) (hsψ w) (hu w hw)
    exact ⟨e,h,fun _ => h',fun _ => h''⟩)
  refine ⟨f,U,ε,hf,hU,hm,fun y => (hl _).trans (ht y),hε,?_,?_⟩
  · intro w hw y hy ho h
    exact (he w y hy ho).symm.trans (hv w hw _ h)
  intro w hw τ d L D mass hc₀ σ B hb u hu₀ r
  let C := U.toLinearIsometry.comp B
  have hact (m : InvertibleAt w) : R (harmonicInsert w m) (U (B u)) =
      ψ w m.val.det • C (L.D.ρ σ (L.H.e (projAt w m)) u) := by
    change _ = _ • U (B _)
    rw [hb,← hi]
    exact tr _ _
  rw [harmonic_signed_chebyshev _ _ (hε w),Complex.ofReal_mul,Complex.ofReal_pow,
    MulAction.mul_smul]
  change _ = _ • ( _ • C u)
  rw [← map_smul,← harmonic_kl_action w L D mass hc₀ r σ u hu₀,
    ← C.integral_comp_comm,← integral_smul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun g => ?_
  dsimp only
  rw [map_smul]
  by_cases hz : harmonicShell w L r g = 0
  · rw [hz,zero_smul,zero_smul,smul_zero]
  let y := (pglAtHomeo w).symm ((originalEquiv w L).symm g)
  have hy : y ∈ sphericalSet w r := by
    by_contra h
    exact hz (Set.indicator_of_not_mem h (fun _ => (shellWeight w r : ℂ)))
  have hg : L.H.e y = g := (originalEquiv w L).apply_symm_apply g
  obtain ⟨m,hM,hM'⟩ := hy
  have eg := (congrArg L.H.e hM').trans hg
  rw [← eg,harmonic_local_insert]
  have h := hact m
  rw [hpow w hw r m hM] at h
  exact (congrArg (fun z => harmonicShell w L r (L.H.e (projAt w m)) • z) h).trans
    (smul_comm _ _ _)

end Quotient

end QuadraticTwists.Hilbert.Hecke
