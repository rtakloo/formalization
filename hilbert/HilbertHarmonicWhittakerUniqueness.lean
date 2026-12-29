import HilbertHarmonicSingleNorm

/-! §29, lines 6722–6739. Independence of the Michel–Venkatesh norm
product under changes of the local Whittaker factors. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel


attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace F
local notation "m₀" => finitePGLHaar F

theorem harmonic_tensor_cross {I : Type} {X : I → Type}
    (s : Finset I) (f g : ∀ i, X i → ℂ) (x : ∀ i, X i) (a b : ℂ)
    (nz : (∏ i ∈ s, f i (x i)) * a ≠ 0)
    (same : (∏ i ∈ s, f i (x i)) * a = (∏ i ∈ s, g i (x i)) * b)
    (i : I) (hi : i ∈ s)
    (vary : ∀ u : X i, (∏ j ∈ s, f j (Function.update x i u j)) * a =
      (∏ j ∈ s, g j (Function.update x i u j)) * b) :
    ∀ u, f i u * g i (x i) = g i u * f i (x i) := by
  intro u
  have split (h : ∀ j, X j → ℂ) :
      (∏ j ∈ s, h j (Function.update x i u j)) * h i (x i) =
        (∏ j ∈ s, h j (x j)) * h i u := by
    have he : (∏ j ∈ s.erase i, h j (Function.update x i u j)) =
        ∏ j ∈ s.erase i, h j (x j) :=
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [← mul_prod_erase _ _ hi,← mul_prod_erase s (fun j => h j (x j)) hi,
      he,Function.update_self]
    ring
  apply mul_left_cancel₀ nz
  calc
    _ = ((∏ j ∈ s, f j (Function.update x i u j)) * a) * f i (x i) * g i (x i) := by
      linear_combination -a * g i (x i) * split f
    _ = _ := by
      rw [vary,same]
      linear_combination b * f i (x i) * split g

omit [Countable F] [IsTotallyReal F] in
theorem harmonic_table_unit (w : P) (W : LocalPGL (fieldAt w) → ℂ) (a : ℂˣ)
    (table : MixedSphericalTable w W a) (k : LocalPGL (fieldAt w)) (hk : k ∈ unitAt w) :
    W k = 1 := by
  obtain ⟨right,X,H,J,h,T,_,_,vals⟩ := table
  obtain ⟨y,hy,u,hu⟩ := vals 0
  rw [← one_mul k,right _ _ hk]
  have h1 : (1 : (fieldAt w)ˣ) ∈ ttLayer Valued.v 0 := by simp [ttLayer,ttVal]
  have he := mixed_shift_same w W right 0 1 y h1 hy
  rw [hu,T.values,Nat.cast_zero,sub_zero,T.zero] at he
  change W (localClass (mellinUnit (1 : (fieldAt w)ˣ))) = 1 at he
  simpa only [mixed_mellin_one,map_one] using he

theorem harmonic_ratio_cross {X Y : Type} [MeasurableSpace Y] (μ : Measure Y)
    (d : Y → X) (f g : X → ℂ) (z : X) (a : ℂ)
    (cross : ∀ x, f x * g z = g x * f z) :
    ((↑(∫ y, ‖f (d y)‖^2 ∂μ) : ℂ) / a) * (↑‖g z‖:ℂ)^2 =
    ((↑(∫ y, ‖g (d y)‖^2 ∂μ) : ℂ) / a) * (↑‖f z‖:ℂ)^2 := by
  have h : (∫ y, ‖f (d y)‖^2 ∂μ) * ‖g z‖^2 = (∫ y, ‖g (d y)‖^2 ∂μ) * ‖f z‖^2 := by
    rw [← integral_mul_const,← integral_mul_const]
    simp only [← mul_pow,← norm_mul,cross]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← Complex.ofReal_pow,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,h]


omit [Countable F] [IsTotallyReal F] in
theorem harmonic_finite_whittaker (T : Finset P) (W : ∀ w : P, LocalPGL (fieldAt w) → ℂ)
    (α : P → ℂˣ) (tab : ∀ w ∉ T, MixedSphericalTable w (W w) (α w))
    (x : FinitePGL F) (hx : ∀ w ∉ T, x w ∈ unitAt w) :
    (∏ᶠ w, W w (x w)) = ∏ w ∈ T, W w (x w) := by
  apply finprod_eq_prod_of_mulSupport_subset
  intro w hw
  by_contra h
  exact hw (harmonic_table_unit w _ _ (tab w h) _ (hx w h))

omit [Countable F] [IsTotallyReal F] in
theorem harmonic_whittaker_product (T : Finset P)
    (W U : ∀ w : P, LocalPGL (fieldAt w) → ℂ)
    (Y Z : InfinitePlace F → RealPGL → ℂ)
    (α : P → ℂˣ) (tw : ∀ w ∉ T, MixedSphericalTable w (W w) (α w))
    (tu : ∀ w ∉ T, MixedSphericalTable w (U w) (α w))
    (x : FinitePGL F) (hx : ∀ w ∉ T, x w ∈ unitAt w) (y : InfinitePlace F → RealPGL)
    (nz : (∏ᶠ w, W w (x w)) * (∏ v, Y v (y v)) ≠ 0)
    (same : ∀ (r : FinitePGL F) (s : InfinitePlace F → RealPGL),
      (∏ᶠ w, W w (r w)) * (∏ v, Y v (s v)) = (∏ᶠ w, U w (r w)) * ∏ v, Z v (s v))
    (ν : ∀ w : P, Measure (fieldAt w)ˣ) (A : P → ℂ) (B : InfinitePlace F → ℂ) :
    (∏ v, (↑(∫ a : ℝˣ, ‖Y v (mellinDiag a.val a.ne_zero)‖^2 ∂mixedRealUnitsMeasure) : ℂ) / B v) *
      (∏ w ∈ T, adjointSelectedRatio w (W w) (A w) (ν w)) =
    (∏ v, (↑(∫ a : ℝˣ, ‖Z v (mellinDiag a.val a.ne_zero)‖^2 ∂mixedRealUnitsMeasure) : ℂ) / B v) *
      (∏ w ∈ T, adjointSelectedRatio w (U w) (A w) (ν w)) := by
  have eq (r : FinitePGL F) (hr : ∀ w ∉ T, r w ∈ unitAt w) (s : InfinitePlace F → RealPGL) :=
    (show (∏ w ∈ T, W w (r w)) * (∏ v, Y v (s v)) =
      (∏ w ∈ T, U w (r w)) * ∏ v, Z v (s v) by
      rw [← harmonic_finite_whittaker T W α tw r hr,← harmonic_finite_whittaker T U α tu r hr,same])
  rw [harmonic_finite_whittaker T W α tw x hx] at nz
  have fin (w : P) (hw : w ∈ T) : ∀ g, W w g * U w (x w) = U w g * W w (x w) := by
    refine harmonic_tensor_cross T W U (fun j => x j) _ _ nz (eq x hx y) w hw ?_
    intro g
    let r := Function.update (fun j => x j) w g
    have hr (j) (hj : j ∉ T) : r j ∈ unitAt j := by
      rw [show r j = x j from Function.update_of_ne (fun h : j = w => hj (h.symm ▸ hw)) _ _]
      exact hx j hj
    have he : ∀ᶠ j in cofinite, r j ∈ unitAt j := by
      filter_upwards [T.finite_toSet.compl_mem_cofinite] with j hj
      exact hr j hj
    exact eq ⟨r,he⟩ hr y
  have arch (v : InfinitePlace F) : ∀ g, Y v g * Z v (y v) = Z v g * Y v (y v) := by
    refine harmonic_tensor_cross univ Y Z y (∏ w ∈ T, W w (x w)) (∏ w ∈ T, U w (x w))
      (by rwa [mul_comm]) (by rw [mul_comm,eq x hx,mul_comm]) v (mem_univ _) ?_
    intro g
    rw [mul_comm,eq x hx,mul_comm]
  have n : (↑‖(∏ w ∈ T, W w (x w)) * ∏ v, Y v (y v)‖:ℂ)^2 ≠ 0 := by
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr nz))
  apply mul_right_cancel₀ n
  conv_lhs => rhs; rw [eq x hx]
  simp only [norm_mul,norm_prod,Complex.ofReal_mul,Complex.ofReal_prod,mul_pow,← prod_pow]
  have swap (a b c d : ℂ) : a*b*(c*d) = (a*d)*(b*c) := by ring
  conv_lhs => rw [swap]
  conv_rhs => rw [swap]
  apply congrArg₂ (· * ·)
  · rw [← prod_mul_distrib,← prod_mul_distrib]
    exact prod_congr rfl fun v _ => harmonic_ratio_cross mixedRealUnitsMeasure
      (fun a => mellinDiag a.val a.ne_zero) (Y v) (Z v) (y v) (B v) (arch v)
  rw [← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun w hw => harmonic_ratio_cross (ν w)
    (fun a => shiftAt w a.val a.ne_zero) (W w) (U w) (x w)
    ((adjointZetaOne w:ℂ)*A w/(adjointZetaTwo w:ℂ)) (fin w hw)

section Norm
local notation "V" => InfinitePlace F
local notation "Γ" => MonoidHom.range (diagonalPGL F)
local notation "ψ" => mixedDomainChar (F:=F) mixedTraceChar
variable (E : Finset (FinitePlace F))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
  (ξ : Measure (AdeleRing (𝓞 F) F)) (s : Set (AdeleRing (𝓞 F) F))
  (H : ℕ → InfinitePlace F → ℕ) (α : ℕ → ι → FinitePlace F → ℂˣ)
  (η₁ : Measure (TraceGroup F))
  (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
  (k : ℕ) (i : ι) (pol : FinitePlace F → ℂ → ℂ)
local notation "η₀" => Measure.prod (finitePGLHaar F) (Measure.pi η)
local notation "C₀" => idealClassResidue F
variable (R : ℂ → ℂ) (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [η₁.IsHaarMeasure]

theorem harmonic_genuine_single [∀ w, (ν w).IsHaarMeasure]
    (hn : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (unit : ∀ w ∉ E, ‖(α k i w : ℂ)‖ = 1)
    (Λ : ℂ) (mr : MeromorphicAt R 1) (pr : mr.order = ((-1:ℤ) : WithTop ℤ))
    (quot : harmonicRankinQuotient R (harmonicCompletedGerm F) 1 = Λ)
    (genuine : (TraceQuotient F → ℂ) → (∀ w : P, LocalPGL (fieldAt w) → ℂ) →
      (V → RealPGL → ℂ) → Prop)
    (expand : ∀ (φ : TraceQuotient F → ℂ) (W : ∀ w : P, LocalPGL (fieldAt w) → ℂ)
      (Y : V → RealPGL → ℂ),
      Continuous φ → (∃ g : Q i, ⇑g.val =ᵐ[traceVolume (finitePGLHaar F) η] φ) →
      (∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₁) ≠ 0 →
      (∀ᶠ w in cofinite, MixedSphericalTable w (W w) (α k i w)) →
      (∀ z : TraceGroup F,
        (∫ x in s, conj (ψ x) * φ (leftProjection Γ (axisUnipotent x * z)) ∂ξ) =
          (∏ᶠ w, W w (z.1 w)) * ∏ v, Y v (z.2 v)) →
      ∃ U Z, genuine φ U Z ∧ (∀ᶠ w in cofinite, MixedSphericalTable w (U w) (α k i w)) ∧
        (∀ z : TraceGroup F,
          (∫ x in s, conj (ψ x) * φ (leftProjection Γ (axisUnipotent x * z)) ∂ξ) =
            (∏ᶠ w, U w (z.1 w)) * ∏ v, Z v (z.2 v)) ∧
        ∃ z : TraceGroup F, (∏ᶠ w, U w (z.1 w)) * (∏ v, Z v (z.2 v)) ≠ 0)
    (norm : ∀ φ U Z, genuine φ U Z →
      (↑(∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₁) : ℂ) =
        2 * ↑(adjointCompleteTwo F) * Λ *
        (∏ v, (↑(∫ y : ℝˣ, ‖Z v (mellinDiag y.val y.ne_zero)‖^2 ∂mixedRealUnitsMeasure) : ℂ) /
          ((Complex.Gammaℝ 1 / Complex.Gammaℝ 2) *
          (Complex.Gammaℝ 2 * Complex.Gammaℂ (↑(2*H k v : ℕ))))) *
        (∏' w, adjointSelectedRatio w (U w) (harmonicMVFactor E α k i pol w) (ν w)) /
        (C₀ : ℂ)) :
    harmonicSingleMV E η ξ s H α η₁ Q k i pol R ν := by
  intro φ W Y cont rep nz tail fac T
  have haar := adjoint_haar_domain η₀ η₁ (leftDomain Γ) (fun z => φ (leftProjection Γ z))
  have hs : (Measure.haarScalarFactor η₁ η₀ : ℝ) ≠ 0 := by
    exact_mod_cast (Measure.haarScalarFactor_pos_of_isHaarMeasure η₁ η₀).ne'
  obtain ⟨U,Z,hg,tu,gu,z,hz⟩ := expand φ W Y cont rep
    (haar.trans_ne (mul_ne_zero hs nz)) tail fac
  have hx : {w | z.1 w ∉ unitAt w}.Finite := z.1.2
  let J := (T ∪ (Filter.eventually_cofinite.mp tu).toFinset) ∪ hx.toFinset
  have sub : T ⊆ J := subset_trans subset_union_left subset_union_left
  have ht (w) (hw : w ∉ T) : MixedSphericalTable w (W w) (α k i w) :=
    Classical.byContradiction (fun h => hw (mem_union_right _ ((Filter.eventually_cofinite.mp tail).mem_toFinset.mpr h)))
  have hu (w) (hw : w ∉ J) : MixedSphericalTable w (U w) (α k i w) :=
    Classical.byContradiction (fun h => hw (mem_union_left _ (mem_union_right _
      ((Filter.eventually_cofinite.mp tu).mem_toFinset.mpr h))))
  have hw := fun w (h : w ∉ J) => ht w (mt (@sub w) h)
  have he := harmonic_whittaker_product J U W Z Y (α k i) hu hw z.1
    (fun w h => Classical.byContradiction fun e => h (mem_union_right _ (hx.mem_toFinset.mpr e)))
    z.2 hz (fun r a => (gu (r,a)).symm.trans (fac (r,a))) ν (harmonicMVFactor E α k i pol)
    (fun v => (Complex.Gammaℝ 1 / Complex.Gammaℝ 2) *
      (Complex.Gammaℝ 2 * Complex.Gammaℂ (↑(2*H k v : ℕ))))
  have inc : E ⊆ J := subset_trans subset_union_left sub
  have pw := harmonic_spherical_product E α k i pol ν hn unit W
  rw [(pw J inc hw).unique (pw T subset_union_left ht)] at he
  have law := norm φ U Z hg
  rw [haar,Complex.ofReal_mul,(harmonic_spherical_product E α k i pol ν hn unit U J inc hu).tprod_eq,
    mul_assoc _ (∏ v, _) (∏ w ∈ J, _),he] at law
  obtain ⟨mz,pz,zeta⟩ := harmonic_completed_germ F
  have eq := harmonic_pole_ratio (harmonicCompletedGerm F) R mr pr mz pz
  rw [quot,show harmonicPoleValue (harmonicCompletedGerm F) = (C₀ : ℂ) from
    harmonic_zeta_normalization _ mz pz zeta] at eq
  rw [← eq] at law
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs)
  rw [law]
  have hn₀ : (C₀ : ℂ) ≠ 0 := by exact_mod_cast (ideal_class_count_normalized F).2.2.1.ne'
  have hs₀ := Complex.ofReal_ne_zero.mpr hs
  have reduce (a b c d h r : ℂ) (hh : h ≠ 0) (hr : r ≠ 0) :
      a * (b / r) * (c * d) / r = h * (a * b * c * d / (h * r^2)) := by
    field_simp
    ring
  exact reduce _ _ _ _ _ _ hs₀ hn₀
end Norm

end QuadraticTwists.Hilbert.Hecke

