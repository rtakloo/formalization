import HilbertHarmonicLevelClear
import HilbertHarmonicIntegralLevel
import HilbertHarmonicUpperSlash
import HilbertHarmonicArchRealization
import HilbertKOneImage

/-! §24, v1 lines 5477–5485. Descent on the positive real component
at rational level. Every class has a representative there by density
and openness. The arithmetic stabilizer is supplied separately. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Set
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  finitePGLHaar_isHaar
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

section
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

/-- Work directly with the original finite projective group, without
choosing a trace-place realization of its local factors. -/
theorem harmonic_descent_mul (r : ℕ) {x y : LocalPGL (fieldAt w)}
    (hx : x ∈ kOneImage w r) (hy : y ∈ kOneImage w r) :
    x * y ∈ kOneImage w r := by
  rw [kOneImage_eq] at hx hy ⊢
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  change levelRep w r a at ha
  change levelRep w r b at hb
  have hq : 1 < q := by exact_mod_cast one_lt_absNorm w.maximalIdeal
  have hr : (q^r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hq.le)
  refine ⟨⟨a.val*b.val,by rw [Matrix.det_mul]; exact mul_ne_zero a.prop b.prop⟩,?_,pglAt_mul w a b⟩
  obtain ⟨hd,h₁,h₂,h₃,h₄⟩ := ha
  obtain ⟨hd',h₅,h₆,h₇,h₈⟩ := hb
  simp only [Set.mem_setOf_eq,levelRep,Matrix.det_mul,norm_mul,hd,hd',one_mul,
    Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨trivial,?_,?_,?_,?_⟩ <;> apply (IsUltrametricDist.norm_add_le_max _ _).trans <;>
    rw [norm_mul,norm_mul] <;> apply max_le
  · exact mul_le_one₀ h₁ (norm_nonneg _) h₅
  · exact mul_le_one₀ h₂ (norm_nonneg _) (h₇.trans hr)
  · exact mul_le_one₀ h₁ (norm_nonneg _) h₆
  · exact mul_le_one₀ h₂ (norm_nonneg _) h₈
  · exact (mul_le_of_le_one_right (norm_nonneg _) h₅).trans h₃
  · exact (mul_le_of_le_one_left (norm_nonneg _) h₄).trans h₇
  · exact mul_le_one₀ (h₃.trans hr) (norm_nonneg _) h₆
  · exact mul_le_one₀ h₄ (norm_nonneg _) h₈

theorem harmonic_descent_inv (r : ℕ) {x : LocalPGL (fieldAt w)}
    (hx : x ∈ kOneImage w r) : x⁻¹ ∈ kOneImage w r := by
  rw [kOneImage_eq] at hx ⊢
  obtain ⟨a,ha,rfl⟩ := hx
  change levelRep w r a at ha
  have hd : a.val.adjugate.det = a.val.det := by simp [Matrix.det_adjugate]
  let b : InvertibleAt w := ⟨a.val.adjugate,hd.symm ▸ a.prop⟩
  refine ⟨b,?_,?_⟩
  · change levelRep w r b
    obtain ⟨h,h₁,h₂,h₃,h₄⟩ := ha
    refine ⟨hd ▸ h,?_⟩
    simpa [b,Matrix.adjugate_fin_two] using And.intro h₄ (And.intro h₂ (And.intro h₃ h₁))
  · change localClass (detUnit b) = (localClass (detUnit a))⁻¹
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul]
    apply (QuotientGroup.eq_one_iff (N:=localScalars _) _).mpr
    refine ⟨Units.mk0 a.val.det a.prop,?_⟩
    rw [Units.val_mul,detUnit_val,detUnit_val]
    exact Matrix.mul_adjugate a.val

def harmonicDescentLevel (B : Ideal (𝓞 F)) : Subgroup (FinitePGL F) where
  carrier := KLLevelSet B
  one_mem' := harmonic_kl_one B
  mul_mem' := by
    intro a b ha hb v
    exact harmonic_descent_mul v _ (ha v) (hb v)
  inv_mem' := by
    intro a ha v
    exact harmonic_descent_inv v _ (ha v)

end

def harmonicPositiveReal : Subgroup RealPGL where
  carrier := {g | ∃ a : RealMatˣ, 0 < a.val.det ∧ realClass a = g}
  one_mem' := ⟨1,by simp,map_one _⟩
  mul_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    refine ⟨a*b,?_,map_mul _ _ _⟩
    rw [Units.val_mul,Matrix.det_mul]
    exact mul_pos ha hb
  inv_mem' := by
    rintro _ ⟨a,ha,rfl⟩
    refine ⟨a⁻¹,?_,map_inv _ _⟩
    apply (mul_pos_iff_of_pos_left ha).mp
    rw [← Matrix.det_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.det_one]
    exact zero_lt_one

theorem harmonic_positive_open : IsOpen (harmonicPositiveReal : Set RealPGL) := by
  have hv : Continuous (fun g : RealMatˣ => g.val) := Units.continuous_val
  have ho : IsOpenMap realClass := QuotientGroup.isOpenMap_coe
  exact ho {a : RealMatˣ | 0 < a.val.det} (isOpen_lt continuous_const hv.matrix_det)

theorem harmonic_positive_rotation (θ : ℝ) : realClass (klRotation θ) ∈ harmonicPositiveReal := by
  refine ⟨klRotation θ,?_,rfl⟩
  change 0 < (klRotationMat θ).det
  rw [klRotation_det]
  exact zero_lt_one

theorem harmonic_positive_affine (s : ℂ) : (harmonicAffine s)⁻¹ ∈ harmonicPositiveReal := by
  apply harmonicPositiveReal.inv_mem
  unfold harmonicAffine
  split
  · refine ⟨_,?_,rfl⟩
    change 0 < (harmonicAffineMat s).det
    rwa [harmonic_affine_det]
  · exact harmonicPositiveReal.one_mem

local notation "G" => TraceGroup ℚ
local notation "Q" => TraceQuotient ℚ
local notation "Γ₀" => MonoidHom.range (diagonalPGL ℚ)
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))
local notation "j₀" => Rat.infinitePlace

def harmonicLevelChart (B : Ideal (𝓞 ℚ)) : Subgroup G where
  carrier := {x | x.1 ∈ KLLevelSet B ∧ x.2 j₀ ∈ harmonicPositiveReal}
  one_mem' := ⟨harmonic_kl_one B,harmonicPositiveReal.one_mem⟩
  mul_mem' := by
    intro x y hx hy
    exact ⟨(harmonicDescentLevel B).mul_mem hx.1 hy.1,harmonicPositiveReal.mul_mem hx.2 hy.2⟩
  inv_mem' := by
    intro x hx
    exact ⟨(harmonicDescentLevel B).inv_mem hx.1,harmonicPositiveReal.inv_mem hx.2⟩

theorem harmonic_level_chart_open (B : Ideal (𝓞 ℚ)) (hn : B ≠ 0) :
    IsOpen (harmonicLevelChart B : Set G) :=
  ((harmonic_global_level B hn).1.preimage (continuous_fst (Y := InfinitePlace ℚ → RealPGL))).inter
    (harmonic_positive_open.preimage ((continuous_apply j₀).comp continuous_snd))

/-- The quotient image of every right coset of the open subgroup meets
the dense component. Translating back gives coverage by the subgroup itself. -/
theorem harmonic_level_cover (B : Ideal (𝓞 ℚ)) (hn : B ≠ 0) (y : Q) :
    ∃ x ∈ harmonicLevelChart B, q x = y := by
  obtain ⟨x,rfl⟩ := leftProjection_surj Γ₀ y
  let H := harmonicLevelChart B
  let U := q '' ((fun g : G => x⁻¹*g) ⁻¹' (H : Set G))
  have op : IsOpen U := leftProjection_open Γ₀ _
    ((harmonic_level_chart_open B hn).preimage (continuous_const.mul continuous_id))
  have hx : q x ∈ U := ⟨x,show x⁻¹*x ∈ H by rw [inv_mul_cancel]; exact H.one_mem,rfl⟩
  obtain ⟨_,⟨g,hg,rfl⟩,z,_,j,θ,a,ha,he⟩ :=
    mem_closure_iff.mp (harmonic_component_dense B hn (q x)) U op hx
  let b : G := harmonicRealLift (z-Complex.I) *
    (1,Pi.mulSingle (f:=fun _ : InfinitePlace ℚ => RealPGL) j (realClass (klRotation θ))) * (a,1)
  have hb : b ∈ H := by
    constructor
    · change (1 : FinitePGL ℚ) * 1 * a ∈ KLLevelSet B
      simpa only [one_mul] using ha
    · change (harmonicAffine (z-Complex.I))⁻¹ *
        Pi.mulSingle (f:=fun _ : InfinitePlace ℚ => RealPGL) j (realClass (klRotation θ)) j₀ * 1 ∈ harmonicPositiveReal
      rw [Subsingleton.elim j₀ j,Pi.mulSingle_eq_same,mul_one]
      exact harmonicPositiveReal.mul_mem (harmonic_positive_affine _) (harmonic_positive_rotation _)
  change x⁻¹*g ∈ H at hg
  change q g = q b at he
  refine ⟨b*(x⁻¹*g)⁻¹,H.mul_mem hb (H.inv_mem hg),?_⟩
  rw [← quotientRight_project,← he,quotientRight_project,mul_inv_rev,inv_inv,mul_inv_cancel_left]

/-- Descend the positive real chart at rational level. The output gives the
pointwise hypotheses for the finite-smooth realization, with the same
values on the chart and the corresponding normalized upper axis. -/
theorem harmonic_level_descent (N n : ℕ) (B : Ideal (𝓞 ℚ)) (hn : B ≠ 0)
    (stab : ∀ m : LocalPGL ℚ, finiteDiagonal ℚ m ∈ KLLevelSet B →
      ∀ j : InfinitePlace ℚ, (∃ g : RealMatˣ, 0 < g.val.det ∧ realClass g = realDiagonalPGL ℚ m j) →
        ∃ (a b c d : ℤ) (det : a*d-b*c = 1), (N:ℤ) ∣ c ∧
          m = localClass (harmonicIntegralUnit ℚ a b c d det))
    (F : RealPGL → ℂ) (hc : Continuous F)
    (bound : ∃ C : ℝ, ∀ g ∈ harmonicPositiveReal, ‖F g‖ ≤ C)
    (level : ∀ (a b c d : ℤ) (det : a*d-b*c = 1), (N:ℤ) ∣ c → ∀ g : RealPGL,
      F (realClass (harmonicIntegralUnit ℝ a b c d det) * g) = F g)
    (arch : ∀ g ∈ harmonicPositiveReal,
      (∀ θ : ℝ, F (g * realClass (klRotation θ)) =
        Complex.exp (θ*Complex.I)^(2*(n+1)+1+1) * F g) ∧
      DifferentiableOn ℂ (fun s : ℂ => ((Real.sqrt (1+s.im):ℂ)^(2*(n+1)+1+1))⁻¹ *
        F (g * (harmonicAffine s)⁻¹)) harmonicUpper) :
    ∃ φ : Q → ℂ, Continuous φ ∧ (∃ C : ℝ, ∀ y, ‖φ y‖ ≤ C) ∧
      harmonicArchPoint (fun _ => 2*(n+1)+1) φ ∧
      (∀ a ∈ KLLevelSet B, ∀ y, φ (quotientRight Γ₀ (a,1) y) = φ y) ∧
      (∀ x ∈ harmonicLevelChart B, φ (q x) = F (x.2 j₀)) ∧
      ∀ z : ℂ, harmonicUpperAxis (n+1) φ z =
        ((Real.sqrt z.im:ℂ)^(2*(n+2)))⁻¹ * F ((harmonicRealLift (z-Complex.I)).2 j₀) := by
  let H := harmonicLevelChart B
  have fiber (x y : G) (hx : x ∈ H) (hy : y ∈ H) (he : q x = q y) :
      F (x.2 j₀) = F (y.2 j₀) := by
    rw [leftProjection,leftProjection,QuotientGroup.eq,inv_inv] at he
    obtain ⟨m,hm⟩ := he
    have good : diagonalPGL ℚ m ∈ H := by
      rw [hm]
      exact H.mul_mem hx (H.inv_mem hy)
    obtain ⟨a,b,c,d,det,dv,rfl⟩ := stab m good.1 j₀ good.2
    have eq : x = diagonalPGL ℚ (localClass (harmonicIntegralUnit ℚ a b c d det)) * y := by
      rw [hm,inv_mul_cancel_right]
    rw [eq]
    change F (realClass (mapUnits₂ (realEmbedding j₀)
      (harmonicIntegralUnit ℚ a b c d det)) * y.2 j₀) = _
    rw [harmonic_integral_map]
    exact level a b c d det dv _
  choose rep inside project using harmonic_level_cover B hn
  let φ := fun y : Q => F ((rep y).2 j₀)
  have descend (x : G) (hx : x ∈ H) : φ (q x) = F (x.2 j₀) :=
    fiber _ x (inside _) hx (project _)
  have cont : Continuous φ := by
    rw [continuous_def]
    intro U hU
    have e : φ ⁻¹' U = q '' ((H : Set G) ∩ (fun x : G => F (x.2 j₀)) ⁻¹' U) := by
      ext y
      constructor
      · intro hy
        exact ⟨rep y,⟨inside y,hy⟩,project y⟩
      · rintro ⟨x,⟨hx,hy⟩,rfl⟩
        change φ (q x) ∈ U
        rw [descend x hx]
        exact hy
    rw [e]
    exact leftProjection_open Γ₀ _ ((harmonic_level_chart_open B hn).inter
      (hU.preimage (hc.comp ((continuous_apply j₀).comp continuous_snd))))
  obtain ⟨C,hC⟩ := bound
  refine ⟨φ,cont,⟨C,fun y => hC _ (inside y).2⟩,?_,?_,descend,?_⟩
  · intro j y
    obtain ⟨x,hx,rfl⟩ := harmonic_level_cover B hn y
    have trans (g : RealPGL) (hg : g ∈ harmonicPositiveReal) :
        φ (quotientRight Γ₀ (1,Pi.mulSingle (f:=fun _ : InfinitePlace ℚ => RealPGL) j g) (q x)) = F (x.2 j₀ * g) := by
      have eq : Pi.mulSingle (f:=fun _ : InfinitePlace ℚ => RealPGL) j g j₀ = g := by rw [Subsingleton.elim j₀ j,Pi.mulSingle_eq_same]
      have hs : ((1,Pi.mulSingle (f:=fun _ : InfinitePlace ℚ => RealPGL) j g) : G) ∈ H := by
        refine ⟨harmonic_kl_one _,?_⟩
        change Pi.mulSingle (f:=fun _ : InfinitePlace ℚ => RealPGL) j g j₀ ∈ harmonicPositiveReal
        rwa [eq]
      rw [quotientRight_project,descend _ (H.mul_mem hx hs)]
      change F (x.2 j₀ * Pi.mulSingle (f:=fun _ : InfinitePlace ℚ => RealPGL) j g j₀) = _
      rw [eq]
    constructor
    · intro θ
      rw [trans _ (harmonic_positive_rotation θ),descend x hx]
      exact (arch _ hx.2).1 θ
    · simp_rw [fun s => trans _ (harmonic_positive_affine s)]
      exact (arch _ hx.2).2
  · intro a ha y
    obtain ⟨x,hx,rfl⟩ := harmonic_level_cover B hn y
    have hs : ((a,1) : G) ∈ H := ⟨ha,harmonicPositiveReal.one_mem⟩
    rw [quotientRight_project,descend _ (H.mul_mem hx hs),descend _ hx]
    change F (x.2 j₀ * 1) = _
    rw [mul_one]
  · intro z
    have hs : harmonicRealLift (z-Complex.I) ∈ H :=
      ⟨harmonic_kl_one B,harmonic_positive_affine _⟩
    rw [harmonicUpperAxis,descend _ hs,show 2*(n+1)+1+1 = 2*(n+2) by omega]

end QuadraticTwists.Hilbert.Hecke
