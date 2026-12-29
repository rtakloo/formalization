import HilbertHarmonicEffectiveGamma

/-! §22, 5090–5091. The trace transversal gives the higher level
fundamental domain and its restricted measure. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Set Filter Function
open scoped Pointwise Classical
attribute [local instance] harmonicGammaMeas harmonic_gamma_countable harmonic_gamma_singleton
  harmonic_gamma_action
set_option maxHeartbeats 3000000

theorem harmonic_translate_restrict {G : Type} [Group G] [MulAction G ℂ]
    [MeasurableSpace G] [MeasurableSMul G ℂ] (μ : Measure ℂ) [SMulInvariantMeasure G ℂ μ]
    (g : G) (s : Set ℂ) :
    μ.restrict (g • s) = (μ.restrict s).map (fun z => g • z) := by
  ext t ht
  have hm : Measurable (fun z : ℂ => g • z) := measurable_const_smul g
  rw [Measure.map_apply hm ht,Measure.restrict_apply ht,Measure.restrict_apply (hm ht),
    ← measure_preimage_smul μ g (t ∩ g • s),preimage_inter]
  have eq : (fun z : ℂ => g • z) ⁻¹' (g • s) = s := by
    ext z
    rw [mem_preimage,mem_smul_set_iff_inv_smul_mem,inv_smul_smul]
  rw [eq]

theorem harmonic_transversal_domain {G H ι : Type} [Group G] [Group H]
    [MulAction G ℂ] [MulAction H ℂ] [Countable ι]
    [MeasurableSpace G] [MeasurableSMul G ℂ]
    (μ : Measure ℂ) [SMulInvariantMeasure G ℂ μ]
    (s : Set ℂ) (hs : IsFundamentalDomain G s μ)
    (L : H →* G) (act : ∀ h z, L h • (z : ℂ) = h • z)
    (R : ι → G) (cover : ∀ g, ∃ h i, g = L h * R i)
    (sep : ∀ h k i j, L h * R i = L k * R j → h = k ∧ i = j) :
    let S := ⋃ i, R i • s
    IsFundamentalDomain H S μ ∧
      μ.restrict S = Measure.sum (fun i => (μ.restrict s).map (fun z => R i • z)) := by
  intro S
  have meas i := hs.nullMeasurableSet_smul (R i)
  have pair : Pairwise (AEDisjoint μ on fun i => R i • s) := by
    intro i j ne
    apply hs.aedisjoint
    intro eq
    exact ne (sep 1 1 i j (by rw [eq])).2
  constructor
  · refine ⟨NullMeasurableSet.iUnion meas,?_,?_⟩
    · filter_upwards [hs.ae_covers] with z hz
      obtain ⟨g,hg⟩ := hz
      obtain ⟨h,i,hi⟩ := cover g⁻¹
      refine ⟨h⁻¹,mem_iUnion.mpr ⟨i,?_⟩⟩
      rw [← act,map_inv,mem_smul_set_iff_inv_smul_mem,← mul_smul,
        ← mul_inv_rev,← hi,inv_inv]
      exact hg
    intro h k ne
    have translate (u : H) : u • S = ⋃ i, (L u * R i) • s := by
      unfold S
      rw [smul_set_iUnion]
      apply iUnion_congr
      intro i
      rw [mul_smul]
      exact congrArg (fun f : ℂ → ℂ => f '' (R i • s)) (funext (act u)).symm
    change μ ((h • S) ∩ (k • S)) = 0
    rw [translate,translate,iUnion_inter]
    apply measure_iUnion_null
    intro i
    rw [inter_iUnion]
    apply measure_iUnion_null
    intro j
    exact hs.aedisjoint (show L h * R i ≠ L k * R j from fun eq => ne (sep h k i j eq).1)
  unfold S
  rw [Measure.restrict_iUnion_ae pair meas]
  exact congrArg Measure.sum (funext fun i => harmonic_translate_restrict μ (R i) s)

theorem harmonic_gamma_domain (p m : ℕ) (hp : p.Prime)
    (b d : ℤ) (bez : (p:ℤ)*d-(m:ℤ)*b = 1)
    (μ : Measure ℂ) [SMulInvariantMeasure (harmonicGamma m) ℂ μ]
    (pos : ∀ᵐ z ∂μ, 0 < z.im) (s : Set ℂ)
    (hs : IsFundamentalDomain (harmonicGamma m) s μ) :
    let S := ⋃ i, harmonicGammaMap (harmonicTraceRep p m b d i) '' s
    IsFundamentalDomain (harmonicGamma (p*m)) S μ ∧
      (∀ᵐ z ∂μ.restrict s, 0 < z.im) ∧ (∀ᵐ z ∂μ.restrict S, 0 < z.im) ∧
      μ.restrict S = Measure.sum (fun i =>
        (μ.restrict s).map (harmonicMobius (harmonicTraceRep p m b d i))) := by
  intro S
  let L := Subgroup.inclusion (harmonic_gamma_inclusion (show m ∣ p*m from dvd_mul_left _ _))
  let R : Option (Fin p) → harmonicGamma m := fun i =>
    ⟨_,(harmonic_gamma_transversal p m hp b d bez 1).1 i⟩
  have cover (g : harmonicGamma m) : ∃ h i, g = L h * R i := by
    obtain ⟨i,hi,_⟩ := (harmonic_gamma_transversal p m hp b d bez g).2
    refine ⟨⟨_,hi⟩,i,Subtype.ext ?_⟩
    change g.val = g.val * (R i).val⁻¹ * (R i).val
    rw [inv_mul_cancel_right]
  have sep (h k : harmonicGamma (p*m)) (i j) (eq : L h * R i = L k * R j) :
      h = k ∧ i = j := by
    have mem (u : harmonicGamma (p*m)) (q) :
        (L u * R q).val * (R q).val⁻¹ ∈ harmonicGamma (p*m) := by
      change u.val * (R q).val * (R q).val⁻¹ ∈ harmonicGamma (p*m)
      rw [mul_inv_cancel_right]
      exact u.property
    have ij : i = j := ((harmonic_gamma_transversal p m hp b d bez (L h * R i)).2).unique
      (mem h i) (by rw [eq]; exact mem k j)
    subst j
    exact ⟨Subtype.ext (congrArg (fun g : harmonicGamma m => g.val) (show L h = L k from mul_right_cancel eq)),rfl⟩
  obtain ⟨domain,sum⟩ := harmonic_transversal_domain μ s hs L (fun _ _ => rfl) R cover sep
  have low := ae_restrict_of_ae (s:=s) pos
  refine ⟨domain,low,ae_restrict_of_ae pos,sum.trans ?_⟩
  apply congrArg Measure.sum
  funext i
  apply Measure.map_congr
  filter_upwards [low] with z hz
  exact if_pos hz

end QuadraticTwists.Hilbert.Hecke
