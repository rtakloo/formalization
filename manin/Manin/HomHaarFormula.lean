import Manin.HomHaarUnfold

/-! Equation (13.4) from (13.5). The domain of integration is any
fundamental domain for the rational stabilizer acting on the left of the
adelic group. The inner integral is the period (13.3) at any lift of the
orbit point and the character coordinates. The density identity (13.5)
and the fundamental domain on the kernel remain hypotheses. -/

namespace Manin
open MeasureTheory Function
open scoped ENNReal

section Coordinates
variable {G H Y A : Type*} [Group G] [Group H] [AddCommGroup A] (ι : H →* G)
    (L : H →* Multiplicative A) {σ : Y → G} {t : A → H} {y : G → Y} {a : G → A}

/-- The coordinate identity required by HomApply. -/
theorem hom_haar_point_coordinates (hy : ∀ g g', y g' = y g ↔ ∃ h, ι h * g = g')
    (has : ∀ h g, a (ι h * g) = a g - (L h).toAdd) (hσ : ∀ u, y (σ u) = u)
    (hLt : ∀ r, (L (t r)).toAdd = r) (u : Y) (r : A) (k : L.ker) :
    (y (homHaarPoint ι L σ t ((u, r), k)), a (homHaarPoint ι L σ t ((u, r), k))) =
      (u, a (σ u) - r) := by
  refine Prod.ext (((hy (σ u) _).mpr ⟨_, rfl⟩).trans (hσ u)) ?_
  change a (ι (k.val * t r) * σ u) = _
  rw [has, map_mul, MonoidHom.mem_ker.mp k.property, one_mul, hLt]

end Coordinates

variable {G H Y A : Type*} [Group G] [Group H] [AddCommGroup A] (ι : H →* G)
    (L : H →* Multiplicative A) {σ : Y → G} {t : A → H}
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableSpace H] [MeasurableMul₂ H]
    [MeasurableInv H] [MeasurableSpace Y] [MeasurableSpace A]
    (hL : Measurable fun h => (L h).toAdd) (ht : Measurable t)
    (hLt : ∀ r, (L (t r)).toAdd = r) (e : Y × H ≃ᵐ G) (he : ∀ p, e p = ι p.2 * σ p.1)
    (ν : Measure Y) [SFinite ν] (da : Measure A) [SFinite da]
    (muK : Measure L.ker) [SFinite muK]

include hL ht hLt he in
/-- Left translation by a kernel element preserves dg, when it preserves
the kernel measure and the exponent. -/
theorem hom_haar_group_left {h : G → ℝ} (hh : Measurable h) {dg : Measure G}
    (hdg : HomHaarDensity ι σ ν (homHaarMeasure L da muK t) h dg) (k : L.ker)
    (hk : muK.map (fun x => k * x) = muK) (hhk : ∀ g, h (ι k.val * g) = h g) :
    dg.map (fun g => ι k.val * g) = dg := by
  have hs := hom_haar_point_measurable ι L hL ht hLt e he
  have hT : Measurable fun g : G => ι k.val * g := measurable_const_mul _
  have hkm : Measurable fun x : L.ker => k * x :=
    (measurable_subtype_coe.const_mul k.val).subtype_mk
  have hb : (((ν.prod da).prod muK).map (homHaarPoint ι L σ t)).map (fun g => ι k.val * g) =
      ((ν.prod da).prod muK).map (homHaarPoint ι L σ t) := by
    have hp := Measure.map_prod_map (ν.prod da) muK measurable_id hkm
    rw [Measure.map_id, hk] at hp
    conv_rhs => rw [hp, Measure.map_map hs (measurable_id.prodMap hkm)]
    rw [Measure.map_map hT hs]
    congr 1
    funext x
    change ι k.val * (ι (x.2.val * t x.1.2) * σ x.1.1) =
      ι ((k.val * x.2.val) * t x.1.2) * σ x.1.1
    rw [← mul_assoc, ← map_mul, ← mul_assoc]
  have hw : Measurable fun g => ENNReal.ofReal (Real.exp (h g)) := hh.exp.ennreal_ofReal
  rw [hdg, hom_haar_point_map ι L hL ht hLt e he ν da muK]
  ext S hS
  rw [Measure.map_apply hT hS, withDensity_apply _ (hT hS), withDensity_apply _ hS]
  conv_rhs => rw [← hb, setLIntegral_map hS hw hT]
  simp only [hhk]

variable (hι : Injective ι) {y : G → Y} (hy : ∀ g g', y g' = y g ↔ ∃ h, ι h * g = g')
    (hσ : ∀ u, y (σ u) = u) (hσm : Measurable σ)
    {a : G → A} (ham : Measurable a) (has : ∀ h g, a (ι h * g) = a g - (L h).toAdd)
    {Γ : Subgroup L.ker} [Countable Γ] (hl : ∀ γ ∈ Γ, muK.map (fun k => γ * k) = muK)
    {D : Set L.ker} (hDm : MeasurableSet D) (hD : IsFundamentalDomain Γ D muK)
    (h0 : muK D ≠ 0) (h1 : muK D ≠ ∞)
    {h : G → ℝ} (hh : Measurable h) (hhΓ : ∀ γ ∈ Γ, ∀ g, h (ι γ.val * g) = h g)
    {dg : Measure G} (hdg : HomHaarDensity ι σ ν (homHaarMeasure L da muK t) h dg)
    {F : Set G} (hF : IsFundamentalDomain (homHaarRational ι L Γ) F dg)
    {lift : Y → A → G} (hlift : ∀ u r, y (lift u r) = u ∧ a (lift u r) = r)

include hL ht hLt he hι hl hD hh hhΓ hdg hy has in
/-- The domain built from D and F carry the same invariant integrals. -/
theorem hom_haar_domain_data :
    IsFundamentalDomain (homHaarRational ι L Γ) (homHaarGroupDomain L hLt e D) dg ∧
    SMulInvariantMeasure (homHaarRational ι L Γ) G dg ∧
    Countable (homHaarRational ι L Γ) ∧
    ∀ γ : homHaarRational ι L Γ, ∀ g, y (γ • g) = y g ∧ a (γ • g) = a g ∧ h (γ • g) = h g := by
  have hinj : Injective (ι.comp L.ker.subtype) := hι.comp L.ker.subtype_injective
  have hel : ∀ γ : homHaarRational ι L Γ, ∃ k ∈ Γ, ∀ g : G, γ • g = ι k.val * g := by
    rintro ⟨_, k, hk, rfl⟩
    exact ⟨k, hk, fun _ => rfl⟩
  refine ⟨?_, ⟨fun γ S hS => ?_⟩, (Γ.equivMapOfInjective _ hinj).symm.injective.countable, ?_⟩
  · refine hom_haar_domain_group ι L hL ht hLt e he hι ν da muK Γ hD ?_
    rw [hdg, show (fun p : Y × H => ι p.2 * σ p.1) = e from funext fun p => (he p).symm]
    exact withDensity_absolutelyContinuous _ _
  · obtain ⟨k, hk, hg⟩ := hel γ
    have h2 := hom_haar_group_left ι L hL ht hLt e he ν da muK hh hdg k (hl k hk) (hhΓ k hk)
    simp only [hg]
    change dg ((fun g => ι k.val * g) ⁻¹' S) = dg S
    rw [← Measure.map_apply (measurable_const_mul _) hS, h2]
  · intro γ g
    obtain ⟨k, hk, hg⟩ := hel γ
    rw [hg]
    refine ⟨(hy g _).mpr ⟨_, rfl⟩, ?_, hhΓ k hk g⟩
    rw [has, MonoidHom.mem_ker.mp k.property, toAdd_one, sub_zero]

variable [MeasurableSub₂ A] [MeasurableAdd A] [MeasurableNeg A] [da.IsAddLeftInvariant]
    [da.IsNegInvariant] [muK.IsMulRightInvariant]

include hL ht hLt he hι hy hσ hσm ham has hl hDm hD h0 h1 hh hhΓ hdg hF hlift

/-- Step B4: (13.4) for nonnegative tests, with τ the mass of D and the
period evaluated at any lift of (u,r). -/
theorem hom_haar_formula_nonneg {Φ : Y × A → ℝ≥0∞} {Ψ : G → ℝ≥0∞} (hΦ : Measurable Φ)
    (hΨm : Measurable Ψ) (hΨ : ∀ γ ∈ Γ, ∀ g, Ψ (ι γ.val * g) = Ψ g) :
    ∫⁻ g in F, Φ (y g, a g) * ENNReal.ofReal (Real.exp (-h g)) * Ψ g ∂dg =
      muK D * ∫⁻ u, ∫⁻ r, Φ (u, r) *
        homLPeriod ι L (homHaarLaw muK D) id Ψ (lift u r) ∂da ∂ν := by
  obtain ⟨hF0, hinv, hcount, hγ⟩ := hom_haar_domain_data ι L hL ht hLt e he ν da muK hι hy has hl
    hD hh hhΓ hdg
  haveI := hom_haar_law_probability L h0 h1
  have hb : Measurable fun g => (y g, a g) :=
    (hom_haar_orbit_measurable ι e he hy hσ).prodMk ham
  have hc := hom_haar_point_coordinates ι L hy has hσ hLt
  have main := hom_apply_nonneg ν da (homHaarLaw muK D) (muK D) hh hb (ham.comp hσm)
    (hom_haar_point_measurable ι L hL ht hLt e he) hc
    (hom_haar_disintegration ι L hL ht hLt e he ν da muK hdg hDm h0 h1) hΦ hΨm
  rw [hF.setLIntegral_eq hF0, main]
  · congr 1
    refine lintegral_congr fun u => lintegral_congr fun r => ?_
    congr 1
    have h2 := hc u (a (σ u) - r) 1
    have h3 := hom_haar_lperiod_lift ι L hy has muK Γ hl hD hΨ
      (g := lift u r) (g' := ι (t (a (σ u) - r)) * σ u) ?_ ?_
    · rw [← h3]
      refine lintegral_congr fun k => ?_
      change Ψ (ι (k.val * t (a (σ u) - r)) * σ u) = _
      rw [map_mul, mul_assoc]
      rfl
    · rw [(hlift u r).1]
      exact ((hy (σ u) _).mpr ⟨_, rfl⟩).trans (hσ u)
    · rw [(hlift u r).2, has, hLt, sub_sub_cancel]
  · intro γ g
    obtain ⟨k, hk, hk'⟩ : ∃ k ∈ Γ, γ • g = ι k.val * g := by
      obtain ⟨_, k, hk, rfl⟩ := γ
      exact ⟨k, hk, rfl⟩
    rw [(hγ γ g).1, (hγ γ g).2.1, (hγ γ g).2.2, hk', hΨ k hk]

/-- Step B4: (13.4) for absolutely integrable complex tests. -/
theorem hom_haar_formula_integral {Φ : Y × A → ℂ} {Ψ : G → ℂ} (hΦ : Measurable Φ)
    (hΨm : Measurable Ψ) (hΨ : ∀ γ ∈ Γ, ∀ g, Ψ (ι γ.val * g) = Ψ g)
    (hi : IntegrableOn (fun g => Real.exp (-h g) • (Φ (y g, a g) * Ψ g)) F dg) :
    ∫ g in F, Real.exp (-h g) • (Φ (y g, a g) * Ψ g) ∂dg =
      (muK D).toReal • ∫ u, ∫ r, Φ (u, r) *
        (∫ k, Ψ (ι k.val * lift u r) ∂homHaarLaw muK D) ∂da ∂ν := by
  obtain ⟨hF0, hinv, hcount, hγ⟩ := hom_haar_domain_data ι L hL ht hLt e he ν da muK hι hy has hl
    hD hh hhΓ hdg
  haveI := hom_haar_law_probability L h0 h1
  have hb : Measurable fun g => (y g, a g) :=
    (hom_haar_orbit_measurable ι e he hy hσ).prodMk ham
  have hc := hom_haar_point_coordinates ι L hy has hσ hLt
  have hf : ∀ (γ : homHaarRational ι L Γ) (g : G),
      Real.exp (-h (γ • g)) • (Φ (y (γ • g), a (γ • g)) * Ψ (γ • g)) =
        Real.exp (-h g) • (Φ (y g, a g) * Ψ g) := by
    intro γ g
    obtain ⟨k, hk, hk'⟩ : ∃ k ∈ Γ, γ • g = ι k.val * g := by
      obtain ⟨_, k, hk, rfl⟩ := γ
      exact ⟨k, hk, rfl⟩
    rw [(hγ γ g).1, (hγ γ g).2.1, (hγ γ g).2.2, hk', hΨ k hk]
  have hi0 := (hF.integrableOn_iff hF0 hf).mp hi
  have main := hom_apply_integral ν da (homHaarLaw muK D) (muK D) hh hb (ham.comp hσm)
    (hom_haar_point_measurable ι L hL ht hLt e he) hc
    (hom_haar_disintegration ι L hL ht hLt e he ν da muK hdg hDm h0 h1) h0 h1 hΦ hΨm hi0
  rw [hF.setIntegral_eq hF0 hf, main]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  have h3 := hom_haar_period_lift ι L hy has muK Γ hl hD hΨ
    (g := lift u r) (g' := ι (t (a (σ u) - r)) * σ u) ?_ ?_
  · change Φ (u, r) * _ = Φ (u, r) * _
    congr 1
    rw [← h3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    change Ψ (ι (k.val * t (a (σ u) - r)) * σ u) = Ψ (ι k.val * (ι (t (a (σ u) - r)) * σ u))
    rw [map_mul, mul_assoc]
  · rw [(hlift u r).1]
    exact ((hy (σ u) _).mpr ⟨_, rfl⟩).trans (hσ u)
  · rw [(hlift u r).2, has, hLt, sub_sub_cancel]

end Manin
