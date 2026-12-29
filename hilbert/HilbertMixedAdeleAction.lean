import HilbertMixedOrbitAction
import HilbertDomainSquare

/-! §25, v1 lines 5669–5678. Simultaneous rational translations of the
idele and adele, with one right translation and the positive character.
The product domain is deduced from domains on the individual axes. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "G" => (Additive Fˣ × F)
local notation "ι" => algebraMap F U
attribute [local instance] adelicMeas axisAction
set_option maxHeartbeats 900000

local instance mixedTorusAction : AddAction (Additive Fˣ) Uˣ where
  vadd u z := Units.map (ι).toMonoidHom u.toMul * z
  zero_vadd z := by change Units.map (ι).toMonoidHom 1 * z = z; simp
  add_vadd u v z := by
    change Units.map (ι).toMonoidHom (u.toMul * v.toMul) * z =
      Units.map (ι).toMonoidHom u.toMul * (Units.map (ι).toMonoidHom v.toMul * z)
    rw [map_mul,mul_assoc]

local instance mixedTorusVAdd : VAdd (Additive Fˣ) Uˣ :=
  mixedTorusAction.toVAdd

local instance mixedPlaneAction : AddAction G (Uˣ × U) where
  vadd g p := (g.1 +ᵥ p.1,g.2 +ᵥ p.2)
  zero_vadd p := by
    change (Units.map (ι).toMonoidHom 1 * p.1, ι 0 + p.2) = p
    simp
  add_vadd g h p := by
    change (Units.map (ι).toMonoidHom (g.1.toMul * h.1.toMul) * p.1, ι (g.2+h.2) + p.2) =
      (Units.map (ι).toMonoidHom g.1.toMul * (Units.map (ι).toMonoidHom h.1.toMul * p.1),
        ι g.2 + (ι h.2 + p.2))
    simp [add_assoc,mul_assoc]

theorem mixed_domain_prod [MeasurableSpace Uˣ] {μ : Measure Uˣ} {η : Measure U}
    {s : Set Uˣ} {t : Set U}
    (hs : IsAddFundamentalDomain (Additive Fˣ) s μ) (ht : IsAddFundamentalDomain F t η) :
    IsAddFundamentalDomain G (s ×ˢ t) (μ.prod η) := by
  refine ⟨hs.nullMeasurableSet.prod ht.nullMeasurableSet,?_,?_⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs.ae_covers,
       Measure.quasiMeasurePreserving_snd.ae ht.ae_covers] with z hz hw
    obtain ⟨a,ha⟩ := hz
    obtain ⟨b,hb⟩ := hw
    exact ⟨(a,b),ha,hb⟩
  intro a b hab
  by_cases hf : a.1 = b.1
  · have he : a.2 ≠ b.2 := fun e => hab (Prod.ext hf e)
    have hm (x : G) : x +ᵥ (s ×ˢ t) ⊆ Prod.snd ⁻¹' (x.2 +ᵥ t) := by
      rintro _ ⟨y,hy,rfl⟩
      exact ⟨y.2,hy.2,rfl⟩
    exact ((ht.aedisjoint he).preimage Measure.quasiMeasurePreserving_snd).mono (hm _) (hm _)
  have hm (x : G) : x +ᵥ (s ×ˢ t) ⊆ Prod.fst ⁻¹' ((fun z : Uˣ => Units.map (ι).toMonoidHom x.1.toMul * z) '' s) := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y.1,hy.1,rfl⟩
  exact ((hs.aedisjoint hf).preimage Measure.quasiMeasurePreserving_fst).mono (hm _) (hm _)

def mixedAdeleIndex : (Option F × G) ≃ RationalPGL F :=
  (Equiv.prodCongr (Equiv.refl (Option F))
    (Equiv.prodCongr (Additive.toMul : Additive Fˣ ≃ Fˣ) (Equiv.refl F))).trans mixedIndexEquiv

def mixedAdeleRep (q : RationalPGL F) : GLRep F :=
  let p := mixedAdeleIndex.symm q
  bruhatRep (mixedBruhatEquiv (p.1,p.2.1.toMul,p.2.2))

omit [NumberField F] in
theorem mixed_adele_rep_class (q : RationalPGL F) :
    Quotient.mk (rationalRel F) (mixedAdeleRep q) = q :=
  mixedAdeleIndex.apply_symm_apply q

theorem mixed_adele_reindex (ψ : U → ℂ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hp : ∀ y, ψ (ι y) = 1) (f : Matrix (Fin 2) (Fin 2) U → ℂ)
    (p : Uˣ × U) (D : Uˣ) :
    ψ p.2 * (∑' q : RationalPGL F, f (mixedOrbitMatrix ι p.1 (mixedAdeleRep q).val p.2 D)) =
      ∑' r : Option F × G, ψ (r.2 +ᵥ p).2 *
        f (mixedOrbitMatrix ι (r.2 +ᵥ p).1 (mixedCell r.1) (r.2 +ᵥ p).2 D) := by
  rw [← tsum_mul_left, ← mixedAdeleIndex.tsum_eq]
  apply tsum_congr
  intro r
  simp only [mixedAdeleRep,Equiv.symm_apply_apply]
  exact mixed_orbit_character ι ψ ha hp f r.1 r.2.1.toMul r.2.2 p.1 p.2 D

end QuadraticTwists.Hilbert.Hecke
