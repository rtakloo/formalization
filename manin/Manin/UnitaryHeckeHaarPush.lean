import Manin.UnitaryHeckeHaarApplication
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Provisional A167. arXiv:2612.37749v1, §31, lines 7272–7278 and 7283–7298.
The covering group and the integral torus parametrize the level group by multiplication.
The split factorization and the lifts of torus conjugation are inputs. -/

namespace Manin

open MeasureTheory

variable {U V K H : Type} [Group U] [Group V] [Group K] [Group H]
  [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace K]
  {μU : Measure U} {μV : Measure V} {μK : Measure K}

/-- Each continuous group automorphism of the compact covering group preserves
its Haar measure. -/
theorem unitary_hecke_haar_twist [TopologicalSpace U] [IsTopologicalGroup U]
    [CompactSpace U] [BorelSpace U] [μU.IsHaarMeasure]
    (e : U ≃* U) (he : Continuous e) : MeasurePreserving e μU μU :=
  MonoidHom.measurePreserving (f := e.toMonoidHom) he e.surjective rfl

variable [IsProbabilityMeasure μU] [IsProbabilityMeasure μV] [IsProbabilityMeasure μK]
  [MeasurableMul V] [μV.IsMulLeftInvariant]
  [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K]
  [MeasurableMul₂ K] [μK.IsHaarMeasure]

/-- A factorization of a left multiplier as `π u * t v` gives a measure-preserving
change of variables on the product. The resulting probability measure on the level
group is left invariant, hence equals its normalized Haar measure. -/
theorem unitary_hecke_haar_push [MeasurableMul U] [μU.IsMulLeftInvariant]
    (π : U →* K) (t : V →* K) (twist : V → U → U)
    (hπ : Measurable π) (ht : Measurable t)
    (hpres : ∀ v, MeasurePreserving (twist v) μU μU)
    (hconj : ∀ v u, t v * π u = π (twist v u) * t v)
    (hsurj : Function.Surjective (fun z : U × V ↦ π z.1 * t z.2)) :
    MeasurePreserving (fun z : U × V ↦ π z.1 * t z.2) (μU.prod μV) μK := by
  let p := fun z : U × V ↦ π z.1 * t z.2
  have hp : Measurable p := (hπ.comp measurable_fst).mul (ht.comp measurable_snd)
  let ν := (μU.prod μV).map p
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_map hp.aemeasurable
  haveI : ν.IsMulLeftInvariant := by
    refine ⟨fun k ↦ ?_⟩
    obtain ⟨⟨u, v⟩, rfl⟩ := hsurj k
    have h := ((measurePreserving_mul_left μU u).comp (hpres v)).prod
      (measurePreserving_mul_left μV v)
    have he : (π u * t v * ·) ∘ p =
        p ∘ Prod.map ((u * ·) ∘ twist v) (v * ·) := by
      funext z
      change π u * t v * (π z.1 * t z.2) = π (u * twist v z.1) * t (v * z.2)
      rw [map_mul, map_mul, mul_assoc, ← mul_assoc (t v), hconj]
      simp only [mul_assoc]
    change ((μU.prod μV).map p).map (π u * t v * ·) = (μU.prod μV).map p
    rw [Measure.map_map (measurable_const_mul _) hp, he, ← Measure.map_map hp h.measurable,
      h.map_eq]
  haveI : ν.IsHaarMeasure := Measure.isHaarMeasure_of_isCompact_nonempty_interior
    ν Set.univ isCompact_univ (by simp) (by simp) (by simp)
  exact ⟨hp, Measure.isHaarMeasure_eq_of_isProbabilityMeasure ν μK⟩

/-- Supply the two Haar identities for the double average from the split level
factorization, continuous lifted automorphisms and commutation with the representative. -/
noncomputable def unitaryHeckeHaarPresentationOfSplit
    [TopologicalSpace U] [IsTopologicalGroup U]
    [CompactSpace U] [BorelSpace U] [μU.IsHaarMeasure]
    (π : U →* K) (t : V →* K) (k : K →* H) (a : H) (twist : V → U ≃* U)
    (hπ : Measurable π) (ht : Measurable t) (hcont : ∀ v, Continuous (twist v))
    (hconj : ∀ v u, t v * π u = π (twist v u) * t v)
    (hsurj : Function.Surjective (fun z : U × V ↦ π z.1 * t z.2))
    (hcomm : ∀ v, k (t v) * a = a * k (t v)) :
    UnitaryHeckeHaarPresentation μU μV μK H where
  π := π
  t := t
  k := k
  a := a
  twist := fun v ↦ twist v
  measurable_π := hπ
  push := unitary_hecke_haar_push π t (fun v ↦ twist v) hπ ht
    (fun v ↦ unitary_hecke_haar_twist (twist v) (hcont v)) hconj hsurj
  preserve := fun v ↦ unitary_hecke_haar_twist (twist v) (hcont v)
  conjugate := hconj
  commute := hcomm

end Manin
