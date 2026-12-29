import HilbertHarmonicLocalQuarter

/-! §28, lines 6687–6705. The limit of the first moment main term B₊
for an arbitrary root number ε and local signs σ_v on the packet:
B₊ → (1 + ε ∏_{v∈E} σ_v) bΩ at every enlarged cutoff. Under (sign) this
is 2bΩ. For the opposite sign it is zero, so the sign condition enters
the event estimate only through B₊, while B → bΩ in either case. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 200000

variable {τ : ∀ v : FinitePlace F, fieldAt v → ℂ} {d : FinitePlace F → ℕ}
    (L : ∀ v, TracePlace v (τ v) (d v)) (D : ∀ v, MixedFamily v (L v))
    (E : Finset (FinitePlace F)) (twist : ∀ v, (L v).D.Ω → (L v).D.Ω)
    (Q : FinitePlace F → JointLabel → Prop) (r c₀ : FinitePlace F → ℕ) (η : ℕ → ℝ)
    (ε : ℝ) (σ : FinitePlace F → ℝ)
    (hc₀ : ∀ v, BallConductor (F:=F) v (τ v) (d v))
    (he : ∀ n, 0 ≤ η n) (ht : Tendsto η atTop (𝓝 0))
    (tests : ∀ v n, localTestConclusion (L v).D (D v).label (L v).h
      (twist v) (r v) (c₀ v) (Q v) (η n))
    (norm : ∀ v ∉ E, (L v).D.μ ((D v).family.levels 0) = 1)
    (sph : ∀ v ∉ E, ∀ x, Q v (twistPair (D v).label (twist v) x) ↔ ((D v).label x).1 = 0)
    (hs : ∀ v ∈ E, ∀ x, Q v (twistPair (D v).label (twist v) x) →
      labelSign ((D v).label x).2 = σ v)
include hc₀ he ht tests norm sph hs

theorem harmonic_local_signed_limits :
    let S := fun v => {x | Q v (twistPair (D v).label (twist v) x)}
    let μ := fun v => (L v).pl.real (S v)
    ∃ B : ∀ v, ℕ → SpectralTest (L v).D (L v).h,
    let m := fun n v => ∫ x, (B v n).A x ∂(L v).pl
    let z := fun n v => ∫ x, (B v n).A x * labelSign ((D v).label x).2 ∂(L v).pl
    (∀ v n x, |(B v n).A x - (if x ∈ S v then 1 else 0)| ≤ η n) ∧
    ∀ R : Finset (FinitePlace F), E ⊆ R →
      Tendsto (fun n => ∏ v ∈ R, m n v) atTop (𝓝 (∏ v ∈ E, μ v)) ∧
      Tendsto (fun n => (∏ v ∈ R, m n v) + ε * (∏ v ∈ R, z n v))
        atTop (𝓝 ((1 + ε * ∏ v ∈ E, σ v) * ∏ v ∈ E, μ v)) ∧
      (ε * (∏ v ∈ E, σ v) = -1 →
        Tendsto (fun n => (∏ v ∈ R, m n v) + ε * (∏ v ∈ R, z n v)) atTop (𝓝 0)) := by
  intro S μ
  choose B hB using fun v => harmonic_local_limits v (L v) (D v) (hc₀ v)
    (twist v) (r v) (c₀ v) (Q v) η he ht (tests v)
  obtain ⟨_,hp,sg⟩ := harmonic_spherical_enlarge E L D norm S sph
  obtain ⟨sgn,eq⟩ := sg σ hs
  let σ' := fun v => if v ∈ E then σ v else 1
  refine ⟨B,fun v n x => ((hB v).2.2.2.1 n x).2.2,?_⟩
  intro R hR
  have hm := tendsto_finset_prod R (fun v _ => (hB v).2.2.2.2.1)
  have hz := tendsto_finset_prod R (fun v _ => (hB v).2.2.2.2.2 (σ' v) (sgn v))
  have h := hm.add (hz.const_mul ε)
  have e : (∏ v ∈ R, (L v).pl.real (S v)) + ε * (∏ v ∈ R, σ' v * (L v).pl.real (S v)) =
      (1 + ε * ∏ v ∈ E, σ v) * ∏ v ∈ E, μ v := by
    rw [prod_mul_distrib,(eq R hR).1,hp R hR]
    ring
  rw [e] at h
  rw [← hp R hR]
  refine ⟨hm,by rw [hp R hR]; exact h,fun hneg => ?_⟩
  rw [hneg,add_neg_cancel,zero_mul] at h
  exact h

end QuadraticTwists.Hilbert.Hecke
