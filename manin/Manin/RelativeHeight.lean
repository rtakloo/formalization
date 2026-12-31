import Manin.GroupHeight
import Manin.RelativeTransport

/-! Conclusion of (S). Restrict the ambient metric ratios along the
continuous homomorphism from the mixed group. Projection acts on the
vectors multiplying the logarithms, leaving the positive ratios intact.
The lattice identities are imposed only on the rational points. -/

namespace Manin
open Set

variable {G K A W V : Type*} [Group G] [Group K] [TopologicalSpace G] [TopologicalSpace K]
    [TopologicalSpace A] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : K → W} {ξ : K → A}

/-- The ratio law for all ambient translates can be based at any family
of points, in particular the image of the rational lattice. -/
theorem relative_ratios_at_points {P : Type*} (r : P → K)
    (hr : LocalMetricRatios (fun k (_ : Unit) => u k) (fun k _ => ξ k)) :
    LocalMetricRatios (fun k x => u (r x * k)) (fun k x => ξ (r x * k)) := by
  intro L hL
  obtain ⟨n,v,ρ,hρ,hp,h1,hd⟩ := hr L hL
  refine ⟨n,v,ρ,hρ,hp,h1,?_⟩
  intro k hk g x
  simpa only [mul_assoc] using hd k hk (r x * g) ()

/-- Compact subsets have compact image, so the finite list of ratios
can be chosen on the ambient side before pulling it back. -/
theorem relative_metric_ratios {P : Type*} {h : K → P → W} {orbit : K → P → A}
    (j : G →* K) (hj : Continuous j) (pr : W →L[ℝ] V) (hr : LocalMetricRatios h orbit) :
    LocalMetricRatios (fun g x => pr (h (j g) x)) (fun g x => orbit (j g) x) := by
  intro L hL
  obtain ⟨n,v,ρ,hρ,hp,h1,hd⟩ := hr (j '' L) (hL.image hj)
  refine ⟨n,fun i => pr (v i),fun i z => ρ i (j z.1,z.2),
    fun i => (hρ i).comp ((hj.comp continuous_fst).prodMk continuous_snd),
    fun i z => hp i (j z.1,z.2),?_,?_⟩
  · intro i y
    simpa only [map_one] using h1 i y
  · intro k hk g x
    change pr (h (j (g*k)) x) - pr (h (j g) x) =
      ∑ i, Real.log (ρ i (j k, orbit (j g) x)) • pr (v i)
    rw [map_mul, ← map_sub, hd (j k) (mem_image_of_mem j hk) (j g) x, map_sum]
    exact Finset.sum_congr rfl fun _ _ => map_smul pr _ _

/-- The ambient orbit map is continuous by evaluating the action at the identity. -/
theorem relative_orbit_continuous {act : K × A → A} (ha : Continuous act)
    (he : ∀ g h, ξ (g*h) = act (h,ξ g)) : Continuous ξ := by
  have h : ξ = fun k => act (k,ξ 1) := by
    funext k
    simpa only [one_mul] using he 1 k
  rw [h]
  exact ha.comp (continuous_id.prodMk continuous_const)

/-- Restrict the right action on the compactification to the mixed group. -/
theorem relative_action {act : K × A → A} (j : G →* K) (hj : Continuous j)
    (ha : Continuous act) (h1 : ∀ y, act (1,y) = y)
    (he : ∀ g h, ξ (g*h) = act (h,ξ g)) :
    Continuous (fun z : G × A => act (j z.1,z.2)) ∧
    (∀ y, act (j 1,y) = y) ∧ (∀ g h, ξ (j (g*h)) = act (j h,ξ (j g))) := by
  refine ⟨ha.comp ((hj.comp continuous_fst).prodMk continuous_snd),?_,?_⟩
  · intro y
    rw [map_one,h1]
  · intro g h
    rw [map_mul,he]

variable [MeasurableSpace A] [MeasurableSpace V] {Γ : Subgroup G}
    {D : CountingData Γ A V}

theorem relative_groupHeight {κ : V →L[ℝ] ℝ} (j : G →* K) (hj : Continuous j)
    (pr : W →L[ℝ] V)
    (hr : LocalMetricRatios (fun k (γ : Γ) => u (j (γ : G) * k))
      (fun k γ => ξ (j (γ : G) * k)))
    (hξ : Continuous ξ)
    (hκ : ∀ γ : Γ, κ (pr (u (j (γ : G)))) = Real.log (D.height γ))
    (hu : ∀ γ : Γ, pr (u (j (γ : G))) = D.multiheight γ)
    (hx : ∀ γ : Γ, ξ (j (γ : G)) = D.adelic γ) :
    GroupHeight D κ (fun g => pr (u (j g))) (fun g => ξ (j g)) := by
  refine ⟨fun γ => ?_,hu,hx,hξ.comp hj,?_⟩
  · rw [← hu γ,hκ]
  · simpa only [map_mul] using relative_metric_ratios j hj pr hr

/-- In split coordinates the rational torus label forces the logarithmic
coordinate to vanish. Thus the full pairing computes the projected height. -/
theorem relative_groupHeight_chart {T N H L : Type*} [Group T] {Δ : Subgroup T}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {w : T × N → W} {q : T → H × L}
    (j : G →* K) (hj : Continuous j) (e : W ≃L[ℝ] V × L) (κ : W →L[ℝ] ℝ)
    (hr : LocalMetricRatios (fun k (γ : Γ) => u (j (γ : G) * k))
      (fun k γ => ξ (j (γ : G) * k)))
    (hξ : Continuous ξ) (r : Γ → Δ × N)
    (hcoord : ∀ γ : Γ, u (j (γ : G)) = w (torusBase (r γ)))
    (hinv : ∀ (δ : Δ) g, q (δ • g) = q g)
    (hrel : ∀ z : T × N, (q z.1).2 = (e (w z)).2) (h1 : (q 1).2 = 0)
    (hκ : ∀ γ : Γ, κ (u (j (γ : G))) = Real.log (D.height γ))
    (hu : ∀ γ : Γ, (e (u (j (γ : G)))).1 = D.multiheight γ)
    (hx : ∀ γ : Γ, ξ (j (γ : G)) = D.adelic γ) :
    GroupHeight D (κ.comp (e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ V L)))
      (fun g => (e (u (j g))).1) (fun g => ξ (j g)) := by
  refine relative_groupHeight j hj ((ContinuousLinearMap.fst ℝ V L).comp
    e.toContinuousLinearMap) hr hξ ?_ hu hx
  intro γ
  rw [← hκ γ, hcoord γ]
  exact relative_pairing e κ hinv hrel h1 (r γ)

end Manin
