import Manin.BigEscape
import Manin.BigTail

/-! Theorem 10.1, Step 2. X indexes rational points of W and Y
indexes the fibers meeting W. Use a finite height ball and a fixed
packing neighborhood. The two fiber estimates and the full volume
estimate correspond to Propositions 11.1 and 11.2. -/
namespace Manin
open MeasureTheory Filter Topology Asymptotics

variable {G X Z Y : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Z]
    [MeasurableSpace G] [MeasurableMul G] [DecidableEq Y] [Nonempty Y]
    (i : X → G) (q : X → Y) (j : Y → Z) (π : G → Z)
    (r : Z → G → Z) (Ω : Set G) (μ : Measure G) [μ.IsMulLeftInvariant]
    (A : ℝ → Finset X) (V : ℝ → Set G) {a L K : ℝ} {b : ℕ}
    (c : Y → ℝ) (W : Y → ℝ → ℝ)

theorem big_count_asymptotic
    (hr : Continuous (Function.uncurry r))
    (he : ∀ x k, r (π (i x * k)) k = j (q x))
    (hj : ∀ C : Set Z, IsCompact C → (j ⁻¹' C).Finite)
    (hk : IsCompact (closure Ω)) (hm : MeasurableSet Ω)
    (hf : μ Ω ≠ ⊤) (hp : 0 < μ.real Ω)
    (hd : Pairwise fun x y => Disjoint (bigPackingTranslate i Ω x) (bigPackingTranslate i Ω y))
    (hK : 0 < K) (hA : ∀ᶠ B in atTop, ∀ x ∈ A B, ∀ k ∈ Ω, i x * k ∈ V (K*B))
    (hfin : ∀ᶠ B in atTop, μ (V B) ≠ ⊤)
    (hL : 0 < L) (hV : Tendsto (fun B => μ.real (V B) / bigScale a b B) atTop (𝓝 L))
    (ht : BigProjectedTight μ π V)
    (hc : ∀ y, 0 < c y)
    (hW : ∀ y, Tendsto (fun B => W y B / bigScale a b B) atTop (𝓝 (c y)))
    (hN : ∀ y, Tendsto (fun B => ((A B).filter fun x => q x = y).card / W y B)
      atTop (𝓝 1)) :
    Summable c ∧ 0 < ∑' y, c y ∧
      (fun B => ((A B).card : ℝ)) ~[atTop] (fun B => (∑' y, c y) * bigScale a b B) := by
  have hs : ∀ᶠ B : ℝ in atTop, 0 < bigScale a b B :=
    (eventually_gt_atTop _).mono fun _ => big_scale_pos a b
  have hK' : Tendsto (fun B : ℝ => K*B) atTop atTop := tendsto_id.const_mul_atTop hK
  have hu := big_escape_bound i q j π r hr he hj Ω hk μ A (bigScale a b) (fun B => V (K*B))
    (hK'.eventually hfin) hs hA (big_tail_scale μ π V hK hL hV ht) hm hf hp hd
  have hy (y : Y) :
      Tendsto (fun B => bigFiberCount A q (bigScale a b) B y) atTop (𝓝 (c y)) := by
    have h := (hN y).mul (hW y)
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [(hW y).eventually (lt_mem_nhds (hc y))] with B hB
    have hw : W y B ≠ 0 := by
      intro hzero
      rw [hzero,zero_div] at hB
      exact (lt_irrefl _) hB
    exact div_mul_div_cancel₀ hw
  obtain ⟨hsc,hpc,_,hl⟩ := big_count A q (bigScale a b) hs hu c hc hy
  exact ⟨hsc,hpc,(isEquivalent_iff_tendsto_one
    (hs.mono fun _ h => (mul_pos hpc h).ne')).mpr hl⟩

end Manin
