import Manin.RelativeCorrection
import Manin.RelativeDetect
import Mathlib.Tactic.Choose

/-! Lemma 9.1. Choose all scalar corrections at the same boundary
component. A single differential then works over the complement
of the zero set of one nonzero character sum. -/

namespace Manin

variable {T U I K : Type*} [CommGroup T] [Field K] [CharZero K] [Fintype I]

theorem relative_select (act : U → T → U) (π : U → T)
    (h1 : ∀ u, act u 1 = u) (hmul : ∀ u a b, act (act u a) b = act u (a*b))
    (hπ : ∀ u a, π (act u a) = π u * a)
    (χ : I → T →* K) (hχ : Function.Injective χ)
    (half : U → U) (m : I → K → ℕ) (F : I → K → U → K)
    (hp : ∃ j, ∀ c, 0 < m j c)
    (hne : ∀ i c, 0 < m i c → ∃ u, F i c u ≠ 0)
    (hwt : ∀ i c, 0 < m i c → ∀ u b, F i c (act u b) = χ i b * F i c u)
    (hdeg : ∀ i c, 0 < m i c → ∀ u, F i c (half u) = (2 : K)^(m i c) * F i c u)
    (hdrop : ∀ i c, 0 < m i c → ∀ b, (∀ u, F i c u = b * χ i (π u)) → m i (c+b) < m i c)
    {M : Submodule K ({u // π u = 1} → K)}
    (h : I → K → M) (hr : ∀ i c, 0 < m i c → ∀ z, (h i c).val z = F i c z.val)
    (test : Set (M →ₗ[K] K)) (hone : (1 : {u // π u = 1} → K) ∈ M)
    (hz : ∀ D ∈ test, D ⟨1,hone⟩ = 0)
    (hd : ∀ f : M, (¬ ∃ b, ∀ z, f.val z = b) → ∃ D ∈ test, D f ≠ 0) :
    ∃ (c : I → K) (d : ℕ) (D : M →ₗ[K] K), 0 < d ∧
      (∀ i, m i (c i) ≤ m i 0) ∧ (∀ i, m i (c i) ≤ d) ∧ D ∈ test ∧
      let top := Finset.univ.filter fun i => m i (c i) = d
      let H := fun i => h i (c i)
      top.Nonempty ∧ relativeQ top χ H D ≠ 0 ∧ relativeLeading top χ H ≠ 0 ∧
        ∀ b, relativeQ top χ H D b ≠ 0 → D (relativeLeading top χ H b) ≠ 0 ∧
          ∃ z z' : {u // π u = 1},
            (∑ i ∈ top, F i (c i) (act z.val b)) ≠ ∑ i ∈ top, F i (c i) (act z'.val b) := by
  classical
  choose c hc hnc using fun i => relative_correction act π h1 hmul hπ (χ i)
    half (m i) (F i) (hne i) (hwt i) (hdeg i) (hdrop i)
  obtain ⟨j,hj⟩ := hp
  have htest (i : I) (_ : i ∈ Finset.univ) (hi : 0 < m i (c i)) :
      ∃ D ∈ test, D (h i (c i)) ≠ 0 := by
    apply hd
    rintro ⟨b,hb⟩
    exact hnc i hi ⟨b,fun z => (hr i _ hi z).symm.trans (hb z)⟩
  obtain ⟨d,D,_,hpos,hmax,hD,_,_,htop,hq,_,hlead,hvar⟩ :=
    relative_detect Finset.univ (fun i => m i (c i)) χ (fun i => h i (c i)) hχ.injOn
      ⟨j,Finset.mem_univ _,hj _⟩ test hone hz htest
  refine ⟨c,d,D,hpos,hc,fun i => hmax i (Finset.mem_univ _),hD,htop,hq,hlead,?_⟩
  intro b hb
  obtain ⟨hdiff,z,z',hzz⟩ := hvar b hb
  let top := Finset.univ.filter fun i => m i (c i) = d
  have he (w : {u // π u = 1}) :
      (∑ i ∈ top, F i (c i) (act w.val b)) =
        ∑ i ∈ top, χ i b * (h i (c i)).val w := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := hpos.trans_le (Finset.mem_filter.mp hi).2.ge
    rw [hwt i _ hi',hr i _ hi']
  exact ⟨hdiff,z,z',fun e => hzz ((he z).symm.trans (e.trans (he z')))⟩

end Manin
