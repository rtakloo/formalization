import Manin.RelativeSelect
import Manin.RelativeExact

/-! Lemma 9.1. At one component compare the order of the actual sum
with the largest corrected order and retain the same differential.
All local hypotheses below concern individual weight components. -/

namespace Manin

variable {T U I K : Type*} [CommGroup T] [Field K] [CharZero K] [Fintype I]
    {W R L B S : Type*} [AddCommGroup W] [CommRing R] [CommRing L]
    [CommRing B] [Algebra K B] [CommRing S]

noncomputable def relativePolynomialValue (χ : I → B) (c : I → K) : B :=
  ∑ i, algebraMap K B (c i) * χ i

theorem relative_pole (act : U → T → U) (π : U → T)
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
    (hd : ∀ f : M, (¬ ∃ b, ∀ z, f.val z = b) → ∃ D ∈ test, D f ≠ 0)
    (f mon : I → B) {ι : R →+* B} {ρ : R →+* L} {x : R}
    (hi : Function.Injective ι) (hx : ρ x = 0)
    (A : I → K → R) (ha : ∀ i c, ι (A i c) =
      (ι x) ^ m i c * (f i - algebraMap K B c * mon i))
    (e : L →+* S) (u : ℕ → Sˣ) (incl : W →+ S) (hincl : Function.Injective incl)
    (ev : W →+ (T → M)) (H : I → K → W)
    (htop : ∀ i c, 0 < m i c → e (ρ (A i c)) = (u (m i c) : S) * incl (H i c))
    (hval : ∀ i c, 0 < m i c → ∀ b z, (ev (H i c) b).val z = F i c (act z.val b)) :
    ∃ (c : I → K) (d : ℕ) (D : M →ₗ[K] K), 0 < d ∧
      (∀ i, m i (c i) ≤ d) ∧ D ∈ test ∧
      let top := Finset.univ.filter fun i => m i (c i) = d
      let lead := ∑ i ∈ top, H i (c i)
      let g := (∑ i, f i) - relativePolynomialValue mon c
      let Q := relativeQ top χ (fun i => h i (c i)) D
      top.Nonempty ∧ Q ≠ 0 ∧
      (∃ C : R, ι C = (ι x)^d * g ∧ e (ρ C) = (u d : S) * incl lead ∧ ρ C ≠ 0) ∧
      (ι x)^(d - 1) * g ∉ Set.range ι ∧
      ∀ b, D (ev lead b) = Q b ∧
        (Q b ≠ 0 → ∃ z z', (ev lead b).val z ≠ (ev lead b).val z') := by
  obtain ⟨c,d,D,hpos,_,hmax,hD,ht,hq,hne,hvar⟩ :=
    relative_select act π h1 hmul hπ χ hχ half m F hp hne hwt hdeg hdrop h hr test hone hz hd
  let g := fun i => f i - algebraMap K B (c i) * mon i
  let top := Finset.univ.filter fun i => m i (c i) = d
  have hv (i : I) (hi' : m i (c i) = d) (b : T) :
      ev (H i (c i)) b = χ i b • h i (c i) := by
    have hm : 0 < m i (c i) := hi'.symm ▸ hpos
    apply Subtype.ext
    funext z
    change (ev (H i (c i)) b).val z = χ i b * (h i (c i)).val z
    rw [hval i _ hm,hwt i _ hm,hr i _ hm]
  have hu (i : I) (hi' : m i (c i) = d) :
      e (ρ (A i (c i))) = (u d : S) * incl (H i (c i)) := by
    rw [htop i _ (hi'.symm ▸ hpos),hi']
  obtain ⟨hev,hr',hno⟩ := relative_exact_order hi hx hpos (m := fun i => m i (c i)) hmax
    g (fun i => A i (c i)) (fun i => ha i _) e (u d) incl hincl ev
    (fun i => H i (c i)) χ (fun i => h i (c i)) hu hv hne
  have hg : (∑ i, g i) = (∑ i, f i) - relativePolynomialValue mon c :=
    Finset.sum_sub_distrib
  rw [hg] at hr' hno
  refine ⟨c,d,D,hpos,hmax,hD,ht,hq,hr',hno,fun b => ?_⟩
  constructor
  · rw [hev,relative_differential]
  · intro hb
    obtain ⟨_,z,z',hne'⟩ := hvar b hb
    have he (w : {u // π u = 1}) : (ev (∑ i ∈ top, H i (c i)) b).val w =
        ∑ i ∈ top, F i (c i) (act w.val b) := by
      rw [map_sum,Finset.sum_apply,Submodule.coe_sum,Finset.sum_apply]
      exact Finset.sum_congr rfl fun i hmem =>
        hval i _ (hpos.trans_le (Finset.mem_filter.mp hmem).2.ge) b w
    exact ⟨z,z',fun eq => hne' ((he z).symm.trans (eq.trans (he z')))⟩

end Manin
