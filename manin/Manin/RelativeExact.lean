import Manin.RelativeOrder
import Manin.RelativeVariation

/-! Lemma 9.1. Compare in the function field of the punctured
normal bundle. Only regular leading forms are evaluated on points. -/

namespace Manin

variable {I T K M W R L B S : Type*} [Fintype I] [CommGroup T] [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup W]
    [CommRing R] [CommRing L] [CommRing B] [CommRing S]

theorem relative_exact_order {ι : R →+* B} {ρ : R →+* L} {x : R} {d : ℕ}
    (hi : Function.Injective ι) (hx : ρ x = 0) (hd : 0 < d)
    {m : I → ℕ} (hmax : ∀ i, m i ≤ d) (g : I → B) (A : I → R)
    (ha : ∀ i, ι (A i) = (ι x) ^ m i * g i)
    (e : L →+* S) (u : Sˣ) (incl : W →+ S) (hincl : Function.Injective incl)
    (ev : W →+ (T → M)) (H : I → W) (χ : I → T →* K) (h : I → M)
    (htop : ∀ i, m i = d → e (ρ (A i)) = (u : S) * incl (H i))
    (hval : ∀ i, m i = d → ∀ b, ev (H i) b = χ i b • h i)
    (hn : relativeLeading (Finset.univ.filter (fun i => m i = d)) χ h ≠ 0) :
    let top := Finset.univ.filter fun i => m i = d
    ev (∑ i ∈ top, H i) = relativeLeading top χ h ∧
      (∃ C : R, ι C = (ι x) ^ d * (∑ i, g i) ∧
        e (ρ C) = (u : S) * incl (∑ i ∈ top, H i) ∧ ρ C ≠ 0) ∧
      (ι x) ^ (d - 1) * (∑ i, g i) ∉ Set.range ι := by
  let top := Finset.univ.filter fun i => m i = d
  let D := fun i => x ^ (d - m i) * A i
  have hrep (i : I) (_ : i ∈ Finset.univ) : ι (D i) = (ι x) ^ d * g i := by
    unfold D
    rw [map_mul,map_pow,ha,← mul_assoc,← pow_add,Nat.sub_add_cancel (hmax i)]
  have hlo (i : I) (_ : i ∈ Finset.univ) (hne : i ∉ top) : ρ (D i) = 0 := by
    have hlt : m i < d := lt_of_le_of_ne (hmax i)
      (fun he => hne (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
    exact (relative_order_lower hlt hx (ha i)).2
  have ht (i : I) (hi' : i ∈ top) : e (ρ (D i)) = (u : S) * incl (H i) := by
    have he := (Finset.mem_filter.mp hi').2
    simpa only [D,he,Nat.sub_self,pow_zero,one_mul] using htop i he
  have hev : ev (∑ i ∈ top, H i) = relativeLeading top χ h := by
    funext b
    rw [map_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i hmem => hval i (Finset.mem_filter.mp hmem).2 b
  have hne : (∑ i ∈ top, incl (H i)) ≠ 0 := by
    rw [← map_sum]
    intro hzero
    have hz := hincl (hzero.trans (map_zero incl).symm)
    exact hn (hev.symm.trans (by rw [hz,map_zero]))
  obtain ⟨hr,hs,hres,hno⟩ := relative_order_sum_unit e u hi hx hd (Finset.subset_univ top)
    hrep hlo (a := fun i => incl (H i)) ht hne
  exact ⟨hev,⟨_,hr,by rw [map_sum incl]; exact hs,hres⟩,hno⟩

end Manin
