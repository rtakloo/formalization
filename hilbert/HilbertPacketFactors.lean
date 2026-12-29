import HilbertFiniteSplit
import HilbertOriginalHaar

/-! §24. Separate the actual exceptional factors from the good
coordinates in the finite cylinder. A place indexed at exponent zero
is still retained in the product. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
    {S : Set (Ideal (𝓞 F))} {K : ℝ}
    (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (b : ∀ v : E, (L v.val v.property).D.G → ℂ)
    (c : ∀ j : Places S K, ProjectiveAt (goodPlace j) → ℂ)

def purePacket (x : FinitePGL F) : ℂ :=
  (∏ v : E, b v (originalEquiv v.val (L v.val v.property) (x v.val))) *
    ∏ j, c j ((pglAtHomeo (goodPlace j)).symm (x (goodPlace j)))

variable (bad : ∀ w : FinitePlace F, w ∈ E ↔ w.maximalIdeal.asIdeal ∈ S)

include bad in
theorem packet_good_out (j : Places S K) : goodPlace j ∉ E :=
  fun h => disjoint_left.mp (good_disjoint E (fun w hw => (bad w).mp hw) K)
    h (mem_image.mpr ⟨j,mem_univ _,rfl⟩)

include bad in
theorem packet_prod (K : ℝ) (a : FinitePlace F → ℂ) :
    (∏ w ∈ packetPlaces E S K, a w) =
      (∏ v : E, a v.val) * ∏ j : Places S K, a (goodPlace j) := by
  rw [packetPlaces,prod_union (good_disjoint E (fun w hw => (bad w).mp hw) K),
    prod_image good_inj.injOn,prod_coe_sort]

include bad in
theorem packet_factors (hb : ∀ v, Continuous (b v)) (hc : ∀ j, Continuous (c j)) :
    ∃ a : ∀ w : FinitePlace F, LocalPGL (fieldAt w) → ℂ,
      (∀ w, Continuous (a w)) ∧
      (∀ v : E, a v.val = b v ∘ originalEquiv v.val (L v.val v.property)) ∧
      (∀ j, a (goodPlace j) = c j ∘ (pglAtHomeo (goodPlace j)).symm) := by
  have aux (w : FinitePlace F) : ∃ f : LocalPGL (fieldAt w) → ℂ, Continuous f ∧
      (∀ hw : w ∈ E, f = b ⟨w,hw⟩ ∘ originalEquiv w (L w hw)) ∧
      (∀ j : Places S K, ∀ h : goodPlace j = w,
        f = h ▸ (c j ∘ (pglAtHomeo (goodPlace j)).symm)) := by
    by_cases hg : ∃ j : Places S K, goodPlace j = w
    · obtain ⟨j,rfl⟩ := hg
      refine ⟨_,(hc j).comp (pglAtHomeo (goodPlace j)).symm.continuous,?_,?_⟩
      · intro hw
        exact (packet_good_out E bad j hw).elim
      intro k he
      obtain rfl := good_inj he
      rfl
    by_cases hw : w ∈ E
    · exact ⟨_,(hb ⟨w,hw⟩).comp (originalEquiv w (L w hw)).continuous,
        fun _ => rfl,fun j he => (hg ⟨j,he⟩).elim⟩
    exact ⟨fun _ => 1,continuous_const,fun h => (hw h).elim,fun j he => (hg ⟨j,he⟩).elim⟩
  choose a ha he hg using aux
  exact ⟨a,ha,fun v => he _ v.property,fun j => hg _ j rfl⟩

theorem packet_bad_test (r : Places S K → ℕ) (v : E) :
    pglFactor r E (originalTests E τ L) v.val =
      originalAt v.val (L v.val v.property) ∘ (pglAtHomeo v.val).symm := by
  rw [pglFactor,if_pos v.property]
  exact congrArg (fun f => f ∘ (pglAtHomeo v.val).symm)
    (show (originalTests E τ L).test v.val = _ from dif_pos v.property)

include bad in
theorem packet_good_test (r : Places S K → ℕ) (j : Places S K) :
    pglFactor r E (originalTests E τ L) (goodPlace j) = pglShell (goodPlace j) (r j) := by
  have h : ∃ q : Places S K, goodPlace q = goodPlace j := ⟨j,rfl⟩
  rw [pglFactor,if_neg (packet_good_out E bad j),dif_pos h,good_inj h.choose_spec]

end QuadraticTwists.Hilbert.Hecke
