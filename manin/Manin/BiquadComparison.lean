import Manin.BiquadRestriction
import Manin.BiquadGlobalKernel

/-! Example 9.3. Compute the number of classes on the global
boundary kernel with zero restriction at each member of a family
of local Galois groups. The comparison uses the actual restrictions,
not an equality of cardinalities assumed in advance. -/
namespace Manin
open scoped Classical

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (q : G →* Multiplicative BiquadFour) (hq : IsLocallyConstant q)
    (hs : Function.Surjective q)
    {S P : Type*} [MulAction (Multiplicative BiquadFour) S] [AddCommGroup P]
    [NoZeroSMulDivisors ℤ P] (D : BiquadSequence S P)
    {I : Type*} {L : I → Type*} [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
    [∀ i, CompactSpace (L i)] (p : ∀ i, L i →* G) (hp : ∀ i, Continuous (p i))

def biquadVanishing : Set (biquadGaloisKernel q D) :=
  {a | ∀ i, biquadRestriction q (p i) (hp i) a.val =
      Quotient.mk (biquadGaloisClasses (q.comp (p i))) (biquadZeroTwo (q.comp (p i)))}

variable (C : I → AddSubgroup BiquadFour)
    (hC : ∀ i t, t ∈ C i ↔ ∃ g, (q (p i g)).toAdd = t)

include hs hq hC in
theorem biquad_vanishing_iff (a : Quotient biquadHTwoClasses) :
    biquadGlobalEquiv q hq hs D a ∈ biquadVanishing q D p hp ↔ a ∈ biquadHTwoLocalKernel C :=
  biquad_restriction_iff q hq p hp C hC a

include hs hq hC in
theorem biquad_vanishing_card :
    Nat.card (biquadVanishing q D p hp) = if ∃ i, C i = ⊤ then 1 else 2 := by
  let e : biquadHTwoLocalKernel C ≃ biquadVanishing q D p hp :=
    (biquadGlobalEquiv q hq hs D).subtypeEquiv
      (fun a => (biquad_vanishing_iff q hq hs D p hp C hC a).symm)
  exact (Nat.card_congr e).symm.trans (biquad_h_two_kernel_card C)

end Manin
