import Manin.RelativePole
import Manin.RelativeOpen

/-! Lemma 9.1. The differential is the restriction of a genuine
point derivation on a smooth affine open of the identity fiber. -/

namespace Manin
universe u
variable {T I : Type*} {U K Y E : Type u} [CommGroup T] [Field K] [CharZero K]
    [IsAlgClosed K] [Fintype I] {W R L B S : Type*} [AddCommGroup W]
    [CommRing R] [CommRing L] [CommRing B] [Algebra K B] [CommRing S]

theorem relative_smooth_pole (act : U → T → U) (π : U → T)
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
    (hone : (1 : {u // π u = 1} → K) ∈ M)
    (O : Subalgebra K (Y → K)) [IsDomain O] [Algebra.FormallySmooth K O]
    (j : Y → {u // π u = 1}) (res : M →ₗ[K] O.toSubmodule)
    (hrestrict : ∀ f y, (res f).val y = f.val (j y))
    (hinj : Function.Injective res)
    [Field E] [CharZero E] [Algebra K E] [Algebra O E] [IsScalarTower K O E]
    (hO : Function.Injective (algebraMap O E)) (hfg : (⊤ : IntermediateField K E).FG)
    (f mon : I → B) {ι : R →+* B} {ρ : R →+* L} {x : R}
    (hi : Function.Injective ι) (hx : ρ x = 0)
    (A : I → K → R) (ha : ∀ i c, ι (A i c) =
      (ι x) ^ m i c * (f i - algebraMap K B c * mon i))
    (e : L →+* S) (u : ℕ → Sˣ) (incl : W →+ S) (hincl : Function.Injective incl)
    (ev : W →+ (T → M)) (H : I → K → W)
    (htop : ∀ i c, 0 < m i c → e (ρ (A i c)) = (u (m i c) : S) * incl (H i c))
    (hval : ∀ i c, 0 < m i c → ∀ b z, (ev (H i c) b).val z = F i c (act z.val b)) :
    ∃ (c : I → K) (d : ℕ) (D : M →ₗ[K] K), 0 < d ∧
      (∀ i, m i (c i) ≤ d) ∧ (∃ y δ, D = (relativeTangentAt O y δ).comp res) ∧
      let top := Finset.univ.filter fun i => m i (c i) = d
      let lead := ∑ i ∈ top, H i (c i)
      let g := (∑ i, f i) - relativePolynomialValue mon c
      let Q := relativeQ top χ (fun i => h i (c i)) D
      top.Nonempty ∧ Q ≠ 0 ∧
      (∃ C : R, ι C = (ι x)^d * g ∧ e (ρ C) = (u d : S) * incl lead ∧ ρ C ≠ 0) ∧
      (ι x)^(d - 1) * g ∉ Set.range ι ∧
      ∀ b, D (ev lead b) = Q b ∧
        (Q b ≠ 0 → ∃ z z', (ev lead b).val z ≠ (ev lead b).val z') := by
  have hres : res ⟨1,hone⟩ = ⟨1,O.one_mem⟩ :=
    Subtype.ext (funext (hrestrict ⟨1,hone⟩))
  obtain ⟨c,d,D,hd,hmax,hD,htail⟩ := relative_pole act π h1 hmul hπ χ hχ half m F hp hne hwt hdeg hdrop h hr
    (relativeOpenTests O res) hone (relative_open_one O res hres)
    (relative_open_detect O res hres hinj hO hfg) f mon hi hx A ha e u incl hincl ev H htop hval
  obtain ⟨d₀,⟨y,δ,hy⟩,he⟩ := hD
  exact ⟨c,d,D,hd,hmax,⟨y,δ,he.symm.trans (congrArg (fun L => LinearMap.comp L res) hy)⟩,htail⟩

end Manin
