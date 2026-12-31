import Manin.RelativeSmooth
import Manin.RelativeCancel

/-! Lemma 9.1. Derive the order drop by comparing the signed degree
and the leading form of each individual character. -/

namespace Manin
universe u
variable {T I : Type*} {U K Y E : Type u} [CommGroup T] [Field K] [CharZero K]
    [IsAlgClosed K] [Fintype I] {W R L B S : Type*} [AddCommGroup W]
    [CommRing R] [CommRing L] [Field B] [Algebra K B] [CommRing S]
    [Module K W] [Algebra K L] [Algebra K R] [Algebra K S]

theorem relative_character_pole (act : U → T → U) (π : U → T)
    (h1 : ∀ u, act u 1 = u) (hmul : ∀ u a b, act (act u a) b = act u (a*b))
    (hπ : ∀ u a, π (act u a) = π u * a)
    (χ : I → T →* K) (hχ : Function.Injective χ)
    (half : U → U) (m : I → K → ℕ) (H : I → K → W)
    (eval : W →ₗ[K] (U → K)) (hfaith : Function.Injective eval)
    (hp : ∃ j, ∀ c, 0 < m j c)
    (hwt : ∀ i c, 0 < m i c → ∀ u b, eval (H i c) (act u b) = χ i b * eval (H i c) u)
    (hdeg : ∀ i c, 0 < m i c → ∀ u, eval (H i c) (half u) = (2 : K)^(m i c) * eval (H i c) u)
    {M : Submodule K ({u // π u = 1} → K)}
    (hone : (1 : {u // π u = 1} → K) ∈ M)
    (O : Subalgebra K (Y → K)) [IsDomain O] [Algebra.FormallySmooth K O]
    (j : Y → {u // π u = 1}) (res : M →ₗ[K] O.toSubmodule)
    (hrestrict : ∀ f y, (res f).val y = f.val (j y))
    (hinj : Function.Injective res)
    [Field E] [CharZero E] [Algebra K E] [Algebra O E] [IsScalarTower K O E]
    (hO : Function.Injective (algebraMap O E)) (hfg : (⊤ : IntermediateField K E).FG)
    (f mon : I → B) {ι : R →ₐ[K] B} {ρ : R →ₐ[K] L} {x : R}
    (hi : Function.Injective ι) (hx : ρ x = 0) (hxn : ι x ≠ 0)
    (A : I → K → R) (ha : ∀ i c, ι (A i c) =
      (ι x) ^ m i c * (f i - algebraMap K B c * mon i))
    (hn : ∀ i c, 0 < m i c → ρ (A i c) ≠ 0)
    (e : L →ₐ[K] S) (he : Function.Injective e)
    (u : ℕ → Sˣ) (incl : W →ₗ[K] S) (hincl : Function.Injective incl)
    (ev : W →+ (T → M))
    (htop : ∀ i c, 0 < m i c → e (ρ (A i c)) = (u (m i c) : S) * incl (H i c))
    (hval : ∀ w b z, (ev w b).val z = eval w (act z.val b))
    (J : I → W) (n p : I → ℕ) (P : I → R)
    (hj : ∀ i v, eval (J i) v = χ i (π v))
    (hscale : ∀ i v, (2 : K)^(n i) * eval (J i) (half v) = (2 : K)^(p i) * eval (J i) v)
    (hpull : ∀ i, (ι x)^(n i) * ι (P i) = (ι x)^(p i) * mon i)
    (hmon : ∀ i, n i < p i → e (ρ (P i)) = (u (p i - n i) : S) * incl (J i)) :
    ∃ (c : I → K) (d : ℕ) (D : M →ₗ[K] K), 0 < d ∧
      (∀ i, m i (c i) ≤ d) ∧ (∃ y δ, D = (relativeTangentAt O y δ).comp res) ∧
      let top := Finset.univ.filter fun i => m i (c i) = d
      let lead := ∑ i ∈ top, H i (c i)
      let g := (∑ i, f i) - relativePolynomialValue mon c
      let Q := relativeQ top χ (fun i => ev (H i (c i)) 1) D
      top.Nonempty ∧ Q ≠ 0 ∧
      (∃ C : R, ι C = (ι x)^d * g ∧ e (ρ C) = (u d : S) * incl lead ∧ ρ C ≠ 0) ∧
      (ι x)^(d - 1) * g ∉ Set.range ι ∧
      ∀ b, D (ev lead b) = Q b ∧
        (Q b ≠ 0 → ∃ z z', (ev lead b).val z ≠ (ev lead b).val z') := by
  have hne (i : I) (c : K) (hm : 0 < m i c) : ∃ v, eval (H i c) v ≠ 0 := by
    apply not_forall.mp
    intro hzero
    have h : H i c = 0 := hfaith ((funext hzero).trans (map_zero eval).symm)
    apply hn i c hm
    apply he
    rw [htop i c hm,h,map_zero,mul_zero,map_zero]
  have hdrop (i : I) (c : K) (hm : 0 < m i c) (b : K)
      (hb : ∀ v, eval (H i c) v = b * χ i (π v)) : m i (c+b) < m i c := by
    refine relative_drop_from_forms ι hi ρ x hxn (m i) (A i) (f i) (mon i) (ha i)
      (hn i) e he incl u eval hfaith half (H i) (htop i) (hne i) (hdeg i)
      (J i) (n i) (p i) (P i) (hscale i) (hpull i) (hmon i) c hm b ?_
    intro v
    rw [hj,hb]
  exact relative_smooth_pole act π h1 hmul hπ χ hχ half m (fun i c => eval (H i c))
    hp hne hwt hdeg hdrop (fun i c => ev (H i c) 1)
    (fun i c _ z => by rw [hval,h1]) hone O j res hrestrict hinj hO hfg f mon
    (ι := ι.toRingHom) (ρ := ρ.toRingHom) hi hx A ha e.toRingHom u incl.toAddMonoidHom
    hincl ev H htop (fun i c _ => hval (H i c))

end Manin
