import HilbertHarmonicTwistedRoots
import HilbertHarmonicIncompleteEuler

/-! §22, v1 line 5097. Fix one choice of Satake parameter on each
spherical class, independent of the finite set where factors are removed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 220000
section
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
  {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
  (A : MixedFamily w L) (i : L.D.Ω)
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
set_option quotPrecheck false
local notation "z" => oldFirst (A.family.table i).table * (Real.sqrt q:ℂ)

theorem harmonic_class_spherical (hs : (A.label i).1 = 0) :
    ∃ u : ℂˣ, ‖(u:ℂ)‖ = 1 ∧ (u:ℂ)+(u:ℂ)⁻¹ = (harmonicEigen w L A i:ℂ) ∧
      harmonicNewRoots w L A i (u:ℂ) (u:ℂ)⁻¹ := by
  obtain ⟨α,β,ha,hm,hb,he⟩ := (harmonic_satake_coordinate w L A i hs).2
  have hn := left_ne_zero_of_mul_eq_one hm
  have hq : 0 < q := by exact_mod_cast zero_lt_one.trans (one_lt_absNorm w.maximalIdeal)
  have hne := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'
  refine ⟨Units.mk0 α hn,ha,?_,?_,?_⟩
  · change α + α⁻¹ = _
    rw [inv_eq_of_mul_eq_one_right hm]
    exact he.symm
  · change α + α⁻¹ = z
    rw [inv_eq_of_mul_eq_one_right hm,oldFirst,if_pos (by omega),hb,
      mul_assoc,inv_mul_cancel₀ hne,mul_one]
  · rw [if_pos hs]
    exact mul_inv_cancel₀ hn

def harmonicClassAlpha : ℂˣ :=
  if hs : (A.label i).1 = 0 then (harmonic_class_spherical w L A i hs).choose else 1

def harmonicClassFirst : ℂ :=
  if (A.label i).1 = 0 then (harmonicClassAlpha w L A i:ℂ) else z

def harmonicClassSecond : ℂ :=
  if (A.label i).1 = 0 then (harmonicClassAlpha w L A i:ℂ)⁻¹ else 0

theorem harmonic_class_roots :
    harmonicNewRoots w L A i (harmonicClassFirst w L A i) (harmonicClassSecond w L A i) := by
  by_cases h : (A.label i).1 = 0
  · rw [harmonicClassFirst,harmonicClassSecond,if_pos h,if_pos h,harmonicClassAlpha,dif_pos h]
    exact (harmonic_class_spherical w L A i h).choose_spec.2.2
  rw [harmonicClassFirst,harmonicClassSecond,if_neg h,if_neg h]
  exact ⟨add_zero _,(mul_zero _).trans (if_neg h).symm⟩

theorem harmonic_class_coordinate {a b : ℂ} (roots : harmonicNewRoots w L A i a b)
    (hs : (A.label i).1 = 0) :
    let u := (harmonicClassAlpha w L A i:ℂ)
    ‖u‖ = 1 ∧ a+b = u+u⁻¹ ∧ a*b = 1 ∧ u+u⁻¹ = (harmonicEigen w L A i:ℂ) := by
  rw [harmonicClassAlpha,dif_pos hs]
  obtain ⟨ha,hb,hc⟩ := (harmonic_class_spherical w L A i hs).choose_spec
  exact ⟨ha,roots.1.trans hc.1.symm,roots.2.trans (if_pos hs),hb⟩
end


section
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
variable (M : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
    (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (J : ∀ w, MixedFamily w (M w)) (x : ∀ w, (M w).D.Ω)
local notation "α" => (fun w => harmonicClassAlpha w (M w) (J w) (x w))
local notation "a" => (fun w => harmonicClassFirst w (M w) (J w) (x w))
local notation "b" => (fun w => harmonicClassSecond w (M w) (J w) (x w))

theorem harmonic_class_ray {c d : P → ℂ} {Z : ℂ → ℂ}
    (roots : ∀ w, harmonicNewRoots w (M w) (J w) (x w) (c w) (d w))
    (ray : harmonicFullRay c d Z) : harmonicFullRay a b Z := by
  obtain ⟨B,h⟩ := ray
  refine ⟨B,fun s hs => ?_⟩
  rw [h s hs]
  refine tprod_congr fun w => ?_
  have hr := harmonic_class_roots w (M w) (J w) (x w)
  exact harmonic_euler_roots w ((roots w).1.trans hr.1.symm) ((roots w).2.trans hr.2.symm) s

theorem harmonic_class_data (T : Finset P)
    (away : ∀ w ∉ T, ((J w).label (x w)).1 = 0)
    (Z : ℂ → ℂ) (hz : Differentiable ℂ Z) (ray : harmonicFullRay a b Z) :
    let L := harmonicIncomplete T a b Z
    (∀ w ∉ T, ‖(α w:ℂ)‖ = 1) ∧
    (∀ w ∉ T, a w + b w = (α w:ℂ)+(α w:ℂ)⁻¹ ∧ a w * b w = 1) ∧
    (∀ w ∈ T, ‖a w‖ ≤ 1 ∧ ‖b w‖ ≤ 1) ∧
    Differentiable ℂ L ∧ MixedEulerRay T α L ∧ omittedEulerLaw T (L (1/2)).re (Z (1/2)) ∧
    (∀ s : ℂ, 0 < s.re → Z s = L s * ∏ w ∈ T, goodEuler w (a w) (b w) s) ∧
    ∀ U : Finset P, T ⊆ U → ∀ s, harmonicIncomplete U a b Z s = L s *
      ∏ w ∈ U \ T, harmonicEulerPoly w (α w) (α w:ℂ)⁻¹ s := by
  intro L
  have root := fun w => harmonic_class_roots w (M w) (J w) (x w)
  have coord := fun w hw => harmonic_class_coordinate w (M w) (J w) (x w) (root w) (away w hw)
  have hg : ∀ w ∉ T, a w + b w = (α w:ℂ)+(α w:ℂ)⁻¹ ∧ a w * b w = 1 :=
    fun w hw => ⟨(coord w hw).2.1,(coord w hw).2.2.1⟩
  obtain ⟨hd,hr,hu,ht,real,restore⟩ := harmonic_incomplete_data T («α» := α)
    (fun w hw => (coord w hw).1) hg (fun w _ => harmonic_new_bounds w (M w) (J w)
      (x w) (root w)) hz ray T (Subset.refl _)
  refine ⟨hu,hg,ht,hd,hr,⟨a,b,ht,?_⟩,restore,fun U h s =>
    harmonic_incomplete_enlarge T hg Z h s⟩
  have he := real (1/2)
  simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at he
  change ((L (1/2)).re : ℂ) = L (1/2) at he
  rw [he]
  exact restore _ (by norm_num)
end


section
variable {F ι : Type} [Field F] [NumberField F] [DecidableEq ι]
    (M : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
      (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (J : ∀ w, MixedFamily w (M w)) (x : ∀ w, ι → (M w).D.Ω)
local notation "P" => FinitePlace F
local notation "u₀" => (fun i w => harmonicClassAlpha w (M w) (J w) (x w i))
local notation "a₀" => (fun i w => harmonicClassFirst w (M w) (J w) (x w i))
local notation "b₀" => (fun i w => harmonicClassSecond w (M w) (J w) (x w i))

theorem harmonic_class_packet (E : Finset P) (ρ : ℕ → Finset ι) (tw : ι → ι)
    (adm : ℕ → ι → Prop) (Z : ℕ → ι → ℂ → ℂ)
    (full : ∀ k i, adm k i → Differentiable ℂ (Z k i) ∧
      ∃ c d : P → ℂ, harmonicFullRay c d (Z k i) ∧
        ∀ w, harmonicNewRoots w (M w) (J w) (x w i) (c w) (d w))
    (sel : ∀ k, ∀ i ∈ ρ k, adm k (tw i) ∧ ∀ w ∉ E, ((J w).label (x w (tw i))).1 = 0) :
    let L := fun T k i => harmonicIncomplete T (a₀ i) (b₀ i) (Z k i)
    (∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw, ∃ (Y : ℂ → ℂ) (a d : P → ℂ),
      Differentiable ℂ Y ∧ harmonicFullRay a d Y ∧ Z k i (1/2) = Y (1/2) ∧
      (∀ w ∉ E, a w + d w = (u₀ i w:ℂ)+(u₀ i w:ℂ)⁻¹ ∧ a w * d w = 1) ∧
      (∀ w ∈ E, ‖a w‖ ≤ 1 ∧ ‖d w‖ ≤ 1)) ∧
    ∀ T : Finset P, ∀ k, ∀ p : Finset ι,
      (∀ i ∈ p, adm k i ∧ ∀ w ∉ T, ((J w).label (x w i)).1 = 0) →
      ∀ i ∈ p, (∀ w ∉ T, ‖(u₀ i w:ℂ)‖ = 1) ∧ Differentiable ℂ (L T k i) ∧
        MixedEulerRay T (u₀ i) (L T k i) ∧
        omittedEulerLaw T (L T k i (1/2)).re (Z k i (1/2)) ∧
        (∀ s : ℂ, 0 < s.re → Z k i s = L T k i s * ∏ w ∈ T, goodEuler w (a₀ i w) (b₀ i w) s) ∧
        ∀ U : Finset P, T ⊆ U → ∀ s, L U k i s = L T k i s *
          ∏ w ∈ U \ T, harmonicEulerPoly w (u₀ i w) (u₀ i w:ℂ)⁻¹ s := by
  intro L
  have ray (k i) (hi : adm k i) : harmonicFullRay (a₀ i) (b₀ i) (Z k i) := by
    obtain ⟨_,c,d,hr,hc⟩ := full k i hi
    exact harmonic_class_ray M J (fun w => x w i) hc hr
  constructor
  · apply Eventually.of_forall
    intro k i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨had,hs⟩ := sel k j hj
    have hd := (full k _ had).1
    have hr := ray k _ had
    obtain ⟨_,hg,ht,_⟩ := harmonic_class_data M J (fun w => x w (tw j)) E hs _ hd hr
    exact ⟨_,_,_,hd,hr,rfl,hg,ht⟩
  intro T k p hp i hi
  obtain ⟨had,hs⟩ := hp i hi
  obtain ⟨hu,_,_,rest⟩ := harmonic_class_data M J (fun w => x w i) T hs _
    (full k i had).1 (ray k i had)
  exact ⟨hu,rest⟩
end


local notation "P" => FinitePlace ℚ
local notation "W" => harmonicRatPlace
variable (M : ∀ w : P, TracePlace w (mixedTraceChar w)
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) w))
    (J : ∀ w, MixedFamily w (M w)) (i j : ∀ w, (M w).D.Ω)
set_option quotPrecheck false
local notation "signs" => (fun p => (labelSign ((J (W p)).label (i (W p))).2 : ℂ))
local notation "eig" => (fun p => (harmonicEigen (W p) (M (W p)) (J (W p)) (i (W p)):ℂ))

theorem harmonic_class_twisted (N : ℕ) (hN : Squarefree N) (D : ℤ)
    (hD : rationalFundamental D)
    (cond : ∀ w, ((J w).label (i w)).1 = N.factorization (harmonicRatNorm w))
    (irr : ∀ w k, harmonicHilbertIrred (M w).D k)
    (U : ∀ w, (M w).D.X (i w) ≃ₗᵢ[ℂ] (M w).D.X (j w))
    (un : ∀ w (hd : ¬ (harmonicRatNorm w:ℤ) ∣ D) (m : InvertibleAt w) z,
      (M w).D.ρ (j w) ((M w).H.e (projAt w m)) (U w z) =
        harmonicRatUnram w (harmonic_rat_unit D hD w hd).unit m.val.det •
          U w ((M w).D.ρ (i w) ((M w).H.e (projAt w m)) z))
    (ram : ∀ p (hp : p ∈ D.natAbs.primeFactors),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      let w := W p
      ∀ (m : InvertibleAt w) z, (M w).D.ρ (j w) ((M w).H.e (projAt w m)) (U w z) =
        harmonicPadicChar hD hp (((harmonic_completion (p:=p)).choose).mapMatrix m.val).det •
          U w ((M w).D.ρ (i w) ((M w).H.e (projAt w m)) z))
    (T : Finset P) (cover : ∀ w ∉ T, ¬ harmonicRatNorm w ∣ N ∧ ¬ (harmonicRatNorm w:ℤ) ∣ D)
    (Z : ℂ → ℂ) (ray : harmonicFullRay
      (fun w => harmonicClassFirst w (M w) (J w) (j w))
      (fun w => harmonicClassSecond w (M w) (J w) (j w)) Z) :
    let u := fun w => harmonicClassAlpha w (M w) (J w) (j w)
    ∃ c d : P → ℂ, harmonicRayRoots N D eig signs (c ∘ W) (d ∘ W) ∧
      (∀ w ∉ T, ‖(u w:ℂ)‖ = 1) ∧
      (∀ w ∉ T, c w + d w = (u w:ℂ)+(u w:ℂ)⁻¹ ∧ c w * d w = 1) ∧
      (∀ w ∈ T, ‖c w‖ ≤ 1 ∧ ‖d w‖ ≤ 1) ∧ harmonicFullRay c d Z := by
  intro u
  obtain ⟨c,d,hr,hroot,bd,hp⟩ := harmonic_twisted_roots M J i j N hN D hD cond irr U un ram
    _ _ (fun w => harmonic_class_roots w (M w) (J w) (j w)) Z ray
  have coord (w) (hw : w ∉ T) : ‖(u w:ℂ)‖ = 1 ∧ c w+d w = (u w:ℂ)+(u w:ℂ)⁻¹ ∧ c w*d w = 1 := by
    obtain ⟨hn,hd⟩ := cover w hw
    have hc := (harmonic_unramified_kronecker D hD w hd (M w) (J w)
      (i w) (j w) (U w) (un w hd)).1
    rw [cond,Nat.factorization_eq_zero_of_not_dvd hn] at hc
    have e := harmonic_class_coordinate w (M w) (J w) (j w) (hroot w) hc
    exact ⟨e.1,e.2.1,e.2.2.1⟩
  exact ⟨c,d,hp,fun w hw => (coord w hw).1,
    fun w hw => (coord w hw).2,fun w _ => bd w,hr⟩

end QuadraticTwists.Hilbert.Hecke
