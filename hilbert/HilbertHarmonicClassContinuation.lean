import HilbertHarmonicClassEuler

/-! §22, line 5097. Classical continuation and full values for the same
image packet. The classical half-weight is n+2. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter
open scoped Classical
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 350000
local notation "P" => FinitePlace ℚ
local notation "W" => harmonicRatPlace

def harmonicClassTerm (D : ℤ) (a : ℕ → ℂ) (s : ℂ) (i : ℕ) :=
  ((rationalKronecker D (i+1):ℂ) * (a (i+1) / a 1)) / (↑((i:ℝ)+1):ℂ)^s

theorem harmonic_class_translate {N : ℕ} {D : ℤ} (hD : rationalFundamental D)
    (n : ℕ) (a l ε : ℕ → ℂ) (nz : a 1 ≠ 0)
    (law : ∀ p : ℕ, p.Prime → ∀ m : ℕ, 0 < m →
      a (p*m) = harmonicPrimeClassical N (n+1) l ε p * a m -
        harmonicSecondClassical N (n+1) p * (if p ∣ m then a (m/p) else 0))
    (c d : P → ℂ) (roots : harmonicRayRoots N D l ε (c ∘ W) (d ∘ W))
    (bd : ∀ w, ‖c w‖ ≤ 1 ∧ ‖d w‖ ≤ 1)
    (L : ℂ → ℂ) (hd : Differentiable ℂ L) (ray : harmonicFullRay c d L) :
    let G := fun s : ℂ => L (s - ((n:ℂ)+2-1/2))
    Differentiable ℂ G ∧ G ((n:ℂ)+2) = L (1/2) ∧
    (∀ s : ℂ, (n:ℝ)+5 < s.re → HasSum (harmonicClassTerm D a s) (G s)) ∧
    ∀ F : ℂ → ℂ, Differentiable ℂ F → ∀ B : ℝ,
      (∀ x : ℝ, B < x → HasSum (harmonicClassTerm D a x) (F x)) → F = G := by
  intro G
  have row : harmonicEulerRow (fun i => a i / a 1)
      (harmonicPrimeClassical N (n+1) l ε) (harmonicSecondClassical N (n+1)) := by
    refine ⟨div_self nz,?_⟩
    intro p hp m hm
    dsimp only
    rw [law p hp m hm]
    split_ifs <;> ring
  let b := fun m => (rationalKronecker D m:ℂ) * (a m / a 1)
  have f := harmonic_row_factors (harmonic_row_twist row hD b (fun _ _ => rfl)).1
  obtain ⟨u,hu,B,hB⟩ := harmonic_root_full_ray c d bd L ray
  let δ := (n:ℂ)+2-1/2
  have coeff : ∀ m : ℕ, 0 < m → b m = u m * (m:ℂ)^δ := by
    refine harmonic_factors_compare f δ (b:=u) ⟨hu.1,hu.2.1,?_⟩
    intro p hp
    obtain ⟨e,h⟩ := harmonic_ray_rescale hD roots (n+1) p hp
    have eq := hu.2.2 p hp
    simp only [Function.comp_apply] at e h
    dsimp only at eq ⊢
    rw [show δ = (↑(n+1:ℕ):ℂ)+1/2 by simp [δ]; ring]
    rw [e,h] at eq
    exact eq
  have abs (s : ℂ) (hs : 3 < s.re) : Summable
      (fun i : ℕ => ‖u (i+1) / (↑((i:ℝ)+1):ℂ)^s‖) := by
    have sm : Summable (LSeries.term u s) := harmonic_root_summable
      (α:=c ∘ W) (β:=d ∘ W) hu (fun p _ => bd (W p)) s hs
    have h := (summable_nat_add_iff 1).mpr sm.norm
    simpa [LSeries.term_def] using h
  have series (s : ℂ) (hs : (n:ℝ)+5 < s.re) : HasSum (harmonicClassTerm D a s) (G s) := by
    have ht : 3 < (s-δ).re := by simp [δ]; linarith
    convert harmonic_ray_halfplane u L hd 3 B abs hB (s-δ) ht using 1
    funext i
    change b (i+1) / (↑((i:ℝ)+1):ℂ)^s = _
    have ne : (↑((i:ℝ)+1):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [coeff _ (Nat.succ_pos _),show (↑(i+1:ℕ):ℂ) = (↑((i:ℝ)+1):ℂ) by simp,
      Complex.cpow_sub s δ ne]
    rw [div_div_eq_mul_div]
  have hg : Differentiable ℂ G := hd.comp (differentiable_id.sub_const δ)
  refine ⟨hg,by simp only [G,sub_sub_cancel],series,?_⟩
  intro F hf C hf'
  funext z
  refine (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq
    (hg.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ _)
    (mixed_real_ray_freq (max C ((n:ℝ)+5)) ?_) (Set.mem_univ z)
  intro x hx
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hx
  exact (hf' x h₁).unique (series x h₂)

variable {ι : Type} [DecidableEq ι]
    (M : ∀ w : P, TracePlace w (mixedTraceChar w)
      (localExponent (differentIdeal ℤ (𝓞 ℚ)) w))
    (J : ∀ w, MixedFamily w (M w)) (x : ∀ w, ι → (M w).D.Ω)
    (N : ℕ) (D : ℤ)
local notation "E" => harmonicRatSupport N D
local notation "B" => D.natAbs.primeFactors
set_option quotPrecheck false
local notation "eig" => (fun i p => (harmonicEigen (W p) (M (W p)) (J (W p)) (x (W p) i):ℂ))
local notation "signs" => (fun i p => (labelSign ((J (W p)).label (x (W p) i)).2:ℂ))
local notation "u₀" => (fun i w => harmonicClassAlpha w (M w) (J w) (x w i))
local notation "a₀" => (fun i w => harmonicClassFirst w (M w) (J w) (x w i))
local notation "b₀" => (fun i w => harmonicClassSecond w (M w) (J w) (x w i))

theorem harmonic_class_family (hN : Squarefree N) (hD : rationalFundamental D)
    (irr : ∀ w i, harmonicHilbertIrred (M w).D i)
    (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (V : ∀ v i, (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X (t v i))
    (un : ∀ v (hd : ¬ (harmonicRatNorm v:ℤ) ∣ D) i m z,
      (M v).D.ρ (t v i) ((M v).H.e (projAt v m)) (V v i z) =
      harmonicRatUnram v (harmonic_rat_unit D hD v hd).unit m.val.det •
        V v i ((M v).D.ρ i ((M v).H.e (projAt v m)) z))
    (ram : ∀ p (hp : p ∈ B),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      ∀ i m z, (M (W p)).D.ρ (t (W p) i) ((M (W p)).H.e (projAt (W p) m)) (V (W p) i z) =
      harmonicPadicChar hD hp ((harmonic_completion (p:=p)).choose m.val.det) •
        V (W p) i ((M (W p)).D.ρ i ((M (W p)).H.e (projAt (W p) m)) z))
    (ρ : ℕ → Finset ι) (tw : ι → ι)
    (adm : ℕ → ι → Prop) (Z : ℕ → ι → ℂ → ℂ)
    (full : ∀ k i, adm k i → Differentiable ℂ (Z k i) ∧
      ∃ c d : P → ℂ, harmonicFullRay c d (Z k i) ∧
        ∀ w, harmonicNewRoots w (M w) (J w) (x w i) (c w) (d w))
    (sel : ∀ n, ∀ i ∈ ρ n, adm n (tw i) ∧
      (∀ w, ((J w).label (x w i)).1 = N.factorization (harmonicRatNorm w)) ∧
      ∀ w, x w (tw i) = t w (x w i))
    (a : ℕ → ι → ℕ → ℂ)
    (fourier : ∀ n, ∀ i ∈ ρ n, a n i 1 ≠ 0 ∧
      ∀ p : ℕ, p.Prime → ∀ m : ℕ, 0 < m →
      a n i (p*m) = harmonicPrimeClassical N (n+1) (eig i) (signs i) p * a n i m -
        harmonicSecondClassical N (n+1) p * (if p ∣ m then a n i (m/p) else 0)) :
    let H := fun n : ℕ => n+2
    let z := fun n i => Z n i (1/2)
    let G := fun n i (s : ℂ) => Z n (tw i) (s - ((H n:ℂ)-1/2))
    let Y := fun n i => G n i (H n)
    let L := fun T k i => harmonicIncomplete T (a₀ i) (b₀ i) (Z k i)
    (∀ n, ∀ i ∈ ρ n, z n (tw i) = Y n i) ∧
    (∀ n, ∀ i ∈ ρ n, Differentiable ℂ (G n i) ∧
      (∀ s : ℂ, (n:ℝ)+5 < s.re → HasSum (harmonicClassTerm D (a n i) s) (G n i s)) ∧
      ∀ F : ℂ → ℂ, Differentiable ℂ F → ∀ C : ℝ,
        (∀ r : ℝ, C < r → HasSum (harmonicClassTerm D (a n i) r) (F r)) →
        F = G n i ∧ F (H n) = Y n i) ∧
    (∀ τ : ℕ → Finset ι, (∀ k, τ k ⊆ ρ k) →
      ∀ᶠ k in atTop, ∀ i ∈ (τ k).image tw, ∃ (Y : ℂ → ℂ) (a d : P → ℂ),
      Differentiable ℂ Y ∧ harmonicFullRay a d Y ∧ z k i = Y (1/2) ∧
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
  intro H z G Y L
  have ok (n) (i) (hi : i ∈ ρ n) :
      adm n (tw i) ∧ ∀ w ∉ E, ((J w).label (x w (tw i))).1 = 0 := by
    obtain ⟨ha,hc,he⟩ := sel n i hi
    refine ⟨ha,?_⟩
    intro w hw
    have hd := harmonic_rat_away N D hN hD w hw
    rw [he,(harmonic_unramified_kronecker D hD w hd (M w) (J w) (x w i)
      (t w (x w i)) (V w (x w i)) (un w hd (x w i))).1,hc]
    exact harmonic_rat_outside N D hN hD w hw
  obtain ⟨ray,large⟩ := harmonic_class_packet M J x E ρ tw adm Z full ok
  refine ⟨?_,?_,fun τ sub => ray.mono fun k hk i hi =>
    hk i (Finset.image_subset_image (sub k) hi),large⟩
  · intro n i _
    simp only [z,Y,G,sub_sub_cancel]
  intro n i hi
  obtain ⟨ha,hc,he⟩ := sel n i hi
  obtain ⟨hd,c,d,hr,roots⟩ := full n _ ha
  have ht (w) : harmonicNewRoots w (M w) (J w) (t w (x w i)) (c w) (d w) := by
    rw [← he]
    exact roots w
  obtain ⟨c',d',hr',_,bound,ord⟩ := harmonic_twisted_roots M J (fun w => x w i)
    (fun w => t w (x w i)) N hN D hD hc irr (fun w => V w (x w i))
    (fun w hw => un w hw (x w i)) (by
      intro p hp
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      intro w m u
      rw [← RingHom.map_det]
      exact ram p hp _ m u) c d ht _ hr
  obtain ⟨nz,law⟩ := fourier n i hi
  have comp := harmonic_class_translate hD n (a n i) (eig i) (signs i) nz law
    c' d' ord bound _ hd hr'
  have eq : G n i = fun s => Z n (tw i) (s - ((n:ℂ)+2-1/2)) := by simp [G,H]
  refine ⟨eq.symm ▸ comp.1,?_,?_⟩
  · rw [eq]
    exact comp.2.2.1
  intro F hf C hF
  have uniq := (comp.2.2.2 F hf C hF).trans eq.symm
  exact ⟨uniq,congrFun uniq _⟩

/-- Identification with a separately constructed classical continuation
given by the normalized coefficients of the twisted Fourier expansion. -/
theorem harmonic_class_identify {D : ℤ} {a b : ℕ → ℂ} {F G : ℂ → ℂ}
    (n : ℕ) (Y : ℂ)
    (uniq : ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ C : ℝ,
      (∀ r : ℝ, C < r → HasSum (harmonicClassTerm D a r) (f r)) →
        f = G ∧ f (↑(n+2:ℕ)) = Y)
    (coeff : ∀ m : ℕ, 0 < m → b m / b 1 = (rationalKronecker D m:ℂ) * (a m / a 1))
    (hF : Differentiable ℂ F) (B₀ : ℝ) (series : ∀ s : ℂ, B₀ < s.re → HasSum
      (fun m : ℕ => (b (m+1) / b 1) / (↑((m:ℝ)+1):ℂ)^s) (F s)) :
    F = G ∧ F ((n:ℂ)+2) = Y := by
  have same : F = G ∧ F (↑(n+2:ℕ)) = Y := by
    refine uniq F hF B₀ ?_
    intro r hr
    have h := series r hr
    simpa only [harmonicClassTerm,coeff _ (Nat.succ_pos _)] using h
  simpa using same

end QuadraticTwists.Hilbert.Hecke
