import HilbertHarmonicPacketCompared
import HilbertHarmonicClassContinuation

/-! §22, line 5097. Evaluate the original packet at its normalized tuple.
Rescale the entire multilinear map so its value at the local newvectors
is exactly the normalized tensor. This retains all the slot actions. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Finset ContinuousLinearMap
open scoped Classical InnerProductSpace ComplexConjugate
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace ℚ
variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)
local notation "R" => traceRight (finitePGLHaar ℚ) ν
variable (Nlev : ℕ) (D : ℤ) (hN : Squarefree Nlev) (hD : rationalFundamental D)
local notation "S" => patternPrimes Nlev D
local notation "B₀" => D.natAbs.primeFactors
local notation "W" => harmonicRatPlace



local notation "E" => harmonicRatSupport Nlev D
variable (M : ∀ v : P, TracePlace v (mixedTraceChar v)
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (J : ∀ v, MixedFamily v (M v))
section
variable {ι : Type} (component : ∀ w, ι → (M w).D.Ω) {L₀ : Finset ι}
    {B : Set (Ideal (𝓞 ℚ))} {K : ℝ} {r : Places B K → ℕ} {x : ι → Places B K → ℝ}
    (a : L₀)
local notation "σ₀" => (fun w => component w a.val)
local notation "u₁" => (fun v : E => harmonicAxisNew M J σ₀ v)
local notation "u₂" => (fun i : E => (‖u₁ i‖ : ℂ)⁻¹ • u₁ i)

local notation "G" => TraceGroup ℚ
set_option quotPrecheck false
local notation "signs" => (fun p => (labelSign ((J (W p)).label (σ₀ (W p))).2 : ℂ))

local notation "eig" => (fun p => (harmonicEigen (W p) (M (W p)) (J (W p)) (σ₀ (W p)):ℂ))

include hN hD in
theorem harmonic_original_fourier
    (n : ℕ)
    (Q : PacketModel E mixedTraceChar (fun w _ => M w) (fun w _ => component w)
      L₀ r x ν (fun _ => 2*n+1) H)
    (hr : Q.ρ = R) (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ B)
    (j : InfinitePlace ℚ)
    (exh : ∀ w, harmonicExhaustiveTemperedDual w (M w))
    (fell : ∀ w, harmonicFell (M w).D (σ₀ w))
    (ir : ∀ w i, harmonicHilbertIrred (M w).D i)
    (ind : ∀ w, harmonicUnitaryInductionCriterion w (M w))
    (principal : ∀ (w : P) (β : ℂˣ),
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) →
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)⁻¹ →
      ∀ Y : Submodule ℂ (LocalPGL (fieldAt w) → ℂ), Y ≠ ⊥ →
      (∀ f ∈ Y, harmonicSmoothInduced w β f) →
      (∀ g : LocalPGL (fieldAt w), ∀ f ∈ Y, (fun x => f (x*g)) ∈ Y) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ Y)
    (cond : ∀ v, ((J v).label (σ₀ v)).1 = Nlev.factorization (harmonicRatNorm v))
    (T : Submodule ℂ H) (red : harmonicReducing ν T)
    (irr : ∀ Y, Y ≤ T → Y ≠ ⊥ → harmonicReducing ν Y → Y = T)
    (image : Q.vector a u₂ ∈ T)
    (adm : ∀ i : E, harmonicAdmissible (M i).D (σ₀ i))
    (model : ∀ j, harmonicDiskModel (ν j) (2*n+1))
    (slice : ∀ w, ((J w).label (σ₀ w)).1 = 0 →
      harmonicHasSlice w (M w) (finitePGLHaar ℚ) ν T (σ₀ w))
    (ε : ℤˣ) (he : (ε:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p))
    : ∃ u : harmonicFiniteSmooth ν (fun _ => 2*n+1),
      u.val = Q.vector a u₂ ∧ ‖u.val‖ = 1 ∧
      let f := harmonicAxisPositive (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) u))
      f 1 ≠ 0 ∧ ∀ p : ℕ, p.Prime → ∀ m : ℕ, 0 < m →
        f (p*m) = harmonicPrimeClassical Nlev n eig signs p * f m -
          harmonicSecondClassical Nlev n p * (if p ∣ m then f (m/p) else 0) := by
  let η := fun p => squarefreeUnit ((J (W p)).label (σ₀ (W p))).2
  have sign : ∀ p : ℕ, p.Prime → p ∣ Nlev → signs p = ((η p:ℤ):ℂ) := by
    intro p _ _
    dsimp [η]
    cases ((J (W p)).label (σ₀ (W p))).2 <;> norm_num [labelSign,squarefreeUnit]
  have sm := harmonic_packet_arch ν _ Q hr model a u₂
  obtain ⟨laws,_,_,_,_,u,_,_,_,_,hu,unit,_,hf,_⟩ :=
    harmonic_packet_eigen ν Nlev D hN hD η M J component a n Q hr bad j exh fell ir ind
      principal cond sign T red irr image adm sm slice ε he
  let k := fun _ : InfinitePlace ℚ => 2*n+1
  let A := pairMultilinear (Q.vector a) (Q.vector_pair a)
  have tail (y) (hy : y ∈ omittedUnits E) (z) : R (y,1) (A z) = A z := by
    change R (y,1) (Q.vector a z) = Q.vector a z
    rw [harmonic_packet_cylinder ν k Q hr bad a z y hy.1]
    apply congrArg (Q.vector a)
    funext i
    have eq : y i.val = 1 := congrFun (show finiteProjection E y = 1 from hy.2) i
    rw [eq,map_one,packetBad_one]
  have act (w : E) (m : InvertibleAt w.val) z : R (harmonicInsert w.val m) (A z) =
      A (Function.update z w ((M w).D.ρ (σ₀ w) ((M w).H.e (projAt w.val m)) (z w))) := by
    let g := (harmonicInsert w.val m).1
    have hg : g ∈ finiteCylinder E := by
      intro j hj
      rw [show g j = 1 from harmonic_insert_other _ _ _ (fun e => hj (e.symm ▸ w.property))]
      exact (integralPGL (fieldAt j)).one_mem
    change R (g,1) (Q.vector a z) = Q.vector a _
    rw [harmonic_packet_cylinder ν k Q hr bad a z g hg]
    apply congrArg (Q.vector a)
    funext i
    by_cases h : i = w
    · subst i
      simp only [g,Function.update_self,harmonic_insert_here]
    have ne : i.val ≠ w.val := fun e => h (Subtype.ext e)
    simp only [g,Function.update_of_ne h,harmonic_insert_other _ _ _ ne,map_one,packetBad_one]
  let C := ∏ i : E, (‖u₁ i‖:ℂ)⁻¹
  let A' := C • A
  have eq : A' u₁ = Q.vector a u₂ := by
    change (∏ i : E, (‖u₁ i‖:ℂ)⁻¹) • A u₁ = A u₂
    rw [← A.map_smul_univ]
  have hx : u.val = A' u₁ := hu.trans eq.symm
  have hs : A' u₁ ∈ harmonicFiniteSmooth ν k := hx ▸ u.property
  have row := harmonic_actual_row ν Nlev D hN hD M J σ₀ cond n A' hs
    (fun y hy z => by simp only [A',MultilinearMap.smul_apply,map_smul,tail y hy])
    (fun w m z => by simp only [A',MultilinearMap.smul_apply,map_smul,act w m])
    eig (fun p hp hn => by rw [eq]; exact (laws p hp hn).1) u hx hf
  refine ⟨u,hu,unit,hf,?_⟩
  intro p hp m hm
  have e := row.2 p hp m hm
  dsimp only at e
  apply (div_left_inj' hf).mp
  rw [e,sub_div,← mul_div_assoc]
  split_ifs <;> ring

end

variable {ι : Type} [DecidableEq ι] (component : ∀ w, ι → (M w).D.Ω)
local notation "κ" => (fun n : ℕ => fun _ : InfinitePlace ℚ => 2*(n+1)+1)
local notation "u₀" => (fun (i : ι) (v : E) => harmonicAxisNew M J (fun w => component w i) v)
local notation "u₂" => (fun (i : ι) (v : E) => (‖u₀ i v‖ : ℂ)⁻¹ • u₀ i v)
set_option quotPrecheck false
local notation "eig" => (fun i p => (harmonicEigen (W p) (M (W p)) (J (W p)) (component (W p) i):ℂ))
local notation "signs" => (fun i p => (labelSign ((J (W p)).label (component (W p) i)).2:ℂ))

include hN hD in
theorem harmonic_original_continuation
    (s : ℕ → Finset ι)
    (T : ι → Submodule ℂ H)
    (red : ∀ i, harmonicReducing ν (T i))
    (irr : ∀ i Y, Y ≤ T i → Y ≠ ⊥ → harmonicReducing ν Y → Y = T i)
    {B : Set (Ideal (𝓞 ℚ))} {K : ℝ} (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ B)
    {r : Places B K → ℕ} {x : ι → Places B K → ℝ}
    (Q : ∀ n, PacketModel E mixedTraceChar (fun w _ => M w) (fun w _ => component w)
          (s n) r x ν (κ n) H)
    (hr : ∀ n, (Q n).ρ = R)
    (mem : ∀ n (a : s n), (Q n).vector a (u₂ a.val) ∈ T a.val)
    (j : InfinitePlace ℚ)
    (exh : ∀ w, harmonicExhaustiveTemperedDual w (M w))
    (fell : ∀ w i, harmonicFell (M w).D i)
    (ir : ∀ w i, harmonicHilbertIrred (M w).D i)
    (ind : ∀ w, harmonicUnitaryInductionCriterion w (M w))
    (principal : ∀ (w : P) (β : ℂˣ),
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) →
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)⁻¹ →
      ∀ Y : Submodule ℂ (LocalPGL (fieldAt w) → ℂ), Y ≠ ⊥ →
      (∀ f ∈ Y, harmonicSmoothInduced w β f) →
      (∀ g : LocalPGL (fieldAt w), ∀ f ∈ Y, (fun x => f (x*g)) ∈ Y) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ Y)
    (admiss : ∀ w : E, ∀ i, harmonicAdmissible (M w).D i)
    (model : ∀ n j, harmonicDiskModel (ν j) (κ n j))
    (slice : ∀ n, ∀ i ∈ s n, ∀ w, ((J w).label (component w i)).1 = 0 →
      harmonicHasSlice w (M w) (finitePGLHaar ℚ) ν (T i) (component w i))
    (ε : ℤˣ) (he : (ε:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p))
    (tw : ι → ι) (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (V : ∀ v i, (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X (t v i))
    (un : ∀ v (hd : ¬ (harmonicRatNorm v:ℤ) ∣ D) i m z,
      (M v).D.ρ (t v i) ((M v).H.e (projAt v m)) (V v i z) =
      harmonicRatUnram v (harmonic_rat_unit D hD v hd).unit m.val.det •
        V v i ((M v).D.ρ i ((M v).H.e (projAt v m)) z))
    (ram : ∀ p (hp : p ∈ B₀),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      ∀ i m z, (M (W p)).D.ρ (t (W p) i) ((M (W p)).H.e (projAt (W p) m)) (V (W p) i z) =
      harmonicPadicChar hD hp ((harmonic_completion (p:=p)).choose m.val.det) •
        V (W p) i ((M (W p)).D.ρ i ((M (W p)).H.e (projAt (W p) m)) z))
    (adm : ℕ → ι → Prop) (Z : ℕ → ι → ℂ → ℂ)
    (full : ∀ k i, adm k i → Differentiable ℂ (Z k i) ∧
      ∃ c d : P → ℂ, harmonicFullRay c d (Z k i) ∧
        ∀ w, harmonicNewRoots w (M w) (J w) (component w i) (c w) (d w))
    (sel : ∀ n, ∀ i ∈ s n, adm n (tw i) ∧
      (∀ w, ((J w).label (component w i)).1 = Nlev.factorization (harmonicRatNorm w)) ∧
      ∀ w, component w (tw i) = t w (component w i)) :
    ∃ u : ∀ n, ↥(s n) → harmonicFiniteSmooth ν (κ n),
      ∀ n (a : s n), (u n a).val = (Q n).vector a (u₂ a.val) ∧ ‖(u n a).val‖ = 1 ∧
        let f := harmonicAxisPositive (harmonicUpperAxis (n+1) (harmonicRealization ν (κ n) (u n a)))
        let G := fun z : ℂ => Z n (tw a.val) (z - ((n:ℂ)+2-1/2))
        f 1 ≠ 0 ∧
        (∀ p : ℕ, p.Prime → ∀ m : ℕ, 0 < m →
          f (p*m) = harmonicPrimeClassical Nlev (n+1) (eig a.val) (signs a.val) p * f m -
            harmonicSecondClassical Nlev (n+1) p * (if p ∣ m then f (m/p) else 0)) ∧
        Differentiable ℂ G ∧
        (∀ z : ℂ, (n:ℝ)+5 < z.re → HasSum (harmonicClassTerm D f z) (G z)) ∧
        ∀ F : ℂ → ℂ, Differentiable ℂ F → ∀ C : ℝ,
          (∀ r : ℝ, C < r → HasSum (harmonicClassTerm D f r) (F r)) →
          F = G ∧ F ((n:ℂ)+2) = Z n (tw a.val) (1/2) := by
  choose u hu using fun n (a : s n) => harmonic_original_fourier ν Nlev D hN hD M J component
    a (n+1) (Q n) (hr n) bad j exh (fun w => fell w _) ir ind principal
    (sel n _ a.property).2.1 (T a.val) (red _) (irr _) (mem n a) (fun w => admiss w _)
    (model n) (slice n _ a.property) ε he
  let f := fun n (a : s n) =>
    harmonicAxisPositive (harmonicUpperAxis (n+1) (harmonicRealization ν (κ n) (u n a)))
  let co := fun n i => if h : i ∈ s n then f n ⟨i,h⟩ else (0 : ℕ → ℂ)
  have hc (n) (a : s n) : co n a.val = f n a := by simp only [co,dif_pos a.property]
  obtain ⟨_,cont,_⟩ := harmonic_class_family M J component Nlev D hN hD ir t V un ram s tw
    adm Z full sel co (by
      intro n i hi
      rw [hc n ⟨i,hi⟩]
      exact (hu n ⟨i,hi⟩).2.2)
  refine ⟨u,?_⟩
  intro n a
  obtain ⟨hv,hn,nz,row⟩ := hu n a
  obtain ⟨hd,series,uniq⟩ := cont n a.val a.property
  simp only [hc n a,Nat.cast_add,Nat.cast_ofNat] at hd series uniq
  refine ⟨hv,hn,nz,row,hd,series,?_⟩
  intro F hF C hC
  obtain ⟨eq,central⟩ := uniq F hF C hC
  exact ⟨eq,by simpa only [sub_sub_cancel] using central⟩

end QuadraticTwists.Hilbert.Hecke
