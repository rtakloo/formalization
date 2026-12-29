import HilbertHarmonicLevelSplit
import HilbertHarmonicBlockIdentification
import HilbertHarmonicReverseNew
import HilbertHarmonicAxisImage

/-! §30, 7036–7046. Split a level vector over the given spectrum and
isolate its prescribed joint eigenimage using only good primes. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open scoped Classical InnerProductSpace
variable {ι : Type}
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 6000

section
variable {W B : Type} [AddCommGroup W] [Module ℂ W]
  (T : B → W →ₗ[ℂ] W) (e : ι → B → ℂ) (b : B → ℂ)

/-- A joint eigenvector expressed as a sum of vectors with different
eigencharacters vanishes. No commutation off these vectors is needed. -/
theorem harmonic_pattern_vanish (s : Finset ι) (v : ι → W) (f : W)
    (sum : ∑ i ∈ s, v i = f)
    (eig : ∀ i ∈ s, ∀ p, T p (v i) = e i p • v i)
    (law : ∀ p, T p f = b p • f) (diff : ∀ i ∈ s, e i ≠ b) : f = 0 := by
  induction s using Finset.induction_on generalizing v f with
  | empty => simpa only [Finset.sum_empty] using sum.symm
  | @insert i s hi ih =>
    have hin := Finset.mem_insert_self i s
    obtain ⟨p,hp⟩ := Function.ne_iff.mp (diff i hin)
    let R : W →ₗ[ℂ] W := T p - e i p • LinearMap.id
    have act (x : W) (a : ℂ) (hx : T p x = a • x) : R x = (a-e i p) • x := by
      change T p x - e i p • x = _
      rw [hx,sub_smul]
    have zero : R (v i) = 0 := by rw [act _ _ (eig i hin p),sub_self,zero_smul]
    have eq : ∑ j ∈ s, R (v j) = R f := by
      rw [← sum,Finset.sum_insert hi,map_add,zero,zero_add,map_sum]
    have seen (j) (hj : j ∈ s) := eig j (Finset.mem_insert_of_mem hj)
    have killed : R f = 0 := by
      refine ih (fun j => R (v j)) (R f) eq ?_ ?_
        (fun j hj => diff j (Finset.mem_insert_of_mem hj))
      · intro j hj q
        change T q (R (v j)) = e j q • R (v j)
        rw [act _ _ (seen j hj p),map_smul,seen j hj q,smul_comm]
      intro q
      rw [act _ _ (law p),map_smul,law q,smul_comm]
    rw [act _ _ (law p)] at killed
    exact (smul_eq_zero.mp killed).resolve_left (sub_ne_zero.mpr hp.symm)

/-- A nonzero joint eigenimage equals one summand if the eigencharacters
separate the participating indices. The remaining sum has zero image. -/
theorem harmonic_pattern_isolate (s : Finset ι) (v : ι → W) (f : W)
    (sum : ∑ i ∈ s, v i = f) (nz : f ≠ 0)
    (eig : ∀ i ∈ s, ∀ p, T p (v i) = e i p • v i)
    (law : ∀ p, T p f = b p • f)
    (sep : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) :
    ∃ i ∈ s, e i = b ∧ v i = f := by
  obtain ⟨i,hi,matchi⟩ : ∃ i ∈ s, e i = b := by
    by_contra! h
    exact nz (harmonic_pattern_vanish T e b s v f sum eig law h)
  refine ⟨i,hi,matchi,?_⟩
  have rest : ∑ j ∈ s.erase i, v j = f - v i :=
    eq_sub_iff_add_eq.mpr ((Finset.sum_erase_add _ _ hi).trans sum)
  have vanish : f - v i = 0 := by
    refine harmonic_pattern_vanish T e b (s.erase i) v _ rest
      (fun j hj => eig j (Finset.mem_of_mem_erase hj)) ?_ ?_
    · intro p
      rw [map_sub,law,eig i hi,matchi,smul_sub]
    intro j hj he
    exact (Finset.mem_erase.mp hj).1
      (sep j (Finset.mem_of_mem_erase hj) i hi (he.trans matchi.symm))
  exact (sub_eq_zero.mp vanish).symm
end

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
  adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv

section Split
variable (η : InfinitePlace ℚ → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
  (n : ℕ) (I : Ideal (𝓞 ℚ))
local notation "k" => (fun _ : InfinitePlace ℚ => 2*(n+1)+1)
local notation "V" => KLFixed η (harmonicArchSpace η k) I
local notation "Z" => harmonicFiniteSmooth η k

variable (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) η)))

/-- The summands occur in the given spectrum. Only nonzero level
components occur in the finite support, so all its indices are admitted. -/
theorem harmonic_pattern_split (ne : I ≠ 0) (dim : FiniteDimensional ℂ (V))
    (ξ : Measure (AdeleRing (𝓞 ℚ) ℚ)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    {s : Set (AdeleRing (𝓞 ℚ) ℚ)} (hs : IsAddFundamentalDomain ℚ s ξ)
    (ha : ξ (stdBox ℚ) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 ℚ)):ℝ))⁻¹)
    (spec : HarmonicSpectrum (traceRight (finitePGLHaar ℚ) η) (harmonicCuspSpace (finitePGLHaar ℚ) η ξ s) Q)
    (z : Z) (fixed : z.val ∈ V) :
    ∃ (S : Finset ι) (y : ι → Z), (∑ i ∈ S, y i) = z ∧
      ∀ i ∈ S, (y i).val ∈ V ∧ (y i).val ∈ Q i ∧ (y i).val ≠ 0 ∧
        harmonicArchAdmission η (Q i) (fun _ => n+2) := by
  letI : FiniteDimensional ℂ (V) := dim
  have vol : (ξ.restrict s).real Set.univ = 1 := by
    simp [measureReal_def,trace_domain_mass_one ξ ha hs]
  have hj : 1 < k Rat.infinitePlace + 1 := by
    change 1 < 2*(n+1)+1+1
    omega
  obtain ⟨T,blocks,_,level,_⟩ := harmonic_level_summands η k I ne ξ hs vol Rat.infinitePlace hj
  have cover : (V) ≤ ⨆ i, (V) ⊓ Q i := by
    refine level.le.trans (iSup₂_le fun X hx => ?_)
    obtain ⟨red,irr,u,mem,nz,lev,_⟩ := blocks X hx
    obtain ⟨i,eq,_⟩ := harmonic_level_block η k ξ hs vol Rat.infinitePlace hj Q spec I X
      red irr ⟨u,lev,mem,nz⟩
    exact le_iSup_of_le i (inf_le_inf_left _ eq.le)
  obtain ⟨u,hu,he⟩ := (Submodule.mem_iSup_iff_exists_finsupp
    (fun i => (V) ⊓ Q i) z.val).mp (cover fixed)
  let y := fun i => (⟨u i,harmonic_level_incl η k I ne (hu i).1⟩ : Z)
  refine ⟨u.support,y,?_,?_⟩
  · exact Subtype.ext ((Submodule.coe_sum (Z) y u.support).trans he)
  intro i hi
  have nz := Finsupp.mem_support_iff.mp hi
  refine ⟨(hu i).1,(hu i).2,nz,u i,(hu i).2,?_,nz⟩
  change u i ∈ harmonicArchSpace η (fun _ => 2*(n+2)-1)
  rw [show 2*(n+2)-1 = 2*(n+1)+1 by omega]
  exact (hu i).1.1

end Split

/-- Only the good-prime spherical labels enter the multiplicity argument. -/
theorem harmonic_pattern_separate
    (η : InfinitePlace ℚ → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (n : ℕ)
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) η)))
    (N : ℕ)
    (M : ∀ w : FinitePlace ℚ, TracePlace w (mixedTraceChar w)
      (localExponent (differentIdeal ℤ (𝓞 ℚ)) w))
    (J : ∀ w, MixedFamily w (M w)) (x : ∀ w, ι → (M w).D.Ω)
    (distinct : ∀ w : FinitePlace ℚ, ∀ i j : (M w).D.Ω,
      ∀ U : (M w).D.X i ≃ₗᵢ[ℂ] (M w).D.X j,
        (∀ g v, (M w).D.ρ j g (U v) = U ((M w).D.ρ i g v)) → i = j)
    (spherical : ∀ w : FinitePlace ℚ, ∀ i j : (M w).D.Ω,
      ((J w).label i).1 = 0 → ((J w).label j).1 = 0 →
      let a := harmonicClassAlpha w (M w) (J w) i
      let b := harmonicClassAlpha w (M w) (J w) j
      (b = a ∨ b = a⁻¹) →
      ∃ U : (M w).D.X i ≃ₗᵢ[ℂ] (M w).D.X j,
        ∀ g v, (M w).D.ρ j g (U v) = U ((M w).D.ρ i g v))
    (strong : ∀ i j : ι,
      harmonicArchAdmission η (Q i) (fun _ => n+2) →
      harmonicArchAdmission η (Q j) (fun _ => n+2) →
      (∀ᶠ w in cofinite, ((J w).label (x w i)).1 = 0 ∧
        ((J w).label (x w j)).1 = 0 ∧ x w i = x w j) → i = j)
    (hN : N ≠ 0) (i j : ι)
    (hi : harmonicArchAdmission η (Q i) (fun _ => n+2))
    (hj : harmonicArchAdmission η (Q j) (fun _ => n+2))
    (outside : ∀ w : FinitePlace ℚ, ¬ harmonicRatNorm w ∣ N →
      ((J w).label (x w i)).1 = 0 ∧ ((J w).label (x w j)).1 = 0)
    (eq : (fun p : {p : ℕ // p.Prime ∧ ¬ p ∣ N} =>
      let w := harmonicRatPlace p.val
      (p.val:ℂ)^(n+1) * (Real.sqrt p.val:ℂ) * (harmonicEigen w (M w) (J w) (x w i):ℂ)) =
      (fun p : {p : ℕ // p.Prime ∧ ¬ p ∣ N} =>
        let w := harmonicRatPlace p.val
        (p.val:ℂ)^(n+1) * (Real.sqrt p.val:ℂ) * (harmonicEigen w (M w) (J w) (x w j):ℂ))) :
    i = j := by
  refine strong i j hi hj ?_
  have tend : Tendsto harmonicRatNorm cofinite cofinite :=
    (Function.LeftInverse.injective harmonic_rat_inverse).tendsto_cofinite
  have away : ∀ᶠ p : ℕ in cofinite, p ∉ N.primeFactors := eventually_cofinite.mpr
    (N.primeFactors.finite_toSet.subset fun _ hw => not_not.mp hw)
  filter_upwards [tend.eventually away] with w hw
  have hp := harmonic_rat_prime w
  have hn : ¬ harmonicRatNorm w ∣ N := fun hd =>
    hw (Nat.mem_primeFactors.mpr ⟨hp,hd,hN⟩)
  obtain ⟨h₁,h₂⟩ := outside w hn
  refine ⟨h₁,h₂,?_⟩
  let p := harmonicRatNorm w
  let value := fun i v => (harmonicEigen v (M v) (J v) (x v i) : ℂ)
  have he : (p:ℂ)^(n+1) * (Real.sqrt p:ℂ) * value i (harmonicRatPlace p) =
      (p:ℂ)^(n+1) * (Real.sqrt p:ℂ) * value j (harmonicRatPlace p) :=
    congrFun eq (⟨p,hp,hn⟩ : {a : ℕ // a.Prime ∧ ¬ a ∣ N})
  rw [show harmonicRatPlace p = w from harmonic_rat_inverse w] at he
  have pos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have same : value i w = value j w :=
    mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr pos).ne')) he
  have a := harmonic_class_coordinate w (M w) (J w) (x w i)
    (harmonic_class_roots w (M w) (J w) (x w i)) h₁
  have b := harmonic_class_coordinate w (M w) (J w) (x w j)
    (harmonic_class_roots w (M w) (J w) (x w j)) h₂
  obtain ⟨U,hU⟩ := spherical w _ _ h₁ h₂
    (harmonic_reciprocal_trace _ _ (a.2.2.2.trans (same.trans b.2.2.2.symm)))
  exact distinct w _ _ U hU

/-- The same scalar and full image occur in a single admitted summand.
The initial vector need only belong to the level, with no prescribed block. -/
theorem harmonic_pattern_lift
    (η : InfinitePlace ℚ → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (n : ℕ) (I : Ideal (𝓞 ℚ))
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) η)))
    (N : ℕ)
    (M : ∀ w : FinitePlace ℚ, TracePlace w (mixedTraceChar w)
      (localExponent (differentIdeal ℤ (𝓞 ℚ)) w))
    (J : ∀ w, MixedFamily w (M w)) (x : ∀ w, ι → (M w).D.Ω)
    (distinct : ∀ w : FinitePlace ℚ, ∀ i j : (M w).D.Ω,
      ∀ U : (M w).D.X i ≃ₗᵢ[ℂ] (M w).D.X j,
        (∀ g v, (M w).D.ρ j g (U v) = U ((M w).D.ρ i g v)) → i = j)
    (spherical : ∀ w : FinitePlace ℚ, ∀ i j : (M w).D.Ω,
      ((J w).label i).1 = 0 → ((J w).label j).1 = 0 →
      let a := harmonicClassAlpha w (M w) (J w) i
      let b := harmonicClassAlpha w (M w) (J w) j
      (b = a ∨ b = a⁻¹) →
      ∃ U : (M w).D.X i ≃ₗᵢ[ℂ] (M w).D.X j,
        ∀ g v, (M w).D.ρ j g (U v) = U ((M w).D.ρ i g v))
    (strong : ∀ i j : ι,
      harmonicArchAdmission η (Q i) (fun _ => n+2) →
      harmonicArchAdmission η (Q j) (fun _ => n+2) →
      (∀ᶠ w in cofinite, ((J w).label (x w i)).1 = 0 ∧
        ((J w).label (x w j)).1 = 0 ∧ x w i = x w j) → i = j)
    (hN : N ≠ 0) (ne : I ≠ 0)
    (dim : FiniteDimensional ℂ
      (KLFixed η (harmonicArchSpace η (fun _ => 2*(n+1)+1)) I))
    (ξ : Measure (AdeleRing (𝓞 ℚ) ℚ)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    {s : Set (AdeleRing (𝓞 ℚ) ℚ)} (hs : IsAddFundamentalDomain ℚ s ξ)
    (ha : ξ (stdBox ℚ) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 ℚ)):ℝ))⁻¹)
    (spec : HarmonicSpectrum (traceRight (finitePGLHaar ℚ) η)
      (harmonicCuspSpace (finitePGLHaar ℚ) η ξ s) Q)
    (lev : ∀ w : FinitePlace ℚ, localExponent I w = N.factorization (harmonicRatNorm w))
    (slice : ∀ i : ι, harmonicArchAdmission η (Q i) (fun _ => n+2) →
      ∀ w : FinitePlace ℚ, harmonicHasSlice w (M w) (finitePGLHaar ℚ) η (Q i) (x w i))
    {U : Submodule ℂ ({z : ℂ // 0 < z.im} → ℂ)} {f : {z : ℂ // 0 < z.im} → ℂ}
    {b : ℕ → ℂ} (hf : harmonicClassicalNew N n U f b)
    (z : KLFixed η (harmonicArchSpace η (fun _ => 2*(n+1)+1)) I)
    (c : ℂ) (cn : c ≠ 0)
    (upper : ∀ u : {u : ℂ // 0 < u.im}, harmonicUpperAxis (n+1)
      (harmonicRealization η (fun _ => 2*(n+1)+1)
        ⟨z.val,harmonic_level_incl η (fun _ => 2*(n+1)+1) I ne z.property⟩) u.val = c * f u) :
    ∃ i, ∃ y : harmonicFiniteSmooth η (fun _ => 2*(n+1)+1),
      y.val ∈ KLFixed η (harmonicArchSpace η (fun _ => 2*(n+1)+1)) I ∧ y.val ∈ Q i ∧
      (∀ u : {u : ℂ // 0 < u.im}, harmonicUpperAxis (n+1)
        (harmonicRealization η (fun _ => 2*(n+1)+1) y) u.val = c * f u) ∧
      ∀ p : {p : ℕ // p.Prime ∧ ¬ p ∣ N},
        let w := harmonicRatPlace p.val
        (p.val:ℂ)^(n+1) * (Real.sqrt p.val:ℂ) * (harmonicEigen w (M w) (J w) (x w i):ℂ) =
          b p.val := by
  let k := fun _ : InfinitePlace ℚ => 2*(n+1)+1
  let t : harmonicFiniteSmooth η k := ⟨z.val,harmonic_level_incl η k I ne z.property⟩
  let eig (i : ι) (p : {p : ℕ // p.Prime ∧ ¬ p ∣ N}) : ℂ :=
    let w := harmonicRatPlace p.val
    (p.val:ℂ)^(n+1) * (Real.sqrt p.val:ℂ) * (harmonicEigen w (M w) (J w) (x w i):ℂ)
  obtain ⟨S,y,sum,mem⟩ := harmonic_pattern_split η n I Q ne dim ξ hs ha spec t z.property
  have axes : ∑ i ∈ S, harmonicAxisImage η n (y i) = c • f := by
    rw [← map_sum,sum]
    funext u
    exact upper u
  have red (i) : harmonicReducing η (Q i) := ⟨spec.closed i,spec.inv i⟩
  have irr (i) : ∀ Y, Y ≤ Q i → Y ≠ ⊥ → harmonicReducing η Y → Y = Q i :=
    fun Y sub nz hr => spec.irr i Y sub nz hr.1 hr.2
  have act (i) (hi : i ∈ S) (p : {p : ℕ // p.Prime ∧ ¬ p ∣ N}) :
      harmonicAxisHecke n p.val (harmonicAxisImage η n (y i)) =
        eig i p • harmonicAxisImage η n (y i) :=
    harmonic_axis_block_hecke η N n I lev M J (fun w => x w i) (Q i) (red i) (irr i)
      (slice i (mem i hi).2.2.2) (y i) (mem i hi).1 (mem i hi).2.1
      p.val p.property.1 p.property.2
  have scaled (p : {p : ℕ // p.Prime ∧ ¬ p ∣ N}) : harmonicAxisHecke n p.val (c • f) = b p.val • c • f := by
    rw [map_smul,harmonic_axis_new_hecke hf p.val p.property.1 p.property.2,smul_comm]
  have unram (i) (hi : i ∈ S) (w : FinitePlace ℚ) (away : ¬ harmonicRatNorm w ∣ N) :
      ((J w).label (x w i)).1 = 0 := by
    obtain ⟨fixed,memQ,nz,admitted⟩ := mem i hi
    have exponent := (lev w).trans (Nat.factorization_eq_zero_of_not_dvd away)
    have unit := harmonic_gauss_level_fixed η w (n+1) I ⟨(y i).val,fixed⟩ exponent
    exact harmonic_slice_unramified w η (M w) (J w) (x w i) (Q i) (red i) (irr i)
      (slice i admitted w) ⟨(y i).val,memQ,unit,nz⟩
  have separate (i) (hi : i ∈ S) (j) (hj : j ∈ S) :=
    harmonic_pattern_separate η n Q N M J x distinct spherical strong hN i j
      (mem i hi).2.2.2 (mem j hj).2.2.2
      (fun w away => ⟨unram i hi w away,unram j hj w away⟩)
  obtain ⟨i,hi,matchi,full⟩ := harmonic_pattern_isolate
    (fun p : {p : ℕ // p.Prime ∧ ¬ p ∣ N} => harmonicAxisHecke n p.val) eig (fun p => b p.val) S
    (fun i => harmonicAxisImage η n (y i)) (c • f)
    axes (smul_ne_zero cn (harmonic_axis_new_ne hf)) act scaled separate
  exact ⟨i,y i,(mem i hi).1,(mem i hi).2.1,fun u => congrFun full u,congrFun matchi⟩

end QuadraticTwists.Hilbert.Hecke
