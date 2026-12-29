import HilbertHarmonicCanonicalLine

/-! §22, line 5097. Identify a normalized classical expansion and
its entire twisted Dirichlet continuation from the prime recurrences.
Restrict the indexing equivalence to compute both counts. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Finset QuadraticTwists.Moments
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

theorem harmonic_classical_filter_card {ι κ : Type} {s : Finset ι} {t : Finset κ}
    (e : ↥s ≃ ↥t) (p : ι → Prop) (q : κ → Prop) [DecidablePred p] [DecidablePred q]
    (same : ∀ i : s, p i.val ↔ q (e i).val) :
    (s.filter p).card = (t.filter q).card := by
  refine card_bij (fun i hi => (e ⟨i,(mem_filter.mp hi).1⟩).val) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨(e _).property,(same _).mp (mem_filter.mp hi).2⟩
  · intro i hi j hj eq
    exact congrArg Subtype.val (e.injective (Subtype.ext eq))
  intro j hj
  obtain ⟨i,hi⟩ := e.surjective ⟨j,(mem_filter.mp hj).1⟩
  have hp : p i.val := (same i).mpr (by rw [hi]; exact (mem_filter.mp hj).2)
  exact ⟨i.val,mem_filter.mpr ⟨i.property,hp⟩,congrArg Subtype.val hi⟩

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace ℚ
local notation "W" => harmonicRatPlace
variable {ι κ : Type} (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
    (N : ℕ) (D : ℤ) (M : ∀ v : P, TracePlace v (mixedTraceChar v)
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (J : ∀ v, MixedFamily v (M v)) (x : ∀ v, ι → (M v).D.Ω)
set_option quotPrecheck false
local notation "sign" => (fun i p => squarefreeUnit ((J (W p)).label (x (W p) i)).2)
local notation "eig" => (fun i p => (harmonicEigen (W p) (M (W p)) (J (W p)) (x (W p) i):ℂ))
local notation "wt" => (fun n : ℕ => fun _ : InfinitePlace ℚ => 2*(n+1)+1)
local notation "cf" => (fun n (u : harmonicFiniteSmooth ν (wt n)) =>
  harmonicAxisPositive (harmonicUpperAxis (n+1) (harmonicRealization ν (wt n) u)))

theorem harmonic_classical_match (hN : N ≠ 0) (i : ι) (n : ℕ)
    (F G : ℂ → ℂ) (line : harmonicLineContinuation ν N D M J x i (n+1) F)
    (a l : ℕ → ℂ) (ε : ℕ → ℤˣ)
    (good : ∀ p : ℕ, p.Prime → ¬ p ∣ N → l p = eig i p)
    (bad : ∀ p ∈ N.primeFactors, ε p = sign i p)
    (law : harmonicEulerRow a (harmonicPrimeClassical N (n+1) l (fun p => (ε p:ℂ)))
      (harmonicSecondClassical N (n+1)))
    (diff : Differentiable ℂ G)
    (series : ∃ C : ℝ, ∀ s : ℝ, C < s → HasSum
      (fun m : ℕ => ((rationalKronecker D (m+1):ℂ) * a (m+1)) /
        (↑((m:ℝ)+1):ℂ)^(s:ℂ)) (G s)) :
    G = F ∧ ∀ u, harmonicLineLaw ν N M J x i (n+1) u →
      ∀ m : ℕ, 0 < m → a m = cf n u m / cf n u 1 := by
  have row : harmonicEulerRow a (harmonicPrimeClassical N (n+1) (eig i)
      (fun p => (labelSign ((J (W p)).label (x (W p) i)).2 : ℂ)))
      (harmonicSecondClassical N (n+1)) := by
    refine ⟨law.1,?_⟩
    intro p hp m hm
    rw [law.2 p hp m hm]
    have eq : harmonicPrimeClassical N (n+1) l (fun p => (ε p:ℂ)) p =
        harmonicPrimeClassical N (n+1) (eig i)
          (fun p => (labelSign ((J (W p)).label (x (W p) i)).2 : ℂ)) p := by
      unfold harmonicPrimeClassical
      by_cases hd : p ∣ N
      · simp only [if_pos hd,if_pos hd,bad p (Nat.mem_primeFactors.mpr ⟨hp,hd,hN⟩)]
        cases ((J (W p)).label (x (W p) i)).2 <;> norm_num [squarefreeUnit,labelSign]
      rw [if_neg hd,if_neg hd,good p hp hd]
    rw [eq]
  have same : ∀ u, harmonicLineLaw ν N M J x i (n+1) u →
      ∀ m : ℕ, 0 < m → a m = cf n u m / cf n u 1 :=
    fun _ hu => harmonic_euler_row_unique row hu.2
  refine ⟨harmonic_line_unique ν N D M J x i (n+1) ?_ line,same⟩
  obtain ⟨_,u,hu,_⟩ := line
  obtain ⟨C,hC⟩ := series
  refine ⟨diff,u,hu,C,fun s hs => ?_⟩
  convert hC s hs using 1
  funext m
  unfold harmonicClassTerm
  rw [same u hu _ (Nat.succ_pos _)]


theorem harmonic_classical_density (hN : Squarefree N)
    (s : ℕ → Finset ι) (t : ℕ → Finset κ)
    (e : ∀ n, ↥(s n) ≃ ↥(t n))
    (tw : ι → ι) (L : ι → ℂ → ℂ)
    (line : ∀ n, ∀ i ∈ s n, harmonicLineContinuation ν N D M J x i (n+1)
      (fun z => L (tw i) (z - (((n+1:ℕ):ℂ)+1/2))))
    (G : ℕ → κ → ℂ → ℂ) (a l : ℕ → κ → ℕ → ℂ) (ε : ℕ → κ → ℕ → ℤˣ)
    (good : ∀ n (i : s n), ∀ p : ℕ, p.Prime → ¬ p ∣ N → l n (e n i).val p = eig i.val p)
    (bad : ∀ n (i : s n), ∀ p ∈ N.primeFactors, ε n (e n i).val p = sign i.val p)
    (law : ∀ n, ∀ j ∈ t n, harmonicEulerRow (a n j)
      (harmonicPrimeClassical N (n+1) (l n j) (fun p => (ε n j p:ℂ)))
      (harmonicSecondClassical N (n+1)))
    (diff : ∀ n, ∀ j ∈ t n, Differentiable ℂ (G n j))
    (series : ∀ n, ∀ j ∈ t n, ∃ C : ℝ, ∀ y : ℝ, C < y → HasSum
      (fun m : ℕ => ((rationalKronecker D (m+1):ℂ) * a n j (m+1)) /
        (↑((m:ℝ)+1):ℂ)^(y:ℂ)) (G n j y)) :
    let Y := fun (_ : ℕ) i => L (tw i) (1/2)
    let Z := fun n j => G n j ((n:ℂ)+2)
    (∀ n (i : s n), G n (e n i).val = (fun z => L (tw i.val) (z - (((n+1:ℕ):ℂ)+1/2))) ∧
      Z n (e n i).val = Y n i.val ∧
      (∃ u, harmonicLineLaw ν N M J x i.val (n+1) u) ∧
      ∀ u, harmonicLineLaw ν N M J x i.val (n+1) u →
        ∀ m : ℕ, 0 < m → a n (e n i).val m = cf n u m / cf n u 1) ∧
    ∀ (pattern : (↥N.primeFactors → ℤˣ) → Prop) (h : ℕ → ℝ),
      let K := fun n : ℕ => 2*((n:ℝ)+2)
      let src := fun n => (s n).filter fun i => pattern (fun p => sign i p.val)
      let dst := fun n => (t n).filter fun j => pattern (fun p => ε n j p.val)
      (∀ n, (src n).card = (dst n).card ∧
        (harmonicFullEvent K h src Y n).card = (harmonicFullEvent K h dst Z n).card) ∧
      ∀ f : ℕ → ℕ,
        (1/4 ≤ liminf (fun j =>
          ((harmonicFullEvent K h src Y (f j)).card:ℝ) / (src (f j)).card) atTop) →
        1/4 ≤ liminf (fun j =>
          ((harmonicFullEvent K h dst Z (f j)).card:ℝ) / (dst (f j)).card) atTop := by
  intro Y Z
  have matchAt (n) (i : s n) := harmonic_classical_match ν N D M J x hN.ne_zero i.val n
    _ _ (line n i.val i.property) _ _ _ (good n i) (bad n i)
    (law n _ (e n i).property) (diff n _ (e n i).property) (series n _ (e n i).property)
  have center (n) (i : s n) : Z n (e n i).val = Y n i.val := by
    unfold Z Y
    rw [(matchAt n i).1]
    apply congrArg (L (tw i.val))
    push_cast
    ring
  refine ⟨fun n i => ⟨(matchAt n i).1,center n i,?_,(matchAt n i).2⟩,?_⟩
  · obtain ⟨_,u,hu,_⟩ := line n i.val i.property
    exact ⟨u,hu⟩
  intro pattern h K src dst
  have pres (n) (i : s n) : (fun p : ↥N.primeFactors => sign i.val p.val) =
      (fun p => ε n (e n i).val p.val) := funext fun p => (bad n i p.val p.property).symm
  have cards (n) : (src n).card = (dst n).card ∧
      (harmonicFullEvent K h src Y n).card = (harmonicFullEvent K h dst Z n).card := by
    constructor
    · exact harmonic_classical_filter_card (e n) _ _ fun i => by rw [pres n i]
    unfold harmonicFullEvent src dst
    rw [filter_filter,filter_filter]
    apply harmonic_classical_filter_card (e n)
    intro i
    rw [pres n i,center n i]
  refine ⟨cards,fun f bound => ?_⟩
  simp_rw [show ∀ n, (src n).card = (dst n).card from fun n => (cards n).1,
    show ∀ n, (harmonicFullEvent K h src Y n).card = (harmonicFullEvent K h dst Z n).card from
      fun n => (cards n).2] at bound
  exact bound

end QuadraticTwists.Hilbert.Hecke

