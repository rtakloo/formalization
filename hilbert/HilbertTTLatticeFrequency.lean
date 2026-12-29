import HilbertTTLatticeVolume
import HilbertTTPoissonSummable

/-! §27, v1 lines 6403–6433. Frequencies of the torus ℝ^V/Λ are the trace
dual Λ^∨. Pairing a dual point with the ideal basis gives a bijection of
Λ^∨ with ℤ^V under which the torus characters become the exponentials
exp(−2πi⟨ξ,x⟩). With the fundamental domain, the quotient map and the
normalized volume this proves Poisson summation over Λ for the actual
packet and (eq:qpois) with no further input. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Oscillation Real
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 1600000

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem tt_pair_expand (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (y x : InfinitePlace F → ℝ) :
    ∑ w, y w * x w =
      ∑ v, (∑ w, y w * ttTorusBasis I v w) * (ttTorusBasis I).repr x v := by
  have h2 (w : InfinitePlace F) :
      x w = ∑ v, (ttTorusBasis I).repr x v * ttTorusBasis I v w := by
    have h := congrFun ((ttTorusBasis I).sum_repr x) w
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
    exact h.symm
  calc ∑ w, y w * x w
      = ∑ w, ∑ v, y w * ((ttTorusBasis I).repr x v * ttTorusBasis I v w) := by
        refine sum_congr rfl fun w _ => ?_
        rw [← mul_sum,← h2 w]
    _ = ∑ v, ∑ w, y w * ((ttTorusBasis I).repr x v * ttTorusBasis I v w) := sum_comm
    _ = _ := by
        refine sum_congr rfl fun v _ => ?_
        rw [sum_mul]
        exact sum_congr rfl fun w _ => by ring

theorem tt_torus_basis_arch (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (v : InfinitePlace F) :
    ttTorusBasis I v = arch IsTotallyReal.isReal
      (basisOfFractionalIdeal F I ((ttIndexEquiv I).symm v)) := by
  rw [ttTorusBasis,Basis.reindex_apply,tt_lattice_basis_apply]

omit [IsTotallyReal F] in
theorem tt_basis_mem (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (i : Module.Free.ChooseBasisIndex ℤ I) :
    (basisOfFractionalIdeal F I i : F) ∈ groupOf I.val := by
  rw [basisOfFractionalIdeal_apply]
  exact (fractionalIdealBasis F I.1 i).2

theorem tt_torus_character (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (n : InfinitePlace F → ℤ)
    (y x : InfinitePlace F → ℝ)
    (h : ∀ v, (n v : ℝ) = ∑ w, y w * ttTorusBasis I v w) :
    UnitAddTorus.mFourier (-n) (ttTorusMap I x) = ttCycle y x := by
  unfold ttCycle
  rw [tt_pair_expand I y x]
  simp_rw [← h]
  simp only [UnitAddTorus.mFourier,ContinuousMap.coe_mk,ttTorusMap,Pi.neg_apply,
    fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp only [div_one,mul_sum,sum_mul]
  exact sum_congr rfl fun v _ => by ring

def ttFreq (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (ξ : groupOf (FractionalIdeal.dual ℤ ℚ I.val)) (v : InfinitePlace F) : ℤ :=
  ((dual_dot IsTotallyReal.isReal I ξ.val).mp ξ.property _
    (tt_basis_mem I ((ttIndexEquiv I).symm v))).choose

theorem tt_freq_spec (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (ξ : groupOf (FractionalIdeal.dual ℤ ℚ I.val)) (v : InfinitePlace F) :
    (ttFreq I ξ v : ℝ) = ∑ w, arch IsTotallyReal.isReal ξ.val w * ttTorusBasis I v w := by
  rw [tt_torus_basis_arch]
  exact ((dual_dot IsTotallyReal.isReal I ξ.val).mp ξ.property _
    (tt_basis_mem I ((ttIndexEquiv I).symm v))).choose_spec

theorem tt_freq_injective (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Function.Injective (ttFreq I) := by
  intro ξ η h
  apply Subtype.ext
  have hy : arch IsTotallyReal.isReal ξ.val = arch IsTotallyReal.isReal η.val := by
    funext w
    have e1 := tt_pair_expand I (arch IsTotallyReal.isReal ξ.val) (Pi.single w 1)
    have e2 := tt_pair_expand I (arch IsTotallyReal.isReal η.val) (Pi.single w 1)
    simp_rw [← tt_freq_spec] at e1 e2
    rw [h,← e2] at e1
    simpa [Pi.single_apply] using e1
  exact (InfinitePlace.embedding_of_isReal
    (IsTotallyReal.isReal (Classical.arbitrary (InfinitePlace F)))).injective
    (congrFun hy (Classical.arbitrary (InfinitePlace F)))

theorem tt_freq_surjective (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Function.Surjective (ttFreq I) := by
  intro n
  let b := basisOfFractionalIdeal F I
  let c := (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) b
  let σ := ttIndexEquiv I
  let ξ : F := ∑ i, (n (σ i) : ℚ) • c i
  have htr (j : Module.Free.ChooseBasisIndex ℤ I) :
      Algebra.trace ℚ F (ξ * b j) = n (σ j) := by
    rw [← Algebra.traceForm_apply]
    simp only [ξ,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,c,
      LinearMap.BilinForm.apply_dualBasis_left]
    simp
  have hpair (v : InfinitePlace F) :
      (n v : ℝ) = ∑ w, arch IsTotallyReal.isReal ξ w * ttTorusBasis I v w := by
    rw [tt_torus_basis_arch]
    have h1 := arch_trace IsTotallyReal.isReal (ξ * b (σ.symm v))
    rw [htr,Equiv.apply_symm_apply] at h1
    simp only [arch,map_mul] at h1 ⊢
    rw [h1]
    simp
  have hmem : ξ ∈ groupOf (FractionalIdeal.dual ℤ ℚ I.val) := by
    rw [dual_dot IsTotallyReal.isReal I]
    intro a ha
    have hspan : arch IsTotallyReal.isReal a ∈
        Submodule.span ℤ (Set.range (ttTorusBasis I)) := by
      have h : arch IsTotallyReal.isReal a ∈ (ttArchMap I.val).range := ⟨⟨a,ha⟩,rfl⟩
      rw [← tt_lattice_span I,Submodule.mem_toAddSubgroup,
        ← Basis.range_reindex (ttLatticeBasis I) (ttIndexEquiv I)] at h
      exact h
    choose k hk using (Basis.mem_span_iff_repr_mem ℤ (ttTorusBasis I) _).mp hspan
    refine ⟨∑ v, n v * k v,?_⟩
    rw [tt_pair_expand I (arch IsTotallyReal.isReal ξ) (arch IsTotallyReal.isReal a)]
    push_cast
    refine sum_congr rfl fun v _ => ?_
    rw [← hpair v,← hk v]
    simp
  refine ⟨⟨ξ,hmem⟩,funext fun v => Int.cast_injective (α := ℝ) ?_⟩
  rw [tt_freq_spec]
  exact (hpair v).symm

def ttFreqEquiv (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (InfinitePlace F → ℤ) ≃ groupOf (FractionalIdeal.dual ℤ ℚ I.val) :=
  (Equiv.ofBijective (ttFreq I) ⟨tt_freq_injective I,tt_freq_surjective I⟩).symm

theorem tt_freq_character (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (n : InfinitePlace F → ℤ)
    (x : InfinitePlace F → ℝ) :
    UnitAddTorus.mFourier (-n) (ttTorusMap I x) =
      ttCycle (arch IsTotallyReal.isReal (ttFreqEquiv I n).val) x := by
  have hn : ttFreq I (ttFreqEquiv I n) = n :=
    Equiv.apply_symm_apply (Equiv.ofBijective (ttFreq I)
      ⟨tt_freq_injective I,tt_freq_surjective I⟩) n
  exact tt_torus_character I n _ x (fun v => by rw [← tt_freq_spec,hn])

theorem tt_ideal_poisson_full (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {L C : InfinitePlace F → ℝ} {b : ℕ} (a : ∀ j, LocalAxis (L j) (C j) b)
      (W : InfinitePlace F → ℝ) {K τ B : ℝ},
    1 ≤ K → (∀ j, 0 ≤ C j) → (∀ j, 0 < W j) → (∀ j, 1 ≤ L j) →
    Fintype.card (InfinitePlace F)+1 ≤ b → K^τ * (∏ j, L j) ≤ ∏ j, W j →
    1 < c*K^(τ/2:ℝ) → B ≤ τ/(2*Fintype.card (InfinitePlace F)) * b →
    HasSum (fun ξ : groupOf (FractionalIdeal.dual ℤ ℚ I.val) =>
      transform (packet a W) (arch IsTotallyReal.isReal ξ.val)/(idealCov I:ℂ))
      (∑' x : groupOf I.val, packet a W (arch IsTotallyReal.isReal x.val)) ∧
    ‖∑' x : groupOf I.val, packet a W (arch IsTotallyReal.isReal x.val)‖ ≤
      (∏ j, W j)/idealCov I*(∏ j, C j)/(∏ j, L j) +
      2 * ((4:ℝ)^Fintype.card (InfinitePlace F)+1) *
        ((∏ j, W j)/idealCov I*(∏ j, C j)*K^(-B)) := by
  haveI := tt_lattice_countable I
  obtain ⟨c,hc,h⟩ := tt_packet_poisson I
  refine ⟨c,hc,?_⟩
  intro L C b a W K τ B
  exact h _ (tt_lattice_domain I) (ttTorusMap I) (tt_torus_quotient I) (tt_torus_zero I)
    (tt_torus_kernel I) (tt_torus_volume I) (ttFreqEquiv I) (tt_freq_character I) a W

end QuadraticTwists.Hilbert.Hecke
