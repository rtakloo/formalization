import HilbertHarmonicSteinbergTensor
import HilbertHarmonicRootProduct
import HilbertHarmonicIndexedVanishing
import HilbertHarmonicTwistEuler
import HilbertHarmonicTwistGram

/-! §22, line 5097. Recovering the ordered ray from the twisted local tables. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Classical InnerProductSpace
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000

local notation "P" => FinitePlace ℚ
local notation "W" => harmonicRatPlace
section
variable (w : P) {τ : fieldAt w → ℂ} {d : ℕ}
  (L : TracePlace w τ d) (A : MixedFamily w L)
set_option quotPrecheck false
local notation "R" => (fun i m => L.D.ρ i (L.H.e (projAt w m)))
local notation "v" => (fun i => oldVector (A.family.table i).table 0)

theorem harmonic_root_special (hc : BallConductor w τ d) (i : L.D.Ω)
    (hi : (A.label i).1 = 1) (p : ℕ) (hp : p.Prime) (hw : harmonicRatNorm w = p) :
    oldFirst (A.family.table i).table * (p:ℂ) = -(labelSign (A.label i).2:ℂ) := by
  obtain ⟨hn,hf,_⟩ := harmonic_new_line w L A i 1 hi
  have hg := harmonic_positive_gram w L A hc i 1 hi one_ne_zero _ _ hf hf
  let F := frickeRep w A.family.a A.family.ne 1
  let S := shiftRep w A.family.a A.family.ne 1
  let e := (labelSign (A.label i).2:ℂ)
  have flip := harmonic_family_flip w L A i
  rw [hi] at flip
  have cell (j : ℕ) :
      ⟪v i,e • L.D.ρ i (originalEquiv w L (harmonicSteinbergCell w j)) (v i)⟫_ℂ =
        oldFirst (A.family.table i).table * ⟪v i,v i⟫_ℂ := by
    let C : InvertibleAt w := ⟨!![(j:fieldAt w),1;-1,0],by simp [Matrix.det_fin_two]⟩
    let K : InvertibleAt w := ⟨!![1,-(j:fieldAt w);0,1],by simp [Matrix.det_fin_two]⟩
    have hk : levelRep w (A.label i).1 K := by
      simp [levelRep,K,Matrix.det_fin_two,harmonic_crt_nat w j]
    have fix : R i C (R i F (R i S (v i))) = v i := by
      rw [← L.D.rep,← L.D.rep,← L.H.mul,← L.H.mul]
      refine Eq.trans ?_ ((A.family.table i).fixed K hk)
      apply congrArg (fun g => L.D.ρ i (L.H.e g) (v i))
      symm
      apply Quotient.sound (s:=scalarRel w)
      refine ⟨Units.mk0 _ A.family.ne,?_⟩
      ext u t
      fin_cases u <;> fin_cases t <;>
        simp [F,S,C,K,shiftRep,diagAt,frickeRep,Matrix.smul_apply,
          Matrix.mul_apply,Fin.sum_univ_two,mul_comm]
    change ⟪v i,e • R i C (v i)⟫_ℂ = _
    have ui (m : InvertibleAt w) (x y : L.D.X i) : ⟪R i m x,R i m y⟫_ℂ = ⟪x,y⟫_ℂ :=
      ambient_unitary w L.D L.ψ L.P L.h L.H i _ x y
    have eq := ui C (R i F (R i S (v i))) (R i F (v i))
    rw [fix,ui F,flip,map_smul,hg] at eq
    exact eq
  have hs := harmonic_steinberg_local_sum w L A i p hp hw hi
  have sum := congrArg (fun z => ⟪v i,e • z⟫_ℂ) hs
  simp only [smul_add,Finset.smul_sum,inner_add_right,inner_sum,cell,smul_zero,
    inner_zero_right,sum_const,card_range,nsmul_eq_mul,inner_smul_right] at sum
  apply mul_right_cancel₀ (inner_self_ne_zero.mpr hn)
  change _ = -e * _
  linear_combination sum

theorem harmonic_root_spherical (hc : BallConductor w τ d)
    (D : ℤ) (hD : rationalFundamental D) (hw : ¬ (harmonicRatNorm w : ℤ) ∣ D)
    (i j : L.D.Ω) (U : L.D.X i ≃ₗᵢ[ℂ] L.D.X j)
    (tw : ∀ m z, R j m (U z) =
      harmonicRatUnram w (harmonic_rat_unit D hD w hw).unit m.val.det • U (R i m z))
    (hi : (A.label i).1 = 0) :
    oldFirst (A.family.table j).table * (Real.sqrt (harmonicRatNorm w):ℂ) =
      (rationalKronecker D (harmonicRatNorm w):ℂ) * (harmonicEigen w L A i:ℂ) := by
  obtain ⟨hj,_,c,_,_,hu⟩ := harmonic_unramified_kronecker D hD w hw L A i j U tw
  rw [hi] at hj
  have hv : U (v i) = c • v j := by simpa using hu 0
  obtain ⟨hn,_,hg⟩ := harmonic_gram_entry w L A hc i hi
  have hk := (harmonic_gram_entry w L A hc j hj).2.2
  let F := frickeRep w A.family.a A.family.ne 1
  have he : harmonicRatUnram w (harmonic_rat_unit D hD w hw).unit F.val.det =
      (rationalKronecker D (harmonicRatNorm w):ℂ) := by
    have det : F.val.det = A.family.a := by simp [F,frickeRep,Matrix.det_fin_two]
    rw [det,(harmonic_rat_unram w _).2.2 _ (by
      rw [← A.family.common i]; exact (A.family.fricke i).norm),IsUnit.unit_spec]
  have eq : (A.x j:ℂ) = (rationalKronecker D (harmonicRatNorm w):ℂ) * (A.x i:ℂ) := by
    apply mul_right_cancel₀ (inner_self_ne_zero (𝕜:=ℂ) |>.mpr hn)
    calc
      _ = ⟪U (v i),R j F (U (v i))⟫_ℂ := by
        rw [← U.inner_map_map (v i) (v i),hv,map_smul,inner_smul_left,inner_smul_right,
          inner_smul_left,inner_smul_right,hk]
        ring
      _ = _ := by rw [tw,he,inner_smul_right,U.inner_map_map,hg,mul_assoc]
  obtain ⟨_,a,b,_,_,hb,hx⟩ := harmonic_satake_coordinate w L A j hj
  have hnq : (Real.sqrt (harmonicRatNorm w):ℂ) ≠ 0 := by
    have := (harmonic_rat_prime w).pos
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast this)).ne'
  unfold harmonicRatNorm at hnq ⊢
  unfold oldFirst
  rw [if_pos (by omega),hb,mul_assoc,inv_mul_cancel₀ hnq,mul_one,← hx]
  simp only [harmonicEigen,Complex.ofReal_mul,eq,harmonicRatNorm]
  ring
end

theorem harmonic_root_order (a b : P → ℂ) (L : ℂ → ℂ) (ray : harmonicFullRay a b L) :
    ∃ c d : P → ℂ, harmonicFullRay c d L ∧ ∀ w,
      c w + d w = a w + b w ∧ c w * d w = a w * b w ∧ (a w * b w = 0 → d w = 0) := by
  let c := fun w => if a w * b w = 0 then a w + b w else a w
  let d := fun w => if a w * b w = 0 then 0 else b w
  have eq (w) : c w + d w = a w + b w ∧ c w * d w = a w * b w ∧ (a w * b w = 0 → d w = 0) := by
    by_cases h : a w * b w = 0 <;> simp only [c,d,if_pos,if_neg,h,add_zero,mul_zero,implies_true,true_and,not_false_eq_true,false_implies]
  obtain ⟨B,h⟩ := ray
  refine ⟨c,d,⟨B,?_⟩,eq⟩
  intro x hx
  rw [h x hx]
  exact tprod_congr fun w => harmonic_euler_roots w (eq w).1.symm (eq w).2.1.symm x

variable (M : ∀ w : P, TracePlace w (mixedTraceChar w)
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) w))
    (J : ∀ w, MixedFamily w (M w)) (i j : ∀ w, (M w).D.Ω)
set_option quotPrecheck false
local notation "signs" => (fun p => (labelSign ((J (W p)).label (i (W p))).2 : ℂ))
local notation "eig" => (fun p => (harmonicEigen (W p) (M (W p)) (J (W p)) (i (W p)):ℂ))

theorem harmonic_twisted_roots (N : ℕ) (hN : Squarefree N) (D : ℤ)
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
    (a b : P → ℂ) (roots : ∀ w, harmonicNewRoots w (M w) (J w) (j w) (a w) (b w))
    (L : ℂ → ℂ) (ray : harmonicFullRay a b L) :
    ∃ c d : P → ℂ, harmonicFullRay c d L ∧
      (∀ w, harmonicNewRoots w (M w) (J w) (j w) (c w) (d w)) ∧
      (∀ w, ‖c w‖ ≤ 1 ∧ ‖d w‖ ≤ 1) ∧ harmonicRayRoots N D eig signs (c ∘ W) (d ∘ W) := by
  obtain ⟨c,d,hr,eq⟩ := harmonic_root_order a b L ray
  have new (w) : harmonicNewRoots w (M w) (J w) (j w) (c w) (d w) :=
    ⟨(eq w).1.trans (roots w).1,(eq w).2.1.trans (roots w).2⟩
  refine ⟨c,d,hr,new,fun w => harmonic_new_bounds w (M w) (J w) (j w) (new w),?_⟩
  intro p hp
  simp only [Function.comp_apply]
  let w := W p
  have hw : harmonicRatNorm w = p := (harmonic_rat_place p hp).2
  have hi := cond w
  rw [hw] at hi
  have sum : c w + d w = oldFirst ((J w).family.table (j w)).table *
      (Real.sqrt (harmonicRatNorm w):ℂ) := (new w).1
  have drop (h : ((J w).label (j w)).1 ≠ 0) : d w = 0 :=
    (eq w).2.2 ((roots w).2.trans (if_neg h))
  by_cases hd : p ∣ D.natAbs
  · rw [if_pos hd]
    have ne : D.natAbs ≠ 0 := by
      rcases hD with h | ⟨t,rfl,_,ht⟩
      · exact h.2.ne_zero
      rw [Int.natAbs_mul]
      exact mul_ne_zero (by decide) ht.ne_zero
    have mem := Nat.mem_primeFactors.mpr ⟨hp,hd,ne⟩
    letI : Fact p.Prime := ⟨hp⟩
    letI : NeZero (rationalModulus D p) :=
      ⟨by rw [rational_modulus_pow]; exact pow_ne_zero _ hp.ne_zero⟩
    have small : ((J w).label (i w)).1 ≤ 1 := by
      rw [hi]
      by_cases hn : p ∣ N
      · exact (Nat.factorization_eq_one_of_squarefree hN hp hn).le
      rw [Nat.factorization_eq_zero_of_not_dvd hn]
      decide
    have hj := (harmonic_gauss_actual_scalar M J i j hD mem (U w) (ram p mem) (irr w) small).1
    have pos : 0 < rationalExponent D p := by unfold rationalExponent; split_ifs <;> decide
    have deep : 2 ≤ ((J w).label (j w)).1 := by rw [hj]; omega
    have hz := drop (by omega)
    rw [hz,add_zero,oldFirst,if_neg (by omega),zero_mul] at sum
    exact ⟨sum,hz⟩
  rw [if_neg hd]
  have hu : ¬ (harmonicRatNorm w:ℤ) ∣ D := by
    rw [hw]
    exact fun h => hd (by simpa using Int.natAbs_dvd_natAbs.mpr h)
  obtain ⟨hj,hs,_⟩ := harmonic_unramified_kronecker D hD w hu (M w) (J w)
    (i w) (j w) (U w) (un w hu)
  by_cases hn : p ∣ N
  · rw [if_pos hn]
    rw [Nat.factorization_eq_one_of_squarefree hN hp hn] at hi
    rw [hi] at hj
    rw [hw,hi,pow_one] at hs
    have hz := drop (by omega)
    rw [hz,add_zero,hw] at sum
    refine ⟨?_,hz⟩
    have sp := harmonic_root_special w (M w) (J w) (mixed_trace_exact w) (j w) hj p hp hw
    rw [hs] at sp
    have sq : (Real.sqrt p:ℂ)^2 = p := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg p)
    have nz : (Real.sqrt p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)).ne'
    rw [sum,eq_div_iff nz,mul_assoc,← pow_two,sq,sp,mul_neg]
  rw [if_neg hn]
  rw [Nat.factorization_eq_zero_of_not_dvd hn] at hi
  rw [hi] at hj
  have hsum := sum.trans (harmonic_root_spherical w (M w) (J w) (mixed_trace_exact w)
    D hD hu (i w) (j w) (U w) (un w hu) hi)
  rw [hw] at hsum
  have prod := (new w).2.trans (if_pos hj)
  let e := (rationalKronecker D p:ℂ)
  have sqe : e ^ 2 = 1 := by
    have h := harmonic_rat_unit D hD w hu
    rw [hw] at h
    unfold e
    rw [← h.unit_spec]
    rcases Int.units_eq_one_or h.unit with t|t <;> rw [t] <;> norm_num
  refine ⟨e*c w,e*d w,?_,?_,?_,?_⟩
  · rw [← mul_add,hsum]
    change e * (e * _) = _
    rw [← mul_assoc,← pow_two,sqe,one_mul]
  · rw [mul_mul_mul_comm,prod,← pow_two,sqe,mul_one]
  · change c w = e * (e * c w)
    rw [← mul_assoc,← pow_two,sqe,one_mul]
  · change d w = e * (e * d w)
    rw [← mul_assoc,← pow_two,sqe,one_mul]

end QuadraticTwists.Hilbert.Hecke
