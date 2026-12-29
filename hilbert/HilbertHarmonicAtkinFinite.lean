import HilbertHarmonicIntegralLevel
import HilbertHarmonicSteinbergTensor

/-! §30, lines 7022–7027. The finite action of the prime Atkin–Lehner matrix. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Finset ContinuousLinearMap
open scoped Classical InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace ℚ
theorem harmonic_atkin_matrix (N p : ℕ) (hN : Squarefree N) (hp : p.Prime) (dv : p ∣ N) :
    ∃ b d : ℤ, (p:ℤ)*d-((N/p:ℕ):ℤ)*b = 1 ∧
      ∃ W : (LocalMat ℚ)ˣ, W.val = !![(p:ℚ),b;N,(p:ℚ)*d] := by
  let m := N/p
  have hm : p*m = N := Nat.mul_div_cancel' dv
  have cop := Nat.coprime_of_squarefree_mul (show Squarefree (p*m) by rwa [hm])
  let b := -Nat.gcdB p m
  let d := Nat.gcdA p m
  have bez : (p:ℤ)*d-(m:ℤ)*b = 1 := by
    rw [show b = -Nat.gcdB p m from rfl,mul_neg,sub_neg_eq_add,← Nat.gcd_eq_gcd_ab,cop.gcd_eq_one]
    rfl
  have ne : (!![(p:ℚ),b;N,(p:ℚ)*d] : LocalMat ℚ).det ≠ 0 := by
    have eq : (p:ℚ)*d-(m:ℚ)*b = 1 := by exact_mod_cast bez
    have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    simp [Matrix.det_fin_two]
    rw [← hm,Nat.cast_mul]
    convert hp' using 2
    linear_combination (p:ℚ) * eq
  exact ⟨b,d,bez,Matrix.GeneralLinearGroup.mkOfDetNeZero _ ne,rfl⟩

theorem harmonic_atkin_int (w : P) (x : ℤ) : ‖(x:fieldAt w)‖ ≤ 1 := by
  cases x with
  | ofNat t => simpa using harmonic_crt_nat w t
  | negSucc t => simpa only [Int.cast_negSucc,norm_neg,Nat.cast_add,Nat.cast_one]
      using harmonic_crt_nat w (t+1)

section
variable (N p : ℕ) (hp : p.Prime) (dv : p ∣ N)
    (b d : ℤ) (bez : (p:ℤ)*d-((N/p:ℕ):ℤ)*b = 1)
    (W : (LocalMat ℚ)ˣ) (mat : W.val = !![(p:ℚ),b;N,(p:ℚ)*d])
local notation "U" => finiteDiagonal ℚ (localClass W)
include hp dv bez mat
theorem harmonic_atkin_away (w : P) (away : harmonicRatNorm w ≠ p) :
    U w ∈ kOneImage w (N.factorization (harmonicRatNorm w)) := by
  let m := N/p
  have hm : p*m = N := Nat.mul_div_cancel' dv
  have h : (p:fieldAt w)*d-(m:fieldAt w)*b = 1 := by
    simpa [m] using congrArg (Int.cast : ℤ → fieldAt w) bez
  let B : LocalMat (fieldAt w) := !![(p:fieldAt w),b;N,(p:fieldAt w)*d]
  have hd : B.det = p := by
    simp [B,Matrix.det_fin_two,← hm]
    linear_combination (p:fieldAt w) * h
  let y : InvertibleAt w := ⟨B,by rw [hd]; exact harmonic_axis_nonzero w p hp.pos⟩
  rw [kOneImage_eq]
  refine ⟨y,?_,?_⟩
  · change levelRep w _ y
    have hu := harmonic_local_other w p hp away
    refine ⟨by change ‖B.det‖ = 1; rw [hd,hu],hu.le,harmonic_atkin_int w b,?_,?_⟩
    · obtain ⟨r,hr⟩ := Nat.ordProj_dvd N (harmonicRatNorm w)
      change ‖(N:fieldAt w)‖ ≤ ((harmonicRatNorm w:ℝ)^N.factorization (harmonicRatNorm w))⁻¹
      conv_lhs => rw [hr]
      rw [Nat.cast_mul,Nat.cast_pow,norm_mul,norm_pow,harmonic_local_generator,inv_pow]
      exact mul_le_of_le_one_right (by positivity) (harmonic_crt_nat w r)
    change ‖(p:fieldAt w)*d‖ ≤ 1
    rw [norm_mul,hu,one_mul]
    exact harmonic_atkin_int w d
  change localClass (detUnit y) = localClass (mapUnits₂ (finiteEmbedding w) W)
  apply congrArg localClass
  apply Units.ext
  rw [detUnit_val,mapUnits₂_val,mat]
  ext i j
  fin_cases i <;> fin_cases j
  · exact (map_natCast (finiteEmbedding w) p).symm
  · exact (map_intCast (finiteEmbedding w) b).symm
  · exact (map_natCast (finiteEmbedding w) N).symm
  · change (p:fieldAt w) * d = finiteEmbedding w ((p:ℚ)*d)
    rw [map_mul,map_natCast,map_intCast]

theorem harmonic_atkin_here (w : P) (hw : harmonicRatNorm w = p) :
    ∃ k ∈ kOneImage w 1, U w = k * harmonicSteinbergW w p hp := by
  let m := N/p
  have hm : p*m = N := Nat.mul_div_cancel' dv
  have h : (p:fieldAt w)*d-(m:fieldAt w)*b = 1 := by
    simpa [m] using congrArg (Int.cast : ℤ → fieldAt w) bez
  let B : LocalMat (fieldAt w) := !![-(b:fieldAt w),1;-(p:fieldAt w)*d,m]
  have hd : B.det = 1 := by simp [B,Matrix.det_fin_two]; linear_combination h
  let y : InvertibleAt w := ⟨B,by rw [hd]; exact one_ne_zero⟩
  refine ⟨localClass (detUnit y),?_,?_⟩
  · rw [kOneImage_eq]
    refine ⟨y,?_,rfl⟩
    change levelRep w 1 y
    refine ⟨by change ‖B.det‖ = 1; rw [hd,norm_one],?_,norm_one.le,?_,harmonic_crt_nat w m⟩
    · simpa [y,B] using harmonic_atkin_int w b
    change ‖-(p:fieldAt w)*d‖ ≤ ((harmonicRatNorm w:ℝ)^1)⁻¹
    rw [norm_mul,norm_neg,← hw,harmonic_local_generator,pow_one]
    exact mul_le_of_le_one_right (by positivity) (harmonic_atkin_int w d)
  have hn := harmonic_axis_nonzero w p hp.pos
  let u : InvertibleAt w := ⟨!![(p:fieldAt w)⁻¹,0;0,(p:fieldAt w)⁻¹],
    by simp [Matrix.det_fin_two,hn]⟩
  have hu : localClass (detUnit u) = 1 := by
    apply (QuotientGroup.eq_one_iff (N:=localScalars (fieldAt w)) _).mpr
    refine ⟨Units.mk0 _ (inv_ne_zero hn),?_⟩
    rw [detUnit_val]
    ext i k
    fin_cases i <;> fin_cases k <;> simp [u]
  change localClass (mapUnits₂ (finiteEmbedding w) W) = _
  rw [← mul_one (localClass (mapUnits₂ _ W)),← hu,harmonicSteinbergW,← map_mul,← map_mul]
  apply congrArg localClass
  apply Units.ext
  simp only [Units.val_mul,detUnit_val,mapUnits₂_val,mat]
  have mapB : (finiteEmbedding w).mapMatrix !![(p:ℚ),b;N,(p:ℚ)*d] =
      (!![(p:fieldAt w),b;N,(p:fieldAt w)*d] : LocalMat (fieldAt w)) := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact map_natCast (finiteEmbedding w) p
    · exact map_intCast (finiteEmbedding w) b
    · exact map_natCast (finiteEmbedding w) N
    · change finiteEmbedding w ((p:ℚ)*d) = (p:fieldAt w) * d
      rw [map_mul,map_natCast,map_intCast]
  rw [mapB,← hm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [u,y,B,frickeRep,Matrix.mul_apply,Fin.sum_univ_two,hn,mul_comm]
end

theorem harmonic_atkin_fixed (w : P) {τ : fieldAt w → ℂ} {d : ℕ}
    (L : TracePlace w τ d) (J : MixedFamily w L) (σ : L.D.Ω)
    (g : LocalPGL (fieldAt w)) (hg : g ∈ kOneImage w (J.label σ).1) :
    L.D.ρ σ (originalEquiv w L g) (oldVector (J.family.table σ).table 0) =
      oldVector (J.family.table σ).table 0 := by
  rw [kOneImage_eq] at hg
  obtain ⟨m,hm,rfl⟩ := hg
  exact (J.family.table σ).fixed m hm

variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)
local notation "R" => traceRight (finitePGLHaar ℚ) ν
variable (Nlev : ℕ) (D : ℤ) (hN : Squarefree Nlev) (hD : rationalFundamental D)
local notation "S" => patternPrimes Nlev D
local notation "B₀" => D.natAbs.primeFactors
local notation "E" => harmonicRatSupport Nlev D
variable (A : ∀ w : P, HarmonicKirillovData w)
local notation "M" => (fun w => harmonicKirillovPlace w (A w))
variable (J : ∀ w, MixedFamily w (harmonicKirillovPlace w (A w)))
variable {ι : Type} (component : ∀ w, ι → (harmonicKirillovPlace w (A w)).D.Ω)
local notation "k" => (fun n : ℕ => fun _ : InfinitePlace ℚ => 2*(n+1)+1)
local notation "u₀" => (fun (i : ι) (v : E) => harmonicAxisNew M J (fun w => component w i) v)
local notation "u₂" => (fun (i : ι) (v : E) => (‖u₀ i v‖ : ℂ)⁻¹ • u₀ i v)

include hN hD in
theorem harmonic_packet_atkin
    (n : ℕ) {L₀ : Finset ι} (a : L₀)
    {B : Set (Ideal (𝓞 ℚ))} {K : ℝ} {r : Places B K → ℕ} {x : ι → Places B K → ℝ}
    (Q : PacketModel E mixedTraceChar (fun w _ => M w) (fun w _ => component w)
      L₀ r x ν (k n) H)
    (hr : Q.ρ = R) (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ B)
    (cond : ∀ w, ((J w).label (component w a.val)).1 = Nlev.factorization (harmonicRatNorm w))
    (v : harmonicFiniteSmooth ν (k n)) (eq : v.val = Q.vector a (u₂ a.val))
    (p : ℕ) (hp : p.Prime) (dv : p ∣ Nlev)
    (b d : ℤ) (bez : (p:ℤ)*d-((Nlev/p:ℕ):ℤ)*b = 1)
    (W : (LocalMat ℚ)ˣ) (mat : W.val = !![(p:ℚ),b;Nlev,(p:ℚ)*d]) :
    let g := finiteDiagonal ℚ (localClass W)
    let e := (labelSign ((J (harmonicRatPlace p)).label (component (harmonicRatPlace p) a.val)).2 : ℂ)
    let φ := harmonicRealization ν (k n) v
    ∀ y, φ (quotientRight (diagonalPGL ℚ).range (g,1) y) = e * φ y ∧
         φ (quotientRight (diagonalPGL ℚ).range (g⁻¹,1) y) = e * φ y := by
  intro g e φ
  have hwp := (harmonic_rat_place p hp).2
  have mem : harmonicRatPlace p ∈ E := by
    rw [harmonic_rat_support_iff Nlev D hN hD,harmonic_rat_dvd,hwp]
    exact dvd_mul_of_dvd_left dv _
  let j : E := ⟨harmonicRatPlace p,mem⟩
  have cyl : g ∈ finiteCylinder E := by
    intro w hw
    have ne : harmonicRatNorm w ≠ p := by
      intro h
      apply hw
      rw [← harmonic_rat_inverse w,h]
      exact mem
    have m := harmonic_atkin_away Nlev p hp dv b d bez W mat w ne
    rw [show Nlev.factorization (harmonicRatNorm w) = 0 from harmonic_rat_outside Nlev D hN hD w hw,kOneImage_zero] at m
    exact m
  have act : R (g,1) v.val = e • v.val := by
    rw [eq,harmonic_packet_cylinder ν (k n) Q hr bad a (u₂ a.val) g cyl]
    let F := pairMultilinear (Q.vector a) (Q.vector_pair a)
    have scalar : Q.vector a (Function.update (u₂ a.val) j (e • u₂ a.val j)) =
        e • Q.vector a (u₂ a.val) := by
      exact (F.map_update_smul (u₂ a.val) j e (u₂ a.val j)).trans (by rw [Function.update_eq_self]; rfl)
    rw [← scalar]
    apply congrArg (Q.vector a)
    funext w
    by_cases h : w = j
    · subst w
      rw [Function.update_self]
      have hc : ((J j.val).label (component j.val a.val)).1 = 1 := by
        rw [cond,show harmonicRatNorm j.val = p from hwp]
        exact Nat.factorization_eq_one_of_squarefree hN hp dv
      obtain ⟨u,hu,prod⟩ := harmonic_atkin_here Nlev p hp dv b d bez W mat j.val hwp
      change g j.val = _ at prod
      rw [prod,map_mul,(M j.val).D.rep,map_smul]
      have hf := harmonic_steinberg_local_fricke j.val (M j.val) (J j.val)
        (component j.val a.val) p hp hwp hc
      rw [← hc] at hu
      have fixed := harmonic_atkin_fixed j.val (M j.val) (J j.val) (component j.val a.val) u hu
      unfold harmonicAxisNew
      simp only [hf,map_smul,fixed]
      exact smul_comm _ _ _
    rw [Function.update_of_ne h,map_smul]
    have ne : harmonicRatNorm w.val ≠ p := by
      intro he
      exact h (Subtype.ext ((harmonic_rat_inverse w.val).symm.trans (congrArg harmonicRatPlace he)))
    have hm := harmonic_atkin_away Nlev p hp dv b d bez W mat w.val ne
    rw [← cond] at hm
    exact congrArg (_ • ·) (harmonic_atkin_fixed w.val (M w.val) (J w.val) (component w.val a.val) _ hm)
  have square : e * e = 1 := by
    unfold e
    cases ((J (harmonicRatPlace p)).label (component (harmonicRatPlace p) a.val)).2 <;> norm_num [labelSign]
  have inv : R (g⁻¹,1) v.val = e • v.val := by
    apply (R (g,1)).injective
    rw [← traceRight_mul,Prod.mk_mul_mk,mul_inv_cancel,one_mul,
      show ((1,1) : TraceGroup ℚ) = 1 from rfl,traceRight_one,map_smul,act,smul_smul,square,one_smul]
  intro y
  have atY (t : FinitePGL ℚ) (h : R (t,1) v.val = e • v.val) :
      φ (quotientRight (diagonalPGL ℚ).range (t,1) y) = e * φ y := by
    have ht : (⟨R (t,1) v.val,harmonic_finite_translate ν (k n) t v⟩ :
        harmonicFiniteSmooth ν (k n)) = e • v := Subtype.ext h
    unfold φ
    rw [← harmonic_realization_translate,ht,map_smul]
    rfl
  exact ⟨atY g act,atY g⁻¹ inv⟩

end QuadraticTwists.Hilbert.Hecke
