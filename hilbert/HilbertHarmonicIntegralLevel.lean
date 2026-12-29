import HilbertHarmonicPacketForms
import HilbertHarmonicLevelCRT

/-! §22, lines 5090–5097. The finite level and the archimedean action of
integral determinant-one matrices on the original packet. -/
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
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))

def harmonicIntegralUnit (K : Type) [Field K] (a b c d : ℤ)
    (det : a*d-b*c = 1) : (LocalMat K)ˣ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(a:K),b;c,d] (by
    simp [Matrix.det_fin_two,← Int.cast_mul,← Int.cast_sub,det])

theorem harmonic_integral_map {K L : Type} [Field K] [Field L]
    (f : K →+* L) (a b c d : ℤ) (det : a*d-b*c = 1) :
    mapUnits₂ f (harmonicIntegralUnit K a b c d det) = harmonicIntegralUnit L a b c d det := by
  apply Units.ext
  rw [mapUnits₂_val]
  change f.mapMatrix !![(a:K),b;c,d] = !![(a:L),b;c,d]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply]

theorem harmonic_integral_level (N : ℕ) (I : Ideal (𝓞 ℚ))
    (exponent : ∀ w, localExponent I w ≤ N.factorization (harmonicRatNorm w))
    (a b c d : ℤ) (det : a*d-b*c = 1) (hc : (N:ℤ) ∣ c) :
    finiteDiagonal ℚ (localClass (harmonicIntegralUnit ℚ a b c d det)) ∈ KLLevelSet I := by
  intro w
  rw [kOneImage_eq]
  have unit (x : ℤ) : ‖(x:fieldAt w)‖ ≤ 1 := by
    cases x with
    | ofNat t => simpa using harmonic_crt_nat w t
    | negSucc t => simpa only [Int.cast_negSucc,norm_neg,Nat.cast_add,Nat.cast_one]
        using harmonic_crt_nat w (t+1)
  have hd : (!![(a:fieldAt w),b;c,d] : LocalMat (fieldAt w)).det = 1 := by
    simp [Matrix.det_fin_two,← Int.cast_mul,← Int.cast_sub,det]
  let γ : InvertibleAt w := ⟨!![(a:fieldAt w),b;c,d],by rw [hd]; exact one_ne_zero⟩
  refine ⟨γ,?_,?_⟩
  · change levelRep w (localExponent I w) γ
    refine ⟨by change ‖(!![(a:fieldAt w),b;c,d] : LocalMat (fieldAt w)).det‖ = 1
               rw [hd,norm_one],unit a,unit b,?_,unit d⟩
    have dv : harmonicRatNorm w ^ localExponent I w ∣ N :=
      dvd_trans (pow_dvd_pow _ (exponent w)) (Nat.ordProj_dvd N (harmonicRatNorm w))
    obtain ⟨r,hr⟩ := dvd_trans (show (harmonicRatNorm w:ℤ) ^ localExponent I w ∣ (N:ℤ)
      by exact_mod_cast dv) hc
    change ‖(c:fieldAt w)‖ ≤ ((harmonicRatNorm w:ℝ) ^ localExponent I w)⁻¹
    rw [hr,Int.cast_mul,Int.cast_pow,Int.cast_natCast,norm_mul,norm_pow,
      harmonic_local_generator,inv_pow]
    exact mul_le_of_le_one_right (by positivity) (unit r)
  change localClass (detUnit γ) = localClass (mapUnits₂ (finiteEmbedding w) _)
  rw [harmonic_integral_map]
  exact congrArg localClass (Units.ext rfl)

theorem harmonic_integral_action (N : ℕ) (I : Ideal (𝓞 ℚ))
    (exponent : ∀ w, localExponent I w ≤ N.factorization (harmonicRatNorm w))
    (φ : TraceQuotient ℚ → ℂ)
    (lev : ∀ a ∈ KLLevelSet I, ∀ y, φ (quotientRight (diagonalPGL ℚ).range (a,1) y) = φ y)
    (a b c d : ℤ) (det : a*d-b*c = 1) (hc : (N:ℤ) ∣ c)
    (g : InfinitePlace ℚ → RealPGL) :
    φ (q (1,fun j => realClass (harmonicIntegralUnit ℝ a b c d det) * g j)) = φ (q (1,g)) := by
  let γ := localClass (harmonicIntegralUnit ℚ a b c d det)
  let y : TraceGroup ℚ := (1,fun j => realClass (harmonicIntegralUnit ℝ a b c d det) * g j)
  have eq : diagonalPGL ℚ γ * (1,g) = y * (finiteDiagonal ℚ γ,1) := by
    apply Prod.ext
    · change finiteDiagonal ℚ γ * 1 = 1 * finiteDiagonal ℚ γ
      simp
    funext j
    change realClass (mapUnits₂ (realEmbedding j) (harmonicIntegralUnit ℚ a b c d det)) * g j =
      realClass (harmonicIntegralUnit ℝ a b c d det) * g j * 1
    rw [harmonic_integral_map,mul_one]
  have left : q (diagonalPGL ℚ γ * (1,g)) = q (1,g) :=
    leftProjection_smul (diagonalPGL ℚ).range ⟨_,⟨γ,rfl⟩⟩ (1,g)
  have right := lev (finiteDiagonal ℚ γ) (harmonic_integral_level N I exponent a b c d det hc) (q y)
  rw [quotientRight_project,← eq,left] at right
  exact right.symm

variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)
local notation "R" => traceRight (finitePGLHaar ℚ) ν
variable (Nlev : ℕ) (D : ℤ) (hN : Squarefree Nlev) (hD : rationalFundamental D)
local notation "S" => patternPrimes Nlev D
local notation "B₀" => D.natAbs.primeFactors
local notation "W" => harmonicRatPlace



local notation "E" => harmonicRatSupport Nlev D
variable (A : ∀ w : P, HarmonicKirillovData w)
local notation "M" => (fun w => harmonicKirillovPlace w (A w))
variable (J : ∀ w, MixedFamily w (harmonicKirillovPlace w (A w)))
variable {ι : Type} (component : ∀ w, ι → (harmonicKirillovPlace w (A w)).D.Ω)
local notation "k" => (fun n : ℕ => fun _ : InfinitePlace ℚ => 2*(n+1)+1)
local notation "u₀" => (fun (i : ι) (v : E) => harmonicAxisNew M J (fun w => component w i) v)
local notation "u₂" => (fun (i : ι) (v : E) => (‖u₀ i v‖ : ℂ)⁻¹ • u₀ i v)

theorem harmonic_packet_integral_action
    (n : ℕ) {L₀ : Finset ι} (a : L₀)
    {B : Set (Ideal (𝓞 ℚ))} {K : ℝ} {r : Places B K → ℕ} {x : ι → Places B K → ℝ}
    (Q : PacketModel E mixedTraceChar (fun w _ => M w) (fun w _ => component w)
      L₀ r x ν (k n) H)
    (hr : Q.ρ = R) (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ B)
    (model : ∀ j, harmonicDiskModel (ν j) (k n j))
    (cond : ∀ w, ((J w).label (component w a.val)).1 = Nlev.factorization (harmonicRatNorm w))
    (v : harmonicFiniteSmooth ν (k n)) (eq : v.val = Q.vector a (u₂ a.val))
    (a₀ b₀ c₀ d₀ : ℤ) (det : a₀*d₀-b₀*c₀ = 1) (hc : (Nlev:ℤ) ∣ c₀)
    (g : InfinitePlace ℚ → RealPGL) :
    let φ := harmonicRealization ν (k n) v
    φ (q (1,fun j => realClass (harmonicIntegralUnit ℝ a₀ b₀ c₀ d₀ det) * g j)) =
      φ (q (1,g)) := by
  let d := fun w : E => ((J w).label (component w a.val)).1
  let N := wwLevelIdeal E d
  have exponent (w : P) : localExponent N w ≤ Nlev.factorization (harmonicRatNorm w) := by
    rw [wwLevelIdeal_exponent]
    split
    · exact (cond w).le
    exact Nat.zero_le _
  have fixed : v.val ∈ KLFixed ν (harmonicArchSpace ν (k n)) N := by
    rw [eq]
    refine ⟨harmonic_packet_arch ν _ Q hr model a (u₂ a.val),?_⟩
    intro y hy
    have cyl : y ∈ finiteCylinder E := fun w _ => harmonic_level_unit_mem w N hy
    rw [harmonic_packet_cylinder ν (k n) Q hr bad a (u₂ a.val) y cyl]
    apply congrArg (Q.vector a)
    funext vv
    have h := hy vv.val
    rw [show N = wwLevelIdeal E d from rfl,wwLevelIdeal_exponent,dif_pos vv.property,kOneImage_eq] at h
    obtain ⟨m,hm,e⟩ := h
    rw [← e,map_smul]
    have eq : originalEquiv vv.val (M vv) (pglAtHomeo vv.val (projAt vv.val m)) =
        (M vv).H.e (projAt vv.val m) := by
      exact congrArg (M vv).H.e ((pglAtHomeo vv.val).symm_apply_apply (projAt vv.val m))
    rw [Function.comp_apply,eq]
    exact congrArg (fun z => (‖u₀ a.val vv‖ : ℂ)⁻¹ • z)
      (((J vv).family.table (component vv a.val)).fixed m hm)
  exact harmonic_integral_action Nlev N exponent _ ((harmonic_realization_level ν (k n) N v).mp fixed)
    a₀ b₀ c₀ d₀ det hc g

end QuadraticTwists.Hilbert.Hecke
