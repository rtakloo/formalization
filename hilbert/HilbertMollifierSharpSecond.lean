import HilbertMollifierQuarterError
import HilbertWWFixedSieve

/-! §28 lines 6515–6575. The sharp second moment from TT on the
actual reduced ideals. The bounded constant need not be divisible by B. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X : ℝ}
local notation "I" => Ideal (𝓞 F)
local notation "N" => Ideal.absNorm
set_option maxHeartbeats 1600000

def sharpSecond (S : Set I) (X : ℝ) (s : Finset ι) (w L : ι → ℝ) (f : ι → I → ℝ) :=
  ∑ i ∈ s, w i * L i ^ 2 *
    (∑ a ∈ eligible S X, sharpIdealX S X a * f i a / √(N a:ℝ))^2

def sharpTTHyp (S : Set I) (X K k B C : ℝ) (s : Finset ι) (w L : ι → ℝ)
    (f : ι → I → ℝ) (E : I → ℝ) :=
  ∀ u : Places S X → ℕ, (N (idealIndex u):ℝ) ≤ X^2 →
    ∑ i ∈ s, w i * L i ^ 2 * f i (idealIndex u) =
      2*k*tau u / √(N (idealIndex u):ℝ) * (B*(log K - log (N (idealIndex u):ℝ)/2) + C)
        + E (idealIndex u)

theorem sharp_second_expand (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    (s : Finset ι) (w L : ι → ℝ) (f : ι → I → ℝ)
    (law : ∀ i ∈ s, ∀ u : Places S X → ℕ, f i (idealIndex u) = Primes.basis u (fun q => f i q.val)) :
    sharpSecond S X s w L f =
    squareTraceError S X (sharpIdealX S X) (fun m => ∑ i ∈ s, w i * L i ^ 2 * f i m) := by
  unfold sharpSecond squareTraceError
  simp_rw [mul_sum]
  simp_rw [sum_comm (t:=s)]
  refine sum_congr rfl fun i hi => ?_
  rw [sq (∑ a ∈ eligible S X, _),sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  have ht : (awayIdeals S X).filter (fun d => d ∣ a ∧ d ∣ b) =
      (eligible S X).filter (fun d => d ∣ a ∧ d ∣ b) := by
    ext d
    simp only [mem_filter]
    exact ⟨fun h => ⟨eligible_of_dvd ha h.2.1,h.2⟩, fun h => ⟨eligible_away hs h.1,h.2⟩⟩
  have hh := ww_ideal_product (f i) (law i hi) (eligible_away hs ha) (eligible_away hs hb)
  rw [ht] at hh
  let x := sharpIdealX S X
  calc
    _ = x a * x b / (√(N a:ℝ)*√(N b:ℝ)) * (w i * L i ^ 2 * (f i a * f i b)) := by unfold x; ring
    _ = _ := by rw [hh,mul_sum,mul_sum]

theorem sharp_second_pair (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    (s : Finset ι) (w L : ι → ℝ) (f : ι → I → ℝ) (K k B C : ℝ) (E : I → ℝ)
    (tt : sharpTTHyp S X K k B C s w L f E) {a b : I} (ha : a ∈ eligible S X)
    (hb : b ∈ eligible S X) (x y : ℝ) :
    (∑ d ∈ (eligible S X).filter (fun d => d ∣ a ∧ d ∣ b),
      x*y / (√(N a:ℝ)*√(N b:ℝ)) *
        (∑ i ∈ s, w i * L i ^ 2 * f i (factorOut d a * factorOut d b))) =
    2*k*(B*(x*y*signedIdealEntry S X (log K) a b) + C*(x*y*ordinaryIdealKernel S X a b)) +
      ∑ d ∈ (eligible S X).filter (fun d => d ∣ a ∧ d ∣ b),
        x*y / (√(N a:ℝ)*√(N b:ℝ)) * E (factorOut d a * factorOut d b) := by
  unfold signedIdealEntry ordinaryIdealKernel
  simp only [sum_div,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hd,hda,hdb⟩ := mem_filter.mp hd
  let u := reducedDegree S X a b d
  have he : d^2 * idealIndex u = a*b := reduced_pair_degree ha hb hda hdb
  have hp (m : I) (hm : m ∈ eligible S X) : 0 < (N m:ℝ) ∧ (N m:ℝ) ≤ X := by
    obtain ⟨hn,hu,_⟩ := (awayIdeals_mem _).mp (eligible_away hs hm)
    exact ⟨by exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hn),hu⟩
  have hn : d ≠ 0 := ((awayIdeals_mem _).mp (eligible_away hs hd)).1
  have eq : factorOut d a * factorOut d b = idealIndex u := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    rw [he,sq,mul_mul_mul_comm d d,factor_spec hda,factor_spec hdb]
  have h := congrArg (fun m : I => (N m:ℝ)) he
  simp only [map_mul,map_pow,Nat.cast_mul,Nat.cast_pow] at h
  obtain ⟨pa,ua⟩ := hp a ha
  obtain ⟨pb,ub⟩ := hp b hb
  have pd := (hp d hd).1
  have pm : 0 < (N (idealIndex u):ℝ) := pos_of_mul_pos_right (h.symm ▸ mul_pos pa pb) (sq_nonneg _)
  have hu : (N (idealIndex u):ℝ) ≤ X^2 := by
    have ho : 1 ≤ (N d:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hn)
    refine (le_mul_of_one_le_left pm.le (one_le_pow₀ ho (n:=2))).trans ?_
    rw [h,sq]
    exact mul_le_mul ua ub pb.le (pa.le.trans ua)
  have hr : √(N a:ℝ)*√(N b:ℝ) = (N d:ℝ)*√(N (idealIndex u):ℝ) := by
    rw [← sqrt_mul pa.le,← h,sqrt_mul (sq_nonneg _),sqrt_sq pd.le]
  rw [← mul_sum,eq,tt u hu]
  have hh : 1 / (√(N a:ℝ)*√(N b:ℝ)) / √(N (idealIndex u):ℝ) =
      (N d:ℝ) / ((N a:ℝ)*(N b:ℝ)) := by
    rw [hr,← h]
    field_simp
    linear_combination -(N d:ℝ)^2 * sq_sqrt pm.le
  change _ = 2*k*(B*(x*y*(log K * ((N d:ℝ)*tau u / _) -
    (N d:ℝ)*tau u*(log (N (idealIndex u):ℝ)/2) / _)) + C*(x*y*((N d:ℝ)*tau u / _))) + _
  simp only [div_eq_mul_inv,mul_inv] at hh ⊢
  linear_combination 2*k*x*y*tau u*(B*(log K-log (N (idealIndex u):ℝ)/2)+C)*hh

def sharpQuadratic (S : Set I) (X r : ℝ) :=
  ∑ a ∈ eligible S X, ∑ b ∈ eligible S X,
    sharpIdealX S X a * sharpIdealX S X b * signedIdealEntry S X r a b

theorem sharp_ordinary_harmonic (S : Set I) (X : ℝ) :
    (∑ a ∈ eligible S X, ∑ b ∈ eligible S X,
      sharpIdealX S X a * sharpIdealX S X b * ordinaryIdealKernel S X a b) =
      idealHarmonic S X := by
  calc
    _ = sharpQuadratic S X 1 - sharpQuadratic S X 0 := by
      unfold sharpQuadratic
      simp only [← sum_sub_distrib]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      unfold signedIdealEntry
      ring
    _ = _ := by
      unfold sharpQuadratic idealHarmonic
      rw [sharpIdeal_contraction,sharpIdeal_contraction]
      ring

theorem sharp_second_identity (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    (s : Finset ι) (w L : ι → ℝ) (f : ι → I → ℝ) (K k B C : ℝ) (E : I → ℝ)
    (law : ∀ i ∈ s, ∀ u : Places S X → ℕ, f i (idealIndex u) = Primes.basis u (fun q => f i q.val))
    (tt : sharpTTHyp S X K k B C s w L f E) :
    sharpSecond S X s w L f =
      2*k*(B*sharpQuadratic S X (log K) + C*idealHarmonic S X) +
        squareTraceError S X (sharpIdealX S X) E := by
  rw [sharp_second_expand hs s w L f law,← sharp_ordinary_harmonic]
  unfold sharpQuadratic squareTraceError
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  simp only [← mul_sum (s:=s)]
  exact sharp_second_pair hs s w L f K k B C E tt ha hb _ _

theorem sharp_second_remainder (T : Finset (Ideal (𝓞 F))) (hT : ∀ p ∈ T, p ≠ ⊥ ∧ p.IsPrime)
    {κ A δ M D ε K C J : ℝ} (hκ : 0 ≤ κ) (hd : 0 < δ) (hd' : δ ≤ 1) (ha : 0 ≤ A)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ A * Y ^ (1 - δ))
    (hp : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    (he : 0 < ε) (hk : 1 ≤ K) (hx : 2 ≤ X) (hu : X^2 ≤ K^(2/3:ℝ))
    (hD : 0 ≤ D) (hC : |C| ≤ J)
    (s : Finset ι) (w L : ι → ℝ) (f : ι → I → ℝ) (B : ℝ) (E : I → ℝ)
    (law : ∀ i ∈ s, ∀ u : Places (T : Set (Ideal (𝓞 F))) X → ℕ, f i (idealIndex u) = Primes.basis u (fun q => f i q.val))
    (tt : sharpTTHyp T X K (excludedResidue T κ) B C s w L f E)
    (quarter : quarterBlocks T K D (ε/2) E) :
    let k := excludedResidue T κ
    let H := idealHarmonic (T : Set (Ideal (𝓞 F))) X
    let U := (2:ℝ)^T.card * (A + |κ|)
    let P := max M (log 2) + T.card
    let V := exp (14 * (P + 1)) * (|k| + U + U / δ)
    let Z := 8 * (k * log X + V) * (P + 1) + 2 * V * (log X + P) + k * (2 * P * log X)
    |sharpSecond T X s w L f - 2*k*B*H*(log K + log X)| ≤
      |2*k| *(|B| *(Z + V*log X) + J*H) +
        4*squareErrorCost (T : Set (Ideal (𝓞 F))) T.finite_toSet κ A δ M (ε/2)*D*K^(-1/3+ε)*X := by
  intro k H U P V Z
  have hx' : 1 ≤ X := by linarith
  let Q := sharpQuadratic (T : Set (Ideal (𝓞 F))) X (log K)
  have hq : |Q - (log K * H + k*(log X)^2)| ≤ Z :=
    sharpIdeal_count_estimate T hT hκ hd hd' ha count hp X (log K) hx'
  have hh : |H - k*log X| ≤ V := harmonic_estimate T hT hd hd' ha count hp X hx'
  have hh' : 0 ≤ H := sum_nonneg fun _ _ => by positivity
  have hr : |Q - H*(log K + log X)| ≤ Z + V*log X := by
    rw [show Q - H*(log K + log X) = Q - (log K * H + k*(log X)^2) -
      (H-k*log X)*log X by ring]
    refine (abs_sub _ _).trans (add_le_add hq ?_)
    rw [abs_mul,abs_of_nonneg (log_nonneg hx')]
    exact mul_le_mul_of_nonneg_right hh (log_nonneg hx')
  have herr := square_quarter_bound T.finite_toSet hT he hk hx hu hd ha hD count hp
    (fun a _ => sharp_square_cap a) quarter
  rw [sharp_second_identity (S:=(T : Set (Ideal (𝓞 F)))) hT s w L f K k B C E law tt]
  change |2*k*(B*Q+C*H) + _ - 2*k*B*H*(log K + log X)| ≤ _
  rw [add_sub_right_comm,show 2*k*(B*Q+C*H)-2*k*B*H*(log K + log X) =
    2*k*(B*(Q-H*(log K+log X))+C*H) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ herr)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
  rw [abs_mul,abs_mul C,abs_of_nonneg hh']
  exact add_le_add (mul_le_mul_of_nonneg_left hr (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hC hh')

end QuadraticTwists.Hilbert.Hecke
