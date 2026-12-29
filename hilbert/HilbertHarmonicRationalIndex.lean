import HilbertHarmonicSquarefreeCharacter
import HilbertIdealResidueCount
import HilbertTTSphericalMass
import HilbertTTShellMass
import Mathlib.Data.Nat.Squarefree

/-! §30, lines 7022–7035. Rational prime indexing on the minimal
exceptional set, including shared primes and the dyadic place. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset MeasureTheory
open scoped Classical Multiplicative
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

local notation "P" => FinitePlace ℚ
local notation "R" => 𝓞 ℚ
local notation "I" => (fun n : ℕ => Ideal.span ({(n:R)} : Set R))
def harmonicRatNorm (v : P) : ℕ := Ideal.absNorm v.maximalIdeal.asIdeal
local notation "q" => harmonicRatNorm

theorem harmonic_rat_norm (n : ℕ) : Ideal.absNorm (I n) = n := by
  exact ideal_degree_one_span (Module.finrank_self ℚ) n

theorem harmonic_rat_dvd (v : P) (n : ℕ) : v.maximalIdeal.asIdeal ∣ I n ↔ q v ∣ n := by
  constructor
  · intro h
    simpa only [harmonic_rat_norm] using map_dvd Ideal.absNorm h
  rintro ⟨m,rfl⟩
  rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem,Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)

theorem harmonic_rat_prime (v : P) : (q v).Prime := by
  have h := NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  rw [Nat.prime_iff]
  refine ⟨(zero_lt_one.trans h).ne',by rw [Nat.isUnit_iff]; exact h.ne',?_⟩
  intro a b hd
  rw [← harmonic_rat_dvd,Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem,Nat.cast_mul] at hd
  rw [← harmonic_rat_dvd,← harmonic_rat_dvd,Ideal.dvd_iff_le,Ideal.dvd_iff_le,
    Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem]
  exact v.maximalIdeal.isPrime.mem_or_mem hd

def harmonicRatPrime (n : ℕ) (hn : n.Prime) : P :=
  FinitePlace.mk ⟨I n,Ideal.isPrime_of_irreducible_absNorm (by
    rw [harmonic_rat_norm]; exact (Nat.irreducible_iff_nat_prime _).mpr hn),
    by intro h; apply hn.ne_zero; rw [← harmonic_rat_norm n,h]; exact Ideal.absNorm_bot⟩

def harmonicRatPlace (n : ℕ) : P :=
  if hn : n.Prime then harmonicRatPrime n hn else harmonicRatPrime 2 Nat.prime_two

theorem harmonic_rat_place (p : ℕ) (hp : p.Prime) :
    (harmonicRatPlace p).maximalIdeal.asIdeal = I p ∧ q (harmonicRatPlace p) = p := by
  have h : (harmonicRatPlace p).maximalIdeal.asIdeal = I p := by
    rw [harmonicRatPlace,dif_pos hp,harmonicRatPrime,FinitePlace.maximalIdeal_mk]
  exact ⟨h,by rw [harmonicRatNorm,h,harmonic_rat_norm]⟩

theorem harmonic_rat_inverse (v : P) : harmonicRatPlace (q v) = v := by
  have h : (harmonicRatPlace (q v)).maximalIdeal.asIdeal ≤ v.maximalIdeal.asIdeal := by
    rw [(harmonic_rat_place _ (harmonic_rat_prime v)).1,← Ideal.dvd_iff_le,harmonic_rat_dvd]
  apply FinitePlace.equivHeightOneSpectrum.injective
  apply IsDedekindDomain.HeightOneSpectrum.ext_iff.mpr
  exact (harmonicRatPlace (q v)).maximalIdeal.isMaximal.eq_of_le
    v.maximalIdeal.isPrime.ne_top h

def harmonicRatEquiv : Nat.Primes ≃ P where
  toFun p := harmonicRatPlace p.val
  invFun v := ⟨q v,harmonic_rat_prime v⟩
  left_inv p := Subtype.ext (harmonic_rat_place _ p.property).2
  right_inv := harmonic_rat_inverse

variable (N : ℕ) (D : ℤ)
local notation "S" => patternPrimes N D
local notation "B" => D.natAbs.primeFactors
local notation "W" => harmonicRatPlace

theorem harmonic_rat_support_prime (p : ℕ) (hp : p ∈ B ∪ S) : p.Prime := by
  rcases mem_union.mp hp with h | h
  · exact Nat.prime_of_mem_primeFactors h
  exact Nat.prime_of_mem_primeFactors (mem_filter.mp h).1

theorem harmonic_rat_support_inj : Set.InjOn W (↑(B ∪ S) : Set ℕ) := by
  intro p hp r hr h
  exact (harmonic_rat_place p (harmonic_rat_support_prime N D p hp)).2.symm.trans
    ((congrArg q h).trans (harmonic_rat_place r (harmonic_rat_support_prime N D r hr)).2)

def harmonicRatSupport : Finset P := (N * D.natAbs).primeFactors.image W

theorem harmonic_rat_support (hN : Squarefree N) (hD : rationalFundamental D) :
    harmonicRatSupport N D = (B ∪ S).image W := by
  have hd : D.natAbs ≠ 0 := by
    rcases hD with h | ⟨d,rfl,_,hd⟩
    · exact h.2.ne_zero
    rw [Int.natAbs_mul]
    exact mul_ne_zero (by decide) hd.ne_zero
  unfold harmonicRatSupport
  congr 1
  ext p
  rw [Nat.primeFactors_mul hN.ne_zero hd,mem_union,mem_union,patternPrimes,mem_filter]
  by_cases hp : p ∈ N.primeFactors
  · have he : p ∈ B ↔ (p:ℤ) ∣ D := by
      rw [Nat.mem_primeFactors,Int.natAbs_dvd_natAbs.symm,Int.natAbs_natCast]
      simp [hd,Nat.prime_of_mem_primeFactors hp]
    rw [he]
    tauto
  simp [hp]

theorem harmonic_rat_support_iff (hN : Squarefree N) (hD : rationalFundamental D) (v : P) :
    v ∈ harmonicRatSupport N D ↔ v.maximalIdeal.asIdeal ∣ I (N * D.natAbs) := by
  have hd : D.natAbs ≠ 0 := by
    rcases hD with h | ⟨d,rfl,_,hd⟩
    · exact h.2.ne_zero
    rw [Int.natAbs_mul]
    exact mul_ne_zero (by decide) hd.ne_zero
  rw [harmonic_rat_dvd,harmonicRatSupport,mem_image]
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [(harmonic_rat_place p (Nat.prime_of_mem_primeFactors hp)).2]
    exact Nat.dvd_of_mem_primeFactors hp
  intro h
  exact ⟨q v,Nat.mem_primeFactors.mpr ⟨harmonic_rat_prime v,h,mul_ne_zero hN.ne_zero hd⟩,
    harmonic_rat_inverse v⟩

local notation "l₀" => (fun v : P => Nat.factorization N (q v))

theorem harmonic_rat_level (hN : Squarefree N) (p : ℕ) (hp : p ∈ S) : l₀ (W p) = 1 := by
  have h := (mem_filter.mp hp).1
  have hn := Nat.prime_of_mem_primeFactors h
  change Nat.factorization N (q (W p)) = 1
  rw [(harmonic_rat_place p hn).2]
  exact Nat.factorization_eq_one_of_squarefree hN hn (Nat.dvd_of_mem_primeFactors h)

theorem harmonic_rat_outside (hN : Squarefree N) (hD : rationalFundamental D)
    (v : P) (hv : v ∉ harmonicRatSupport N D) : l₀ v = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  apply hv
  rw [harmonic_rat_support_iff N D hN hD,harmonic_rat_dvd]
  exact dvd_mul_of_dvd_left hd _

theorem harmonic_rat_fe (n : ℕ) (b : P → LocalLabel) (Z : ℂ → ℂ) :
    harmonicStandardFE 1 (fun p : Nat.Primes => p.val) (fun _ : Unit => 2*(n+1))
      (fun p => b (harmonicRatEquiv p)) Z ↔
    harmonicStandardFE 1 q (fun _ : Unit => 2*(n+1)) b Z := by
  have hq : (fun p : Nat.Primes => p.val) = fun p => q (harmonicRatEquiv p) := by
    funext p
    exact (harmonic_rat_place p.val p.property).2.symm
  have hn := harmonicRatEquiv.tprod_eq (fun v => (q v:ℝ) ^ (b v).1)
  have hs := harmonicRatEquiv.tprod_eq (fun v => (labelSign (b v).2:ℂ))
  unfold harmonicStandardFE harmonicStandardConductor harmonicStandardRoot
  rw [hq,hn,hs]

/-- The unramified local character obtained directly from the valuation.
The exponent here is the negative of the order, which has the same
effect on a quadratic value. -/
def harmonicRatUnram (v : P) (u : ℤˣ) : fieldAt v →*₀ ℂ :=
  let f : Multiplicative ℤ →* ℂ :=
    { toFun := fun n => ((u:ℤ):ℂ) ^ n.toAdd
      map_one' := by simp
      map_mul' := by
        intro a b
        rw [toAdd_mul,zpow_add₀]
        exact_mod_cast u.ne_zero }
  (WithZero.lift' f).comp (Valued.v : Valuation (fieldAt v) ℤₘ₀).toMonoidWithZeroHom

theorem harmonic_rat_unram (v : P) (u : ℤˣ) :
    (∀ x ≠ 0, harmonicRatUnram v u x ^ 2 = 1) ∧
    (∀ x, ‖x‖ = 1 → harmonicRatUnram v u x = 1) ∧
    (∀ x, ‖x‖ = (q v:ℝ) → harmonicRatUnram v u x = ((u:ℤ):ℂ)) := by
  have hsq : ((u:ℤ):ℂ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or u with h|h <;> rw [h] <;> norm_num
  have ev (x : fieldAt v) (i : ℤ) (h : Valued.v x = ttVal i) :
      harmonicRatUnram v u x = ((u:ℤ):ℂ) ^ (-i) := by
    simp only [harmonicRatUnram,MonoidWithZeroHom.comp_apply,
      Valuation.toMonoidWithZeroHom_coe_eq_coe,h]
    rfl
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := tt_layer_cover (Valued.v : Valuation (fieldAt v) ℤₘ₀) (Units.mk0 x hx)
    rw [ev x i hi,← zpow_natCast _ 2,← zpow_mul,mul_comm (-i),zpow_mul,zpow_natCast,hsq,one_zpow]
  · intro x hx
    rw [ev x 0 (by simpa using (tt_norm_val v x 0).mp (by simpa using hx)),neg_zero,zpow_zero]
  intro x hx
  have h := (tt_norm_val v x⁻¹ 1).mp (by simp [hx,harmonicRatNorm,Real.rpow_neg_one])
  rw [map_inv₀,Nat.cast_one] at h
  have he : Valued.v x = ttVal (-1) := by
    rw [← inv_inv (Valued.v x),h]
    simp [ttVal]
  rw [ev x (-1) he,neg_neg,zpow_one]

theorem harmonic_rat_unit (hD : rationalFundamental D) (v : P) (hv : ¬ (q v:ℤ) ∣ D) :
    IsUnit (rationalKronecker D (q v)) := by
  have hp := harmonic_rat_prime v
  exact harmonic_kronecker_unit (q v) D hD _ (mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,dvd_refl _,hp.ne_zero⟩,hv⟩)

theorem harmonic_rat_away (hN : Squarefree N) (hD : rationalFundamental D)
    (v : P) (hv : v ∉ harmonicRatSupport N D) : ¬ (q v:ℤ) ∣ D := by
  intro h
  apply hv
  rw [harmonic_rat_support_iff N D hN hD,harmonic_rat_dvd]
  apply dvd_mul_of_dvd_right
  simpa using Int.natAbs_dvd_natAbs.mpr h

theorem harmonic_rat_vanishing {ι : Type}
    (hN : Squarefree N) (hD : rationalFundamental D)
    {τ : ∀ v : P, fieldAt v → ℂ} {d : P → ℕ}
    (M : ∀ v, TracePlace v (τ v) (d v)) (J : ∀ v, MixedFamily v (M v))
    (σ : ∀ v, ι → (M v).D.Ω) (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (adm : ℕ → ι → Prop) (A Z : ι → ℂ → ℂ) (tw : ι → ι) (s : ℕ → Finset ι)
    (base : ∀ m i, i ∈ s m ↔ adm m i ∧ ∀ v, ((J v).label (σ v i)).1 = l₀ v)
    (ht : Function.Involutive tw)
    (weight : ∀ k i, adm k i ↔ adm k (tw i))
    (label : ∀ k i, adm k i → ∀ v, (J v).label (σ v (tw i)) = (J v).label (t v (σ v i)))
    (value : ∀ k i, adm k i → A i = Z (tw i))
    (n : ℕ) (a : ι → ℕ → ℤˣ)
    (atkin : ∀ i ∈ s n, ∀ p ∈ S, (labelSign ((J (W p)).label (σ (W p) i)).2:ℂ) =
      ((a i p:ℤ):ℂ))
    (ram : ∀ p (hp : p ∈ B), ∀ y, ((J (W p)).label y).1 = l₀ (W p) →
      harmonicRamifiedModel D p (Nat.prime_of_mem_primeFactors hp)
        (labelSign ((J (W p)).label (t (W p) y)).2:ℂ))
    (unram : ∀ v (hv : ¬ (q v:ℤ) ∣ D), ∀ x, ∃ U : (M v).D.X x ≃ₗᵢ[ℂ] (M v).D.X (t v x),
        ∀ m y, (M v).D.ρ (t v x) ((M v).H.e (projAt v m)) (U y) =
          harmonicRatUnram v (harmonic_rat_unit D hD v hv).unit m.val.det •
            U ((M v).D.ρ x ((M v).H.e (projAt v m)) y))
    (fe : ∀ i, adm n i → harmonicStandardFE 1 (fun p : Nat.Primes => p.val)
      (fun _ : Unit => 2*(n+1)) (fun p => (J (W p.val)).label (σ (W p.val) i)) (Z i)) :
    ∃ ρ : P → ℤˣ,
      (∀ p : S, (ρ (W p.val):ℤ) = rationalKronecker D p.val) ∧
      ((∏ v ∈ harmonicRatSupport N D, ρ v : ℤˣ):ℤ) =
        Int.sign D * rationalKronecker D (∏ p ∈ S, p) ∧
      (∀ k, ∀ i ∈ s k, ∀ v ∈ harmonicRatSupport N D,
        v ∉ Set.range (fun p : S => W p.val) →
        ((J v).label (t v (σ v i))).2 = squarefreeBool (ρ v)) ∧
      ∀ η : S → ℤˣ, patternRoot (∏ v ∈ harmonicRatSupport N D, ρ v) n * ∏ p, η p = -1 →
        ∀ i ∈ patternRow s (fun _ i p => a i p.val) η n, A i (1/2) = 0 := by
  have eq := harmonic_rat_support N D hN hD
  have sub : (B ∪ S).image W ⊆ harmonicRatSupport N D := eq.ge
  have rev : harmonicRatSupport N D ⊆ (B ∪ S).image W := eq.le
  obtain ⟨_,_,ρ,hcoord,hχ,hlabels,hpair⟩ :=
    harmonic_squarefree_character N D hD W (harmonic_rat_support_inj N D) _ sub M J σ t l₀
      (fun _ hv hn => False.elim (hn (rev hv))) adm s base ram
      (fun _ hv hn => False.elim (hn (rev hv)))
  refine ⟨ρ,hcoord,hχ,hlabels,?_⟩
  intro η neg i hi
  have away (k i) (hi : adm k i) (v : P) (hv : v ∉ harmonicRatSupport N D) :
      ((J v).label (σ v (tw i))).1 = ((J v).label (σ v i)).1 := by
    rw [label k i hi v]
    have hd := harmonic_rat_away N D hN hD v hv
    obtain ⟨U,hU⟩ := unram v hd (σ v i)
    obtain ⟨hs,hu,_⟩ := harmonic_rat_unram v (harmonic_rat_unit D hD v hd).unit
    exact (harmonic_unramified_profile v (M v) (J v) _ _ _ hs hu
      (harmonic_local_twist_witness v (M v) (J v) _ _ _ U hU)).1
  have packets := fun e : P → Bool =>
    harmonic_index_sets (harmonicRatSupport N D) l₀ e (fun _ => none) (fun _ => none) adm
      (fun v j => (J v).label (σ v j)) (fun v j => (J v).label (t v (σ v j))) A Z tw s
      (harmonic_rat_outside N D hN hD) base ht weight label away value
  rw [eq] at packets
  refine harmonic_rational_vanishing N D hD W (harmonic_rat_support_inj N D) M J σ t l₀
    (harmonic_rat_level N D hN) adm A Z tw s base packets _ hχ n a atkin
    (fun j hj p hp => hpair n j hj p hp (a j p)) ?_
    (fun j hj => (harmonic_rat_fe n (fun v => (J v).label (σ v j)) _).mp (fe j hj)) η neg i hi
  intro p hp
  have hq := (harmonic_rat_place p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).2
  have hd : ¬ (q (W p):ℤ) ∣ D := by rw [hq]; exact (mem_filter.mp hp).2
  obtain ⟨hs,hu,hv⟩ := harmonic_rat_unram (W p) (harmonic_rat_unit D hD (W p) hd).unit
  refine ⟨_,hs,hu,?_,unram (W p) hd⟩
  have he : ((harmonic_rat_unit D hD (W p) hd).unit:ℤ) = rationalKronecker D p := by
    rw [IsUnit.unit_spec,hq]
  rw [← he]
  apply hv
  rw [← (J (W p)).family.common (σ (W p) i)]
  exact ((J (W p)).family.fricke (σ (W p) i)).norm

end QuadraticTwists.Hilbert.Hecke
