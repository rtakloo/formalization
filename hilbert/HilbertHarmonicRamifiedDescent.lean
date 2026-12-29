import HilbertHarmonicRamifiedMinimal
import Mathlib.LinearAlgebra.Matrix.Transvection

/-! §22, lines 5100–5107. Recover the last missing movement test
by lowering positive levels and by cyclicity at level zero. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Matrix Filter MeasureTheory
open scoped Classical InnerProductSpace Topology
set_option maxHeartbeats 1600000

variable {D : ℤ} {p : ℕ} [Fact p.Prime]
local notation "q" => rationalModulus D p
local notation "r" => rationalReduction D p
local notation "e" => rationalExponent D p
local notation "K" => ℚ_[p]
local notation "O" => ℤ_[p]
local notation "A" => (!![(p:K),0;0,1] : Matrix (Fin 2) (Fin 2) ℚ_[p])
local notation "W" => (!![(0:K),1;-((q:K)^2),0] : Matrix (Fin 2) (Fin 2) ℚ_[p])
local notation "N" => harmonicShear D p

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : Matrix (Fin 2) (Fin 2) ℚ_[p] →* Module.End ℂ V) (z : V)
    (hD : rationalFundamental D) (hp : p ∈ D.natAbs.primeFactors)
local notation "η" => harmonicPadicChar hD hp
variable (hf : harmonicIwahoriFixed (p:=p) ρ z)
    (hs : ∀ (t : ℚ_[p]), t ≠ 0 → ∀ g : Matrix (Fin 2) (Fin 2) ℚ_[p], ρ (t • g) = ρ g)
    (hi : ∀ g : Matrix (Fin 2) (Fin 2) ℚ_[p], g.det ≠ 0 →
      ∀ u v : V, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u,v⟫_ℂ)
    (U : ℕ → Submodule ℂ V)
    (hU : ∀ n y, y ∈ U n ↔ ∀ a b x d : ℤ_[p], IsUnit (a*d-b*((p:ℤ_[p])^n*x)) →
      harmonicPadicChar hD hp (harmonicPrimeLevel n a b x d).det • ρ (harmonicPrimeLevel n a b x d) y = y)

theorem harmonic_row_choice (a b u d : O) (hd : IsUnit (a*d-b*u)) :
    ∃ t s : O, b+t*d = (a+t*u)*s := by
  have hu : ∃ t : O, IsUnit (a+t*u) := by
    by_cases h : IsUnit a
    · exact ⟨0,by simpa⟩
    have h₁ : IsUnit u := by
      rw [sub_eq_add_neg] at hd
      rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hd with h'|h'
      · exact (h (IsUnit.mul_iff.mp h').1).elim
      exact (IsUnit.mul_iff.mp (show IsUnit (b*u) by simpa using h'.neg)).2
    refine ⟨1,?_⟩
    have h₂ : IsUnit ((a+u)+ -a) := by simpa
    simpa using (IsLocalRing.isUnit_or_isUnit_of_isUnit_add h₂).resolve_right
      (fun h' => h (by simpa using h'.neg))
  obtain ⟨t,ht⟩ := hu
  exact ⟨t,ht.dvd⟩

include hU in
theorem harmonic_lower_level (n : ℕ) {y : V} (hy : y ∈ U (n+1))
    (hx : ∀ x : O, ρ !![(1:K),(x:K)/p;0,1] y = y) : ρ A y ∈ U n := by
  refine (hU n _).mpr ?_
  intro a b x d hd
  obtain ⟨t,s,he⟩ := harmonic_row_choice _ _ _ _ hd
  let u := (p:O)^n*x
  let a' := a+t*u
  let d' := d-u*s
  have hd' : a'*d' = a*d-b*u := by
    unfold a' d'
    change b+t*d = (a+t*u)*s at he
    linear_combination u*he
  let B := harmonicPrimeLevel (n+1) a' 0 x d'
  let H := harmonicPrimeLevel n a b x d
  let T := !![(1:K),(t:K);0,1]
  let S := !![(1:K),(s:K)/p;0,1]
  have hn : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have he' : (b:K)+(t:K)*d = ((a:K)+(t:K)*((p:K)^n*x))*s := by
    simpa using congrArg (fun w : O => (w:K)) he
  have heq : T * (H * A) = A * (B*S) := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [T,H,B,S,harmonicPrimeLevel,a',d',u,pow_succ,Matrix.mul_apply,Fin.sum_univ_two] <;>
      (try field_simp) <;> first | ring1 | linear_combination he'
  have hdet : H.det = B.det := by
    have h := congrArg Matrix.det heq
    rw [det_mul,det_mul,det_mul,det_mul,show T.det = 1 by simp [T,det_fin_two],
      show S.det = 1 by simp [S,det_fin_two],one_mul,mul_one,mul_comm H.det] at h
    exact mul_left_cancel₀ (by simp [det_fin_two,hn]) h
  have hfix : η B.det • ρ B y = y :=
    (hU _ _).mp hy a' 0 x d' (by rw [zero_mul,sub_zero,hd']; exact hd)
  have ht : ρ T (ρ A y) = ρ A y := by
    have ha : T*A = A * !![(1:K),(t:K)/p;0,1] := by
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [T,Matrix.mul_apply,Fin.sum_univ_two,hn]; field_simp
    rw [← Module.End.mul_apply,← map_mul,ha,map_mul,Module.End.mul_apply,hx]
  have hinj : Function.Injective (ρ T) := by
    intro v w h
    let T' := !![(1:K),-(t:K);0,1]
    have he : T'*T = 1 := by
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [T,T',Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
    have hw := congrArg (ρ T') h
    rwa [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,he,map_one,Module.End.one_apply,
      Module.End.one_apply] at hw
  apply hinj
  change ρ T (η H.det • ρ H (ρ A y)) = _
  rw [ht,map_smul,← Module.End.mul_apply (ρ H),← map_mul,← Module.End.mul_apply,← map_mul,
    heq,hdet,map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,
    show ρ S y = y from hx s,← map_smul,hfix]

def harmonicBothFixed (ρ : Matrix (Fin 2) (Fin 2) ℚ_[p] →* Module.End ℂ V) (y : V) :=
  ∀ t : ℚ_[p], ρ !![(1:ℚ_[p]),t;0,1] y = y ∧ ρ !![(1:ℚ_[p]),0;t,1] y = y

theorem harmonic_both_orbit (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) :
    ∀ y, harmonicBothFixed ρ y → harmonicBothFixed ρ (ρ g y) := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun m => ∀ y, harmonicBothFixed ρ y → harmonicBothFixed ρ (ρ m y)) g hg ?_ ?_ ?_
  · intro d hd y hy t
    simp [Matrix.det_fin_two] at hd
    have hu : !![(1:K),t;0,1] * diagonal d =
        diagonal d * !![(1:K),t*d 1/d 0;0,1] := by
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp; field_simp [hd.1]
    have hl : !![(1:K),0;t,1] * diagonal d =
        diagonal d * !![(1:K),0;t*d 0/d 1,1] := by
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp; field_simp [hd.2]
    constructor
    · rw [← Module.End.mul_apply,← map_mul,hu,map_mul,Module.End.mul_apply,(hy _).1]
    rw [← Module.End.mul_apply,← map_mul,hl,map_mul,Module.End.mul_apply,(hy _).2]
  · rintro ⟨i,j,h,t⟩ y hy
    have hw : ρ (transvection i j t) y = y := by
      fin_cases i <;> fin_cases j
      · exact (h rfl).elim
      · convert (hy t).1 using 3
        apply Matrix.ext; intro i j
        fin_cases i <;> fin_cases j <;> simp [transvection,Matrix.one_apply,Matrix.stdBasisMatrix]
      · convert (hy t).2 using 3
        apply Matrix.ext; intro i j
        fin_cases i <;> fin_cases j <;> simp [transvection,Matrix.one_apply,Matrix.stdBasisMatrix]
      exact (h rfl).elim
    rwa [TransvectionStruct.toMatrix_mk,hw]
  intro m n _ _ hm hn y hy
  rw [map_mul,Module.End.mul_apply]
  exact hm _ (hn y hy)

include hU in
include hi in
theorem harmonic_spherical_both {y : V} (hy : y ∈ U 0)
    {a : ℂ} (he : ρ A y = a • y) : harmonicBothFixed ρ y := by
  have hu (t : K) : ρ !![(1:K),t;0,1] y = y := by
    have hlim : Tendsto (fun n : ℕ => (p:K)^n*t) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (padicNormE.norm_p_lt_one (p:=p))).mul_const t
    obtain ⟨n,hn⟩ := (hlim.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).exists
    rw [dist_zero_right] at hn
    have hw : ρ !![(1:K),(p:K)^n*t;0,1] y = y := by
      have ht := (hU _ _).mp hy 1 ⟨_,hn.le⟩ 0 1 (by simp)
      simpa [harmonicPrimeLevel,Matrix.det_fin_two] using ht
    clear hn
    induction n with
    | zero => simpa using hw
    | succ n ih =>
      apply ih
      have hn : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      have hm : A * !![(1:K),(p:K)^n*t;0,1] =
          !![(1:K),(p:K)^(n+1)*t;0,1] * A := by
        apply Matrix.ext; intro i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,pow_succ]; ring
      have h := congrArg (fun m => ρ m y) hm
      change ρ (_ * _) y = ρ (_ * _) y at h
      rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,he,map_smul,hw,← he] at h
      have hi₀ := hi A (by simp [det_fin_two,hn])
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜:=ℂ)).mp
      rw [← hi₀,map_sub,h,sub_self,inner_zero_left]
  intro t
  refine ⟨hu t,?_⟩
  let J := !![(0:K),1;1,0]
  have hw := (hU _ _).mp hy 0 1 1 0 (by simp)
  rw [show harmonicPrimeLevel 0 (0:O) 1 1 0 = J by simp [J,harmonicPrimeLevel]] at hw
  have hm : !![(1:K),0;t,1] * J = J * !![(1:K),t;0,1] := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [J,Matrix.mul_apply,Fin.sum_univ_two]
  rw [← hw,map_smul,← Module.End.mul_apply,← map_mul,hm,map_mul,Module.End.mul_apply,hu]

variable (hir : ∀ S : Submodule ℂ V, S ≠ ⊥ → IsClosed (S : Set V) →
    (∀ g : Matrix (Fin 2) (Fin 2) ℚ_[p], g.det ≠ 0 → ∀ y ∈ S, ρ g y ∈ S) → S = ⊤)

include hi hir in
theorem harmonic_both_all (y : V) (hy : y ≠ 0) (hb : harmonicBothFixed ρ y) :
    ∀ v : V, harmonicBothFixed ρ v := by
  let S : Submodule ℂ V :=
    { carrier := {w | harmonicBothFixed ρ w}
      zero_mem' := fun _ => by simp
      add_mem' := fun {u v} hu hv t => by
        rw [map_add,map_add,(hu t).1,(hv t).1,(hu t).2,(hv t).2]
        exact ⟨rfl,rfl⟩
      smul_mem' := fun a u hu t => by
        rw [map_smul,map_smul,(hu t).1,(hu t).2]
        exact ⟨rfl,rfl⟩ }
  have hs : S ≠ ⊥ := by
    intro h
    have hy' : y ∈ S := hb
    rw [h] at hy'
    exact hy hy'
  have hc (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) : Continuous (ρ g) := by
    apply Isometry.continuous
    refine AddMonoidHomClass.isometry_of_norm (ρ g) (fun x => ?_)
    have he := hi g hg x x
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at he
    have hen : ‖ρ g x‖^2 = ‖x‖^2 := by exact_mod_cast he
    nlinarith [norm_nonneg x,norm_nonneg (ρ g x)]
  have hcl : IsClosed (S : Set V) := by
    change IsClosed {w | ∀ t : K, ρ !![(1:K),t;0,1] w = w ∧ ρ !![(1:K),0;t,1] w = w}
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro t
    rw [Set.setOf_and]
    exact (isClosed_eq (hc _ (by simp [Matrix.det_fin_two])) continuous_id).inter
      (isClosed_eq (hc _ (by simp [Matrix.det_fin_two])) continuous_id)
  have ht := hir S hs hcl (fun g hg => harmonic_both_orbit ρ g hg)
  intro v
  change v ∈ S
  rw [ht]
  trivial

variable [NeZero (rationalModulus D p)]
include hi hU hir in
theorem harmonic_last_movement (ℓ : V →ₗ[ℂ] ℂ)
    (hℓ : ∀ x : O, ℓ (ρ (N x) z) = ZMod.stdAddChar (r x))
    (c : ℕ) [∀ n, FiniteDimensional ℂ (U n)]
    (dim : ∀ n, Module.finrank ℂ (U n) = n+1-c) :
    ∃ y ∈ U c, ∃ x : O, ρ !![(1:K),(x:K)/p;0,1] y ≠ y := by
  obtain ⟨y,hy⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ (U c) by rw [dim]; omega)
  refine ⟨y.val,y.property,?_⟩
  by_contra! hx
  have hn : y.val ≠ 0 := fun h => hy (Subtype.ext h)
  cases c with
  | succ n =>
    have hw := harmonic_lower_level ρ hD hp U hU n y.property hx
    rw [show U n = ⊥ from Submodule.finrank_eq_zero.mp (by rw [dim]; omega),
      Submodule.mem_bot] at hw
    have hp' : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    apply hn
    apply (inner_self_eq_zero (𝕜:=ℂ)).mp
    rw [← hi A (by simp [det_fin_two,hp']),hw,inner_zero_left]
  | zero =>
    have hy₁ : y.val ∈ U 1 := by
      have ht := harmonic_old_diagonal_mem ρ hD hp U hU 1 0 (by decide : 0+0 ≤ 1) y.property
      have ha : harmonicOldDiagonal p 0 = 1 := by
        apply Matrix.ext; intro i j
        fin_cases i <;> fin_cases j <;> simp [harmonicOldDiagonal,Matrix.one_apply]
      simpa [ha] using ht
    have hw := harmonic_lower_level ρ hD hp U hU 0 hy₁ hx
    obtain ⟨a,ha⟩ := exists_smul_eq_of_finrank_eq_one (show Module.finrank ℂ (U 0) = 1 by simp [dim])
      hy (⟨_,hw⟩ : U 0)
    have hc := harmonic_spherical_both ρ hD hp hi U hU y.property
      (show ρ A y.val = a • y.val from (congrArg Subtype.val ha).symm)
    let v := harmonicGaussVector ρ z hD hp
    have hf := harmonic_both_all ρ hi hir y.val hn hc v
    exact harmonic_gauss_vector_ne ρ z hD hp ℓ hℓ
      (inner_self_eq_zero.mp (harmonic_gauss_orth ρ z hD hp hi v (fun x => (hf _).1)))

include hi hU hir hf hs in
theorem harmonic_ramified_comparison (ℓ : V →ₗ[ℂ] ℂ)
    (hℓ : ∀ x : O, ℓ (ρ (N x) z) = ZMod.stdAddChar (r x))
    (c : ℕ) [∀ n, FiniteDimensional ℂ (U n)]
    (dim : ∀ n, Module.finrank ℂ (U n) = n+1-c) :
    c = 2*e ∧ (∀ n < 2*e, U n = ⊥) ∧ Module.finrank ℂ (U (2*e)) = 1 ∧
      (∀ v ∈ U (2*e), η (W).det • ρ W v = η (-1:K) • v) ∧
      ∀ [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (μ : Measure O) [IsProbabilityMeasure μ]
        [μ.IsAddLeftInvariant] (a b : ℂ), a*b = 1 → ∀ M : Module.End ℂ (Fin 2 → ℂ),
        let I := (rationalUnitAction D p (rational_restriction_primitive hD hp).choose
          (Fin 2 → ℂ)).invariants
        let Q := I ⧸ (LinearMap.ker M).comap I.subtype
        ∀ Φ : Module.End ℂ Q, ∀ v ∈ U (2*e),
          η (W).det • ρ W v =
          (harmonicPadicShell hD hp μ a * harmonicPadicShell hD hp μ b * LinearMap.det Φ) • v := by
  obtain ⟨y,hy,x,hx⟩ := harmonic_last_movement ρ z hD hp hi U hU hir ℓ hℓ c dim
  obtain ⟨he,hl,hd,hf'⟩ := harmonic_ramified_minimal ρ z hD hp hf hs hi U hU ℓ hℓ c dim y hy x hx
  refine ⟨he,hl,hd,hf',?_⟩
  intro _ _ μ _ _ a b hab M I Q Φ v hv
  rw [harmonic_padic_root hD hp μ a b hab M Φ]
  exact hf' v hv

end QuadraticTwists.Hilbert.Hecke
