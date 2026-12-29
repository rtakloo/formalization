import HilbertHarmonicIndexedPair
import HilbertAdjointRankinRoots

/-! §29, lines 6722–6739. A common degree-three polynomial on the
exceptional set determines the adjoint and scalar-extended Rankin data.
No Whittaker integral identity is used. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Finset Topology
open scoped Classical
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

theorem harmonic_rankin_pole (Z A R : ℂ → ℂ) (c : ℂ)
    (mz : MeromorphicAt Z 1) (pole : mz.order = ((-1:ℤ) : WithTop ℤ))
    (hol : AnalyticAt ℂ A 1) (nz : A 1 ≠ 0)
    (factor : ∀ᶠ z in 𝓝[≠] (1:ℂ), R z = Complex.exp (c*z) * (Z z * A z)) :
    (∃ mr : MeromorphicAt R 1, mr.order = ((-1:ℤ) : WithTop ℤ)) ∧
    limUnder (𝓝[≠] (1:ℂ)) (fun z => (z-1)*R z) / Complex.exp c =
      limUnder (𝓝[≠] (1:ℂ)) (fun z => (z-1)*Z z) * A 1 := by
  have he : AnalyticAt ℂ (fun z => Complex.exp (c*z)) 1 :=
    (show Differentiable ℂ (fun z => Complex.exp (c*z)) by fun_prop).analyticAt _
  have mr := (he.meromorphicAt.mul' (mz.mul' hol.meromorphicAt)).congr
    (show (fun z => Complex.exp (c*z) * (Z z * A z)) =ᶠ[𝓝[≠] (1:ℂ)] R from factor.mono fun _ h => h.symm)
  obtain ⟨g,hg,ng,eq⟩ := mz.order_eq_int_iff.mp pole
  constructor
  · refine ⟨mr,mr.order_eq_int_iff.mpr ⟨_,he.mul (hg.mul hol),?_,?_⟩⟩
    · exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero ng nz)
    filter_upwards [factor,eq] with z hz ez
    simp only [hz,ez,smul_eq_mul,Pi.mul_apply]
    ring
  obtain ⟨r,_,hr⟩ := adjoint_simple_residue mz pole
  have lim : Tendsto (fun z => (z-1)*R z) (𝓝[≠] 1) (𝓝 ((r * A 1) * Complex.exp c)) := by
    have hh := (hr.mul hol.continuousAt.continuousWithinAt.tendsto).mul
      he.continuousAt.continuousWithinAt.tendsto
    simp only [mul_one] at hh
    apply hh.congr'
    filter_upwards [factor] with z hz
    rw [hz]
    ring
  rw [lim.limUnder_eq,hr.limUnder_eq,mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]

variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

def harmonicScalarExtension (D : P → ℂ → ℂ) (w : P) (x : ℂ) := (1-x) * D w x

def harmonicAdjointPolynomials (E : Finset P) (D : P → ℂ → ℂ) : Prop :=
  ∀ w ∈ E, ∃ (I : Type) (ρ : I → Mat) (N : Mat) (g : Matˣ)
    (hi : ∀ i, ∃ j, (↑g⁻¹ : Mat) * ρ i * (g : Mat) = ρ j)
    (back : (↑g⁻¹ : Mat) * N * (g : Mat) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) • N),
    IsNilpotent N ∧
    (N = 0 → ∃ (S : Matˣ) (d : Fin 2 → ℂ),
      (S : Mat) * (g : Mat) * (↑S⁻¹ : Mat) = Matrix.diagonal d ∧ ∀ i, ‖d i‖ = 1) ∧
    ∀ x : ℂ, D w x = LinearMap.det (LinearMap.id - x •
      adjointFrobeniusOn g _ (adjoint_frobenius_trace_free ρ N g hi ⟨_,back⟩))

theorem harmonic_scalar_extension (E : Finset P) (D : P → ℂ → ℂ)
    (bad : harmonicAdjointPolynomials E D) (w : P) (hw : w ∈ E) :
    ∃ (I : Type) (ρ : I → Mat) (N : Mat) (g : Matˣ)
    (hi : ∀ i, ∃ j, (↑g⁻¹ : Mat) * ρ i * (g : Mat) = ρ j)
    (back : (↑g⁻¹ : Mat) * N * (g : Mat) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) • N),
    IsNilpotent N ∧
    (N = 0 → ∃ (S : Matˣ) (d : Fin 2 → ℂ),
      (S : Mat) * (g : Mat) * (↑S⁻¹ : Mat) = Matrix.diagonal d ∧ ∀ i, ‖d i‖ = 1) ∧
    ∀ x : ℂ, harmonicScalarExtension D w x = LinearMap.det (LinearMap.id - x •
      adjointFrobeniusOn g _ (adjoint_frobenius_kernel ρ N g hi ⟨_,back⟩)) := by
  obtain ⟨I,ρ,N,g,hi,back,nil,temp,det⟩ := bad w hw
  refine ⟨I,ρ,N,g,hi,back,nil,temp,fun x => ?_⟩
  rw [harmonicScalarExtension,det]
  exact (adjoint_invariant_det (adjointInertialKernel ρ N) (adjointInertialTraceFree ρ N)
    ⟨fun _ => by simp,by simp⟩ (fun _ => Iff.rfl) g
    (adjointFrobeniusOn g _ (adjoint_frobenius_kernel ρ N g hi ⟨_,back⟩))
    (adjointFrobeniusOn g _ (adjoint_frobenius_trace_free ρ N g hi ⟨_,back⟩))
    (fun _ => rfl) (fun _ => rfl) x).symm

theorem harmonic_indexed_rankin {ι : Type} (E : Finset P)
    (h : ℕ → V → ℕ) (α : ℕ → ι → P → ℂˣ) (k : ℕ) (i : ι)
    (unit : ∀ w ∉ E, ‖(α k i w : ℂ)‖ = 1)
    (D : P → ℂ → ℂ) (bad : harmonicAdjointPolynomials E D)
    (f Z A R : ℂ → ℂ) (c : ℂ)
    (hf : Differentiable ℂ f)
    (ray : ∃ B : ℝ, ∀ t : ℝ, B < t → f t =
      (∏' w : {w : P // w ∉ E}, adjointEulerFactor w.val (α k i w.val) t) *
      (∏ w ∈ E, D w (adjointPrimePower w t))⁻¹)
    (mz : MeromorphicAt Z 1) (pole : mz.order = ((-1:ℤ) : WithTop ℤ))
    (hol : AnalyticAt ℂ A 1) (nz : A 1 ≠ 0)
    (factor : ∀ᶠ z in 𝓝[≠] (1:ℂ), R z = Complex.exp (c*z) * (Z z * A z))
    (zeta : ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
      Z z = ttDeletedZeta (F:=F) ∅ z * Complex.Gammaℝ z ^ Fintype.card V)
    (arch : ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
      A z = f z * adjointGammaFactor (fun v => 2*h k v-1+1) z) :
    let T := harmonicScalarExtension D
    let a := fun w => ![α k i w,(α k i w)⁻¹]
    adjointDetModels E (fun w z => T w (adjointPrimePower w z)) ∧
    adjointDetRay E (α k i) T f ∧
    harmonicIndexedEuler E h α k i T R c ∧
    limUnder (𝓝[≠] (1:ℂ)) (fun z => (z-1)*R z) / Complex.exp c =
      limUnder (𝓝[≠] (1:ℂ)) (fun z => (z-1)*Z z) * A 1 ∧
    ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
      R z = Complex.exp (c*z) * ((∏' w : P, if w ∈ E then (T w (adjointPrimePower w z))⁻¹ else
        ∏ u : Fin 2, ∏ v : Fin 2, (1-((a w u:ℂ)/(a w v:ℂ))*adjointPrimePower w z)⁻¹) *
        ∏ v : V, Complex.Gammaℂ z * Complex.Gammaℂ (z + (↑(2*h k v-1:ℕ):ℂ))) := by
  intro T a
  have models : adjointDetModels E (fun w z => T w (adjointPrimePower w z)) := by
    intro w hw
    obtain ⟨I,ρ,N,g,hi,back,nil,temp,det⟩ := harmonic_scalar_extension E D bad w hw
    exact ⟨I,ρ,N,g,hi,back,nil,temp,fun s => det _⟩
  have cancel (z : ℂ) (hz : 1 < z.re) :
      adjointDetProduct E T z = ∏ w ∈ E, D w (adjointPrimePower w z) := by
    refine prod_congr rfl fun w _ => ?_
    have hn : 1-adjointPrimePower w z ≠ 0 := sub_ne_zero.mpr fun h =>
      (adjoint_prime_decay w z hz).2.ne (by rw [← h,norm_one])
    exact mul_div_cancel_left₀ _ hn
  have detRay : adjointDetRay E (α k i) T f := by
    obtain ⟨B,hB⟩ := ray
    refine ⟨max B 1,fun t ht => ?_⟩
    rw [cancel t (max_lt_iff.mp ht).2,hB t (max_lt_iff.mp ht).1]
  obtain ⟨β,hb,hm,hfRay,del⟩ := adjoint_det_ray_table E _ T f models unit detRay
  obtain ⟨⟨mr,order⟩,res⟩ := harmonic_rankin_pole Z A R c mz pole hol nz factor
  have sub : 𝓝[{z : ℂ | 1 < z.re}] 1 ≤ 𝓝[≠] (1 : ℂ) :=
    nhdsWithin_mono _ (fun z hz => show z ≠ 1 from fun e => by
      change 1 < z.re at hz
      simp [e] at hz)
  have hp : ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
      R z = Complex.exp (c*z) * ((∏' w : P, if w ∈ E then (T w (adjointPrimePower w z))⁻¹
        else (1-adjointPrimePower w z)⁻¹ * adjointEulerFactor w (α k i w) z) *
          (Complex.Gammaℝ z ^ Fintype.card V * adjointGammaFactor (fun v => 2*h k v-1+1) z)) := by
    filter_upwards [factor.filter_mono sub,zeta,arch,self_mem_nhdsWithin] with z eq zz az hz
    change 1 < z.re at hz
    have good := adjoint_ray_product E unit hb hm hf hfRay z hz
    let localF := fun w => if w ∈ E then (D w (adjointPrimePower w z))⁻¹
      else adjointEulerFactor w (α k i w) z
    have gc : HasProd (fun w : {w : P // w ∉ E} => localF w.val)
        (f z * adjointDeletion E β z) :=
      good.congr_fun fun w => by simp [localF,w.property]
    have all := HasProd.compl_mul (s:=(E : Set P)) (f:=localF) gc (E.hasProd localF)
    have ex : ∏ w ∈ E, localF w = (adjointDeletion E β z)⁻¹ := by
      rw [← del z (zero_lt_one.trans hz),cancel z hz,← prod_inv_distrib]
      exact prod_congr rfl fun w hw => if_pos hw
    rw [ex,mul_assoc,mul_inv_cancel₀ ((adjoint_deletion_control E β hb).2 z
      (zero_lt_one.trans hz)).1,mul_one] at all
    obtain ⟨_,_,zp⟩ := tt_deleted_zeta (F:=F) ∅ z hz
    rw [prod_empty,mul_one] at zp
    have prodEq := (zp.mul all).tprod_eq
    have loc (w : P) : (1-adjointPrimePower w z)⁻¹ * localF w =
        if w ∈ E then (T w (adjointPrimePower w z))⁻¹ else
          (1-adjointPrimePower w z)⁻¹ * adjointEulerFactor w (α k i w) z := by
      by_cases hw : w ∈ E <;> simp [localF,hw,T,harmonicScalarExtension,mul_comm]
    simp only [loc] at prodEq
    rw [eq,zz,az,prodEq]
    ring
  refine ⟨models,detRay,⟨mr,harmonic_scalar_extension E D bad,order,hp⟩,res,?_⟩
  filter_upwards [hp] with z hz
  have loc (w : P) (hw : w ∉ E) :=
    (adjoint_rankin_good_roots (a:=a) hm w hw (by simp [a]) z).trans
      (congrArg ((1-adjointPrimePower w z)⁻¹ * ·) (adjoint_triple_good E hm w hw z))
  rw [hz,adjoint_rankin_real_roots (fun v => 2*h k v-1) z]
  congr 2
  apply tprod_congr
  intro w
  by_cases hw : w ∈ E
  · simp only [if_pos hw]
  rw [if_neg hw,if_neg hw,loc w hw]

end QuadraticTwists.Hilbert.Hecke
