import HilbertHarmonicShellAction

/-! §§22, 29, lines 5114–5123 and 7004–7021. Transfer an unramified
quadratic determinant twist across the actual normalized Hecke shells.
The scalar representative of a projective matrix changes the determinant
by a square. The conductor dimension formula supplies a nonzero fixed
vector before the twist, and the intertwiner supplies one afterwards. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset QuadraticTwists.Typical
open scoped Classical InnerProductSpace
attribute [local instance] localMeas localBorel localProper hHaar
set_option maxHeartbeats 1700000
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F

section Local
variable (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

theorem harmonic_shell_determinant (ψ : K →*₀ ℂ)
    (hsq : ∀ z ≠ 0, ψ z ^ 2 = 1) (unit : ∀ z, ‖z‖ = 1 → ψ z = 1)
    (ϖ : K) (hp : ‖ϖ‖ = q⁻¹) (r : ℕ) (m : InvertibleAt w)
    (hm : integralMatrix w m.val r) : ψ m.val.det = ψ ϖ ^ r := by
  obtain ⟨t,ht,_⟩ := hm
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans
      (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hn : t ≠ 0 := by
    intro h
    rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at ht
    exact (Real.rpow_pos_of_pos hq _).ne ht
  have he : ‖t^2 * m.val.det / ϖ^r‖ = 1 := by
    rw [norm_div,norm_mul,norm_pow,norm_pow,ht,hp,Real.rpow_neg hq.le,
      Real.rpow_natCast,inv_pow,div_self (by positivity)]
  have h := unit _ he
  rw [map_div₀,map_mul,map_pow,map_pow,hsq _ hn,one_mul] at h
  have hp0 : ψ ϖ ≠ 0 := by
    have e := hsq ϖ (norm_ne_zero_iff.mp (hp.trans_ne (inv_ne_zero hq.ne')))
    intro hz
    simp [hz] at e
  exact (div_eq_one_iff_eq (pow_ne_zero _ hp0)).mp h

variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d) (D : MixedFamily w L)

/-- On the support of a shell the intertwining relation has a constant
factor, even when the matrix is given only up to homothety. -/
theorem harmonic_twisted_shell (ψ : K →*₀ ℂ)
    (hsq : ∀ z ≠ 0, ψ z ^ 2 = 1) (unit : ∀ z, ‖z‖ = 1 → ψ z = 1)
    (ϖ : K) (hp : ‖ϖ‖ = q⁻¹) (π ρ : L.D.Ω)
    (A : L.D.X π ≃ₗᵢ[ℂ] L.D.X ρ)
    (inter : ∀ (m : InvertibleAt w) u,
      L.D.ρ ρ (L.H.e (projAt w m)) (A u) =
        ψ m.val.det • A (L.D.ρ π (L.H.e (projAt w m)) u))
    (r : ℕ) (u : L.D.X π) :
    (∫ g, harmonicShell w L r g • L.D.ρ ρ g (A u) ∂L.D.μ) =
      ψ ϖ ^ r • A (∫ g, harmonicShell w L r g • L.D.ρ π g u ∂L.D.μ) := by
  change _ = ψ ϖ ^ r • A.toContinuousLinearEquiv (∫ g,
    harmonicShell w L r g • L.D.ρ π g u ∂L.D.μ)
  rw [← A.toContinuousLinearEquiv.integral_comp_comm,← integral_smul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun g => ?_
  dsimp only
  rw [map_smul]
  by_cases hz : harmonicShell w L r g = 0
  · rw [hz,zero_smul,zero_smul,smul_zero]
  let y := (pglAtHomeo w).symm ((originalEquiv w L).symm g)
  have hy : y ∈ sphericalSet w r := by
    by_contra h
    exact hz (Set.indicator_of_not_mem h (fun _ => (shellWeight w r : ℂ)))
  have hg : L.H.e y = g := (originalEquiv w L).apply_symm_apply g
  obtain ⟨m,hm,hm'⟩ := hy
  have eg := (congrArg L.H.e hm').trans hg
  have ew := inter m u
  rw [eg,harmonic_shell_determinant w ψ hsq unit ϖ hp r m hm] at ew
  rw [ew,smul_comm]
  rfl

def harmonicEigen (σ : L.D.Ω) := (Real.sqrt q + (Real.sqrt q)⁻¹) * D.x σ

theorem harmonic_twisted_powers (ψ : K →*₀ ℂ)
    (hsq : ∀ z ≠ 0, ψ z ^ 2 = 1) (unit : ∀ z, ‖z‖ = 1 → ψ z = 1)
    (ϖ : K) (hp : ‖ϖ‖ = q⁻¹) (π ρ : L.D.Ω) (sph : (D.label π).1 = 0)
    (A : L.D.X π ≃ₗᵢ[ℂ] L.D.X ρ)
    (inter : ∀ (m : InvertibleAt w) u,
      L.D.ρ ρ (L.H.e (projAt w m)) (A u) =
        ψ m.val.det • A (L.D.ρ π (L.H.e (projAt w m)) u))
    (kl : ∀ r σ, ∀ v ∈ invariantSpace L.D (D.family.levels 0) σ,
      (∫ g, harmonicShell w L r g • L.D.ρ σ g v ∂L.D.μ) =
        (U r (harmonicEigen w L D σ):ℂ) • v) :
    (D.label ρ).1 = 0 ∧ ∀ r : ℕ,
      (U r (harmonicEigen w L D ρ):ℂ) = ψ ϖ ^ r * (U r (harmonicEigen w L D π):ℂ) := by
  letI := D.family.finite 0 π
  letI := D.family.finite 0 ρ
  have hπ : 0 < Module.finrank ℂ (invariantSpace L.D (D.family.levels 0) π) := by
    rw [D.family.dim,sph]
    decide
  obtain ⟨u,hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hπ
  have hn : A u ≠ 0 := fun he => hu (Subtype.ext (A.injective (he.trans (map_zero A).symm)))
  have hv : A u ∈ invariantSpace L.D (D.family.levels 0) ρ := by
    intro g hg
    obtain ⟨m,hm,rfl⟩ := (D.family.member 0 g).mp hg
    have e := inter m u
    rw [unit _ hm.1,one_smul,u.property (L.H.e (projAt w m)) ((D.family.member 0 _).mpr ⟨m,hm,rfl⟩)] at e
    exact e
  have hρ : 0 < Module.finrank ℂ (invariantSpace L.D (D.family.levels 0) ρ) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨A u,hv⟩,fun e => hn (congrArg Subtype.val e)⟩
  rw [D.family.dim] at hρ
  refine ⟨by omega,fun r => ?_⟩
  have h := harmonic_twisted_shell w L ψ hsq unit ϖ hp π ρ A inter r u
  rw [kl r ρ _ hv,kl r π _ u.property,map_smul,smul_smul] at h
  exact smul_left_injective ℂ hn h

end Local

/-- The coordinate of the original family is computed from its own local
component. Projection makes the function total off the family. On the
family it gives exactly the first Whittaker coefficient times √q.
The final equality has the form required by harmonic_local_continuous.
The scalar premise is [KL] Proposition 4.4 as in harmonic_shell_action. -/
theorem harmonic_packet_hecke {ι : Type}
    {τ : ∀ v : P, fieldAt v → ℂ} {d : P → ℕ}
    (L : ∀ v, TracePlace v (τ v) (d v)) (D : ∀ v, MixedFamily v (L v))
    (component original : ∀ v, ℕ → ι → (L v).D.Ω)
    (E T : Finset P) (hdis : Disjoint E T)
    (twist : ∀ v, (L v).D.Ω → (L v).D.Ω) (Q : P → JointLabel → Prop)
    (adm : ℕ → ι → Prop) (Ω ρ : ℕ → Finset ι) (tw : ℕ → ι → ι)
    (localPacket : ∀ n i, i ∈ Ω n ↔ adm n i ∧ ∀ v,
      Q v (twistPair (D v).label (twist v) (component v n i)))
    (packet : ∀ n i, i ∈ ρ n ↔ tw n i ∈ Ω n)
    (sph : ∀ v ∉ E, ∀ x, Q v (twistPair (D v).label (twist v) x) ↔ ((D v).label x).1 = 0)
    (mass : ∀ v ∉ E, (L v).D.μ ((D v).family.levels 0) = 1)
    (coeff : ∀ v ∈ T, ∀ σ, ((D v).label σ).1 = 0 → ∀ α : ℂ, ‖α‖ = 1 →
      ((D v).family.table σ).table.b =
        (α+α⁻¹) * (Real.sqrt (Ideal.absNorm v.maximalIdeal.asIdeal):ℂ)⁻¹ →
      ∀ u ∈ invariantSpace (L v).D ((D v).family.levels 0) σ, ‖u‖ = 1 →
      ∀ r : ℕ, 0 < r →
        (∫ y in sphericalSet v r, ⟪u,(L v).D.ρ σ ((L v).H.e y) u⟫_ℂ ∂sphericalHaar v) =
          (↑((Ideal.absNorm v.maximalIdeal.asIdeal:ℝ)^((r:ℝ)/2)) : ℂ) *
            ∑ j ∈ range (r+1), α^(2*(j:ℤ)-(r:ℤ)))
    (χ : P → ℝ) (ψ : ∀ v : T, fieldAt v.val →*₀ ℂ)
    (hsq : ∀ v, ∀ z ≠ 0, ψ v z ^ 2 = 1)
    (unit : ∀ v z, ‖z‖ = 1 → ψ v z = 1)
    (ϖ : ∀ v : T, fieldAt v.val)
    (hp : ∀ v, ‖ϖ v‖ = (Ideal.absNorm v.val.maximalIdeal.asIdeal : ℝ)⁻¹)
    (hχ : ∀ v, ψ v (ϖ v) = (χ v.val:ℂ))
    (inter : ∀ n, ∀ i ∈ ρ n, ∀ v : T,
      ∃ A : (L v.val).D.X (component v.val n (tw n i)) ≃ₗᵢ[ℂ]
        (L v.val).D.X (original v.val n i), ∀ (m : InvertibleAt v.val) u,
      (L v.val).D.ρ (original v.val n i) ((L v.val).H.e (projAt v.val m)) (A u) =
        ψ v m.val.det • A ((L v.val).D.ρ (component v.val n (tw n i))
          ((L v.val).H.e (projAt v.val m)) u)) :
    let yρ := fun n i (v : T) => Set.projIcc (-2:ℝ) 2 (by norm_num)
      (harmonicEigen v.val (L v.val) (D v.val) (original v.val n i))
    (∀ n, ∀ i ∈ ρ n, ∀ v : T, ((D v.val).label (original v.val n i)).1 = 0 ∧
      ((yρ n i v).val:ℂ) = ((D v.val).family.table (original v.val n i)).table.b *
        (Real.sqrt (Ideal.absNorm v.val.maximalIdeal.asIdeal):ℂ)) ∧
    (∀ n, ∀ i ∈ ρ n, ∀ v : T, yρ n i v =
      Set.projIcc (-2:ℝ) 2 (by norm_num)
        (χ v.1 * ((Real.sqrt (Ideal.absNorm v.1.maximalIdeal.asIdeal) +
          (Real.sqrt (Ideal.absNorm v.1.maximalIdeal.asIdeal))⁻¹) *
            (D v.1).x (component v.1 n (tw n i))))) := by
  intro yρ
  have law (n) (i) (hi : i ∈ ρ n) (v : T) :
      ((D v.val).label (original v.val n i)).1 = 0 ∧
      harmonicEigen v.val (L v.val) (D v.val) (original v.val n i) =
        χ v.val * harmonicEigen v.val (L v.val) (D v.val) (component v.val n (tw n i)) := by
    have hv : v.val ∉ E := fun h => Finset.disjoint_left.mp hdis h v.property
    have hπ := (sph v.val hv _).mp
      (((localPacket n _).mp ((packet n i).mp hi)).2 v.val)
    obtain ⟨A,ha⟩ := inter n i hi v
    have h := harmonic_twisted_powers v.val (L v.val) (D v.val)
      (ψ v) (hsq v) (unit v) (ϖ v) (hp v) _ _ hπ A ha
      (harmonic_shell_action v.val (L v.val) (D v.val) (mass _ hv) (coeff _ v.property))
    refine ⟨h.1,Complex.ofReal_injective ?_⟩
    simpa only [U,pow_one,hχ,Complex.ofReal_mul] using h.2 1
  constructor
  · intro n i hi v
    have h := (law n i hi v).1
    refine ⟨h,?_⟩
    obtain ⟨hb,α,β,_,_,he,hx⟩ :=
      harmonic_satake_coordinate v.val (L v.val) (D v.val) (original v.val n i) h
    have hq : 0 < (Ideal.absNorm v.val.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast zero_lt_one.trans
        (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm v.val.maximalIdeal)
    unfold yρ harmonicEigen
    rw [Set.projIcc_of_mem _ (abs_le.mp hb),he,mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'),mul_one]
    exact hx
  intro n i hi v
  unfold yρ
  rw [(law n i hi v).2]
  rfl

end QuadraticTwists.Hilbert.Hecke
