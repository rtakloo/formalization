import HilbertHarmonicStandardMellin
import HilbertHarmonicRamifiedCharacter
import HilbertHarmonicArchRealization
import HilbertHarmonicTwistGram
import HilbertTTLocalProduct

/-! §30, v1 lines 7022–7035. The rational Fricke matrix on the
adelic new tensor. Its finite coordinates differ from the chosen
local representatives by right level units. Its real coordinate
effects inversion and a quarter turn. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
local notation "P" => FinitePlace ℚ
local notation "G" => TraceGroup ℚ
local notation "Q" => TraceQuotient ℚ
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))
local notation "p" => harmonicRatNorm

def harmonicAxisConductor (E : Finset P) (c : P → ℕ) : ℕ := ∏ v ∈ E, p v ^ c v

theorem harmonic_axis_pos (E : Finset P) (c : P → ℕ) : 0 < harmonicAxisConductor E c :=
  prod_pos fun v _ => pow_pos (harmonic_rat_prime v).pos _

theorem harmonic_axis_valuation (E : Finset P) (c : P → ℕ) (v : P) :
    ‖(harmonicAxisConductor E c : fieldAt v)‖ =
      if v ∈ E then ((p v:ℝ) ^ c v)⁻¹ else 1 := by
  have away (w : P) (h : w ≠ v) : ‖(p w:fieldAt v) ^ c w‖ = 1 := by
    rw [norm_pow,harmonic_local_other v _ (harmonic_rat_prime w) (fun e =>
      h ((harmonic_rat_inverse w).symm.trans ((congrArg harmonicRatPlace e.symm).trans
        (harmonic_rat_inverse v)))),one_pow]
  rw [harmonicAxisConductor,Nat.cast_prod,norm_prod]
  simp only [Nat.cast_pow]
  split
  next hv =>
    rw [prod_eq_single_of_mem v hv (fun w _ h => away w h),norm_pow,
      harmonic_local_generator,inv_pow]
  next hv => exact prod_eq_one fun w hw => away w (fun e => hv (e ▸ hw))

def harmonicAxisMatrix (N : ℕ) (h : 0 < N) : LocalPGL ℚ :=
  localClass (detUnit ⟨!![0,-(N:ℚ)⁻¹;1,0],by
    simp [Matrix.det_fin_two,ne_of_gt h]⟩)

theorem harmonic_axis_nonzero (v : P) (N : ℕ) (h : 0 < N) : (N : fieldAt v) ≠ 0 := by
  rw [← map_natCast (finiteEmbedding v) N]
  exact map_ne_zero_iff (finiteEmbedding v) (finiteEmbedding v).injective |>.mpr (by exact_mod_cast h.ne')

def harmonicAxisRep (v : P) (N : ℕ) (h : 0 < N) : InvertibleAt v :=
  ⟨!![0,-(N:fieldAt v)⁻¹;1,0],by simp [Matrix.det_fin_two]; exact harmonic_axis_nonzero v N h⟩

theorem harmonic_axis_finite (v : P) (N : ℕ) (h : 0 < N) :
    (finiteDiagonal ℚ (harmonicAxisMatrix N h)) v =
      pglAtHomeo v (projAt v (harmonicAxisRep v N h)) := by
  rw [pglAt_lift]
  unfold harmonicAxisMatrix
  change localClass (mapUnits₂ (finiteEmbedding v) _) = _
  apply congrArg localClass
  apply Units.ext
  rw [mapUnits₂_val,detUnit_val,detUnit_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [harmonicAxisRep,RingHom.mapMatrix_apply]

theorem harmonic_axis_outside (E : Finset P) (c : P → ℕ) :
    finiteDiagonal ℚ (harmonicAxisMatrix _ (harmonic_axis_pos E c)) ∈ finiteCylinder E := by
  intro v hv
  rw [harmonic_axis_finite,pglAt_lift]
  have hn := harmonic_axis_valuation E c v
  rw [if_neg hv] at hn
  refine ⟨detUnit (harmonicAxisRep v _ (harmonic_axis_pos E c)),⟨?_,?_⟩,rfl⟩
  · intro i j
    rw [detUnit_val]
    fin_cases i <;> fin_cases j <;> simp [harmonicAxisRep,hn]
  rw [detUnit_val]
  simp [harmonicAxisRep,Matrix.det_fin_two,hn]

variable {τ : ∀ v : P, fieldAt v → ℂ} {d : P → ℕ}
    (M : ∀ v, TracePlace v (τ v) (d v)) (J : ∀ v, MixedFamily v (M v))
    (σ : ∀ v, (M v).D.Ω) (E : Finset P)
local notation "c₀" => (fun v : P => Prod.fst (MixedFamily.label (J v) (σ v)))
local notation "N₀" => harmonicAxisConductor E c₀
local notation "h₀" => harmonic_axis_pos E c₀

theorem harmonic_axis_change (v : P) (hv : v ∈ E) :
    (M v).D.ρ (σ v) ((M v).H.e (projAt v (harmonicAxisRep v N₀ h₀)))
      (harmonicAxisNew M J σ v) = harmonicAxisW M J σ v := by
  let B := (J v).family.fricke (σ v)
  let y : fieldAt v := (N₀:fieldAt v) * B.a ^ c₀ v
  have hy : ‖y‖ = 1 := by
    have hq : (p v:ℝ) ≠ 0 := by exact_mod_cast (harmonic_rat_prime v).ne_zero
    unfold y
    rw [norm_mul,harmonic_axis_valuation,if_pos hv,norm_pow,B.norm]
    exact inv_mul_cancel₀ (pow_ne_zero _ hq)
  have hn := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  let k := deltaShiftRep v y hn
  have hk : levelRep v (c₀ v) k := by
    simp [levelRep,k,deltaShiftRep,diagAt,Matrix.det_fin_two,hy]
  let b := frickeRep v B.a B.ne (c₀ v)
  have eq : projAt v (harmonicAxisRep v N₀ h₀) =
      projAt v ⟨b.val*k.val,by rw [Matrix.det_mul]; exact mul_ne_zero b.property k.property⟩ := by
    apply Quotient.sound (s:=scalarRel v)
    refine ⟨Units.mk0 y hn,?_⟩
    have ne : (N₀:fieldAt v) ≠ 0 := harmonic_axis_nonzero v N₀ h₀
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [harmonicAxisRep,k,b,frickeRep,deltaShiftRep,diagAt,Matrix.smul_apply,
        Matrix.mul_apply,Fin.sum_univ_two,y,ne]
    field_simp
  have fixed : (M v).D.ρ (σ v) ((M v).H.e (projAt v k)) (harmonicAxisNew M J σ v) =
      harmonicAxisNew M J σ v := ((J v).family.table (σ v)).fixed k hk
  rw [eq,(M v).H.mul,(M v).D.rep,fixed]
  rfl

/-- Strip a finite set of right factors, leaving only the omitted units. -/
theorem harmonic_axis_strip (f : G → ℂ) (χ : P → ℂ) (x : FinitePGL ℚ)
    (hx : x ∈ finiteCylinder E) (inv : ∀ g : G, ∀ y ∈ omittedUnits E, f (g*(y,1)) = f g)
    (act : ∀ v ∈ E, ∀ g : G, f (g*(ttFiniteInsert v (x v),1)) = χ v * f g)
    (g : G) : f (g*(x,1)) = (∏ v ∈ E, χ v) * f g := by
  suffices h : ∀ s : Finset P, s ⊆ E → ∀ y : FinitePGL ℚ, y ∈ finiteCylinder E →
      (∀ v ∈ E, y v = if v ∈ s then x v else 1) →
      f (g*(y,1)) = (∏ v ∈ s, χ v) * f g from
    h E (Subset.refl _) x hx (fun v hv => (if_pos hv).symm)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ y hy h
    rw [prod_empty,one_mul]
    apply inv
    refine ⟨hy,?_⟩
    change finiteProjection E y = 1
    funext v
    simpa using h v v.property
  | @insert i s hi ih =>
    intro sub y hy h
    have hI := sub (mem_insert_self i s)
    let a := ttFiniteInsert i (x i)
    let z := y * a⁻¹
    have hz (v : P) (hv : v ≠ i) : z v = y v := by
      change y v * (ttFiniteInsert i (x i) v)⁻¹ = _
      rw [tt_finsert_other _ _ hv,inv_one,mul_one]
    have hz' : z ∈ finiteCylinder E := by
      intro v hv
      rw [hz v (fun e => hv (e.symm ▸ hI))]
      exact hy _ hv
    have he : ∀ v ∈ E, z v = if v ∈ s then x v else 1 := by
      intro v hv
      by_cases e : v = i
      · subst v
        change y i * (ttFiniteInsert i (x i) i)⁻¹ = _
        rw [tt_finsert_same,h i hv,if_pos (mem_insert_self _ _),if_neg hi,mul_inv_cancel]
      rw [hz v e,h v hv]
      simp only [mem_insert,e,false_or]
    have hy' : g * (y,1) = g * (z,1) * (a,1) := by
      rw [mul_assoc]
      simp only [Prod.mk_mul_mk,one_mul,show z*a=y from inv_mul_cancel_right _ _]
    rw [hy',act i hI,ih (fun v hv => sub (mem_insert_of_mem hv)) z hz' he,
      prod_insert hi,mul_assoc]

def harmonicAxisPoint (t : ℝ) : G :=
  (1, fun _ => if h : 0 < t then mellinDiag t h.ne' else 1)

theorem harmonic_axis_real (N : ℕ) (hN : 0 < N) (t : ℝ) (ht : 0 < t)
    (v : InfinitePlace ℚ) :
    realDiagonalPGL ℚ (harmonicAxisMatrix N hN) v *
      mellinDiag ((N:ℝ)*t)⁻¹ (by positivity) =
      mellinDiag t ht.ne' * realClass (klRotation (π/2)) := by
  unfold harmonicAxisMatrix mellinDiag
  change localClass (mapUnits₂ (realEmbedding v) _) * localClass _ =
    localClass _ * localClass (klRotation (π/2))
  rw [← map_mul,← map_mul]
  apply (local_class_iff _ _).mpr
  refine ⟨Units.mk0 (-(N:ℝ)*t) (by exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) ht.ne'),?_⟩
  rw [Units.val_mul,Units.val_mul,mapUnits₂_val,detUnit_val,detUnit_val,detUnit_val]
  have hn : (N:ℝ) ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [RingHom.mapMatrix_apply,Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_two,
      show (klRotation (π/2)).val = klRotationMat (π/2) from rfl,klRotationMat] <;>
    field_simp
  ring

theorem harmonic_axis_invert (N : ℕ) (hN : 0 < N) (t : ℝ) (ht : 0 < t)
    (j : InfinitePlace ℚ) :
    q (harmonicAxisPoint ((N:ℝ)*t)⁻¹) =
      q ((harmonicAxisPoint t * (finiteDiagonal ℚ (harmonicAxisMatrix N hN),1)) *
        (1,Pi.mulSingle j (realClass (klRotation (π/2))))) := by
  let γ := harmonicAxisMatrix N hN
  have e := leftProjection_smul (diagonalPGL ℚ).range ⟨_,⟨γ,rfl⟩⟩
    (harmonicAxisPoint ((N:ℝ)*t)⁻¹)
  refine e.symm.trans (congrArg q ?_)
  change diagonalPGL ℚ γ * _ = _
  apply Prod.ext
  · change finiteDiagonal ℚ γ * 1 = 1 * finiteDiagonal ℚ γ * 1
    rw [one_mul]
  funext v
  rw [Subsingleton.elim v j]
  have hi : 0 < ((N:ℝ)*t)⁻¹ := by positivity
  simp only [harmonicAxisPoint,Prod.snd_mul,Pi.mul_apply,Pi.one_apply,Pi.mulSingle_eq_same,
    dif_pos hi,dif_pos ht,mul_one]
  exact harmonic_axis_real N hN t ht j

local notation "u₀" => (fun v : E => harmonicAxisNew M J σ v)
local notation "w₀" => (fun v : E => harmonicAxisW M J σ v)
variable (Φ : TraceQuotient ℚ → MultilinearMap ℂ (fun v : E => (M v).D.X (σ v)) ℂ)

theorem harmonic_axis_tensor
    (outside : ∀ g : G, ∀ y ∈ omittedUnits E, Φ (q (g*(y,1))) u₀ = Φ (q g) u₀)
    (act : ∀ (g : G) (v : E) (m : InvertibleAt v.val),
      Φ (q (g * harmonicInsert v.val m)) u₀ =
      Φ (q g) (Function.update (β := fun v : E => (M v).D.X (σ v)) u₀ v
        ((M v).D.ρ (σ v) ((M v).H.e (projAt v.val m))
        (harmonicAxisNew M J σ v))))
    (g : G) :
    Φ (q (g * (finiteDiagonal ℚ (harmonicAxisMatrix N₀ h₀),1))) u₀ = Φ (q g) w₀ := by
  let χ := fun v : P => (labelSign ((J v).label (σ v)).2:ℂ)
  rw [harmonic_axis_local_product]
  refine harmonic_axis_strip E (fun x => Φ (q x) u₀) χ _ (harmonic_axis_outside E c₀)
    outside ?_ g
  intro v hv x
  rw [harmonic_axis_finite]
  let i : E := ⟨v,hv⟩
  have fact := act x i (harmonicAxisRep v N₀ h₀)
  trans Φ (q x) (Function.update u₀ i ((M v).D.ρ (σ v)
    ((M v).H.e (projAt v (harmonicAxisRep v N₀ h₀))) (harmonicAxisNew M J σ v)))
  · exact fact
  have hw : (M v).D.ρ (σ v) ((M v).H.e (projAt v (harmonicAxisRep v N₀ h₀)))
      (harmonicAxisNew M J σ v) = χ v • harmonicAxisNew M J σ v :=
    (harmonic_axis_change M J σ E v hv).trans ((J v).family.fricke (σ v)).eigen
  rw [hw]
  exact (Φ (q x)).map_update_smul u₀ i (χ v) (u₀ i) |>.trans (by
    rw [Function.update_eq_self,smul_eq_mul])

def harmonicAxisEval (n : ℕ) (t : ℝ) : MultilinearMap ℂ (fun v : E => (M v).D.X (σ v)) ℂ :=
  ((t:ℂ)^(n+1))⁻¹ • Φ (q (harmonicAxisPoint t))

theorem harmonic_axis_covariance
    (outside : ∀ g : G, ∀ y ∈ omittedUnits E, Φ (q (g*(y,1))) u₀ = Φ (q g) u₀)
    (act : ∀ (g : G) (v : E) (m : InvertibleAt v.val),
      Φ (q (g * harmonicInsert v.val m)) u₀ =
      Φ (q g) (Function.update (β := fun v : E => (M v).D.X (σ v)) u₀ v
        ((M v).D.ρ (σ v) ((M v).H.e (projAt v.val m))
        (harmonicAxisNew M J σ v))))
    (n : ℕ)
    (weight : harmonicArchPoint (fun _ => 2*n+1) (fun y => Φ y u₀)) :
    let C := ∏ v ∈ E, (p v:ℝ)^(c₀ v)
    ∀ t : ℝ, 0 < t →
      harmonicAxisEval M σ E Φ n ((C*t)⁻¹) u₀ =
        (C:ℂ)^(n+1) * (Complex.I*t)^(2*(n+1)) * harmonicAxisEval M σ E Φ n t w₀ := by
  intro C t ht
  obtain ⟨j⟩ := (inferInstance : Nonempty (InfinitePlace ℚ))
  have e : C = (N₀:ℝ) := by simp [C,harmonicAxisConductor]
  let g := harmonicAxisPoint t
  let x := finiteDiagonal ℚ (harmonicAxisMatrix N₀ h₀)
  have rot := (weight j (q (g * (x,1)))).1 (π/2)
  simp only [quotientRight_project,Complex.ofReal_div,Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I] at rot
  have he : Φ (q (harmonicAxisPoint ((N₀:ℝ)*t)⁻¹)) u₀ =
      Complex.I^(2*(n+1)) * Φ (q g) w₀ := by
    rw [harmonic_axis_invert N₀ h₀ t ht j]
    exact rot.trans (by rw [harmonic_axis_tensor M J σ E Φ outside act,show 2*n+1+1 = 2*(n+1) by omega])
  have h : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  simp only [e,harmonicAxisEval,MultilinearMap.smul_apply,smul_eq_mul,he,
    Complex.ofReal_inv,Complex.ofReal_mul,inv_pow,inv_inv,mul_pow]
  unfold g
  rw [pow_mul]
  field_simp
  ring

theorem harmonic_axis_adelic_fe
    (outside : ∀ g : G, ∀ y ∈ omittedUnits E, Φ (q (g*(y,1))) u₀ = Φ (q g) u₀)
    (act : ∀ (g : G) (v : E) (m : InvertibleAt v.val),
      Φ (q (g * harmonicInsert v.val m)) u₀ =
      Φ (q g) (Function.update (β := fun v : E => (M v).D.X (σ v)) u₀ v
        ((M v).D.ρ (σ v) ((M v).H.e (projAt v.val m))
        (harmonicAxisNew M J σ v))))
    (n : ℕ)
    (weight : harmonicArchPoint (fun _ => 2*n+1) (fun y => Φ y u₀))
    (unram : ∀ v ∉ E, ((J v).label (σ v)).1 = 0) (L : ℂ → ℂ)
    (data : harmonicAxisData (fun t => harmonicAxisEval M σ E Φ n t u₀) (n+1) L) :
    harmonicStandardFE 1 (fun a : Nat.Primes => a.val) (fun _ : Unit => 2*(n+1))
      (fun a => (J (harmonicRatPlace a.val)).label (σ (harmonicRatPlace a.val))) L :=
  harmonic_rat_axis_fe M J σ E n unram (harmonicAxisEval M σ E Φ n) data
    (harmonic_axis_covariance M J σ E Φ outside act n weight)

end QuadraticTwists.Hilbert.Hecke
