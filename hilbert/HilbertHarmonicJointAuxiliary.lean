import HilbertHarmonicTotallyRealFamily
import HilbertHarmonicUnramifiedLine
import HilbertHarmonicTwistGram
import HilbertHarmonicLocalContinuous

/-! §22, 5114–5123. Conditioning on actual unramified coordinates outside E. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Arithmetic.Transfer QuadraticTwists.Typical
open scoped Classical InnerProductSpace nonZeroDivisors
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel adelicMeas adelicBorel
  projMeas projBorel localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 300000
variable {F ι : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F

theorem harmonic_joint_strict (w : P) (L : TracePlace w (mixedTraceChar w)
    (localExponent (differentIdeal ℤ (𝓞 F)) w)) (A : MixedFamily w L)
    (t : L.D.Ω → L.D.Ω) (r c : ℕ) (Q : JointLabel → Prop)
    (data : harmonicRelativeInput w L A t r)
    (fixed : ∀ p, Q p → p.1.1 = c ∨ p.2.1 = c) :
    ∀ δ : ℝ, 0 < δ → localTestConclusion L.D A.label L.h t r c Q δ := by
  obtain ⟨χ,sq,sep,hc,exh,fell,irr,bls,act⟩ := data
  obtain ⟨u,_,_,_,uniq,_,_,tests⟩ :=
    harmonic_relative_tests w L A χ sq sep hc exh fell irr r bls
  have same : u = t := by
    funext σ
    obtain ⟨U,h⟩ := act σ
    exact uniq σ _ U h
  subst u
  exact (tests c Q fixed).1

theorem harmonic_auxiliary_gram (w : P) {τ : fieldAt w → ℂ} {d : ℕ}
    (L : TracePlace w τ d) (A : MixedFamily w L) (hc : BallConductor w τ d)
    (i j : L.D.Ω) (U : L.D.X i ≃ₗᵢ[ℂ] L.D.X j)
    (ψ : (fieldAt w)ˣ →* ℂ) (sq : ∀ u, ψ u ^ 2 = 1)
    (unit : ∀ u : (fieldAt w)ˣ, ‖u.val‖ = 1 → ψ u = 1)
    (tw : ∀ m z, L.D.ρ j (L.H.e (projAt w m)) (U z) =
      harmonicExtend ψ m.val.det • U (L.D.ρ i (L.H.e (projAt w m)) z)) :
    let e := (ψ (Units.mk0 A.family.a A.family.ne)).re
    (A.label j).1 = (A.label i).1 ∧
    ((A.label i).1 = 0 → harmonicEigen w L A i = e * harmonicEigen w L A j) := by
  intro e
  have hu (x : fieldAt w) (hx : ‖x‖ = 1) : harmonicExtend ψ x = 1 := by
    let u := Units.mk0 x (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))
    exact (harmonic_extend_eval ψ u).trans (unit u hx)
  obtain ⟨hj,c,_,hv⟩ := harmonic_unramified_minimal w L A i j (harmonicExtend ψ) hu U tw
  refine ⟨hj,?_⟩
  intro hi
  rw [hi] at hj
  let v := fun a => oldVector (A.family.table a).table 0
  let R := fun a m => L.D.ρ a (L.H.e (projAt w m))
  obtain ⟨hn,_,hg⟩ := harmonic_gram_entry w L A hc i hi
  have hk := (harmonic_gram_entry w L A hc j hj).2.2
  let B := frickeRep w A.family.a A.family.ne 1
  let u := Units.mk0 A.family.a A.family.ne
  have he : harmonicExtend ψ B.val.det = ψ u := by
    rw [show B.val.det = A.family.a by simp [B,frickeRep,Matrix.det_fin_two]]
    exact harmonic_extend_eval ψ u
  have eq : (A.x j:ℂ) = ψ u * (A.x i:ℂ) := by
    apply mul_right_cancel₀ (inner_self_ne_zero (𝕜:=ℂ) |>.mpr hn)
    calc
      _ = ⟪U (v i),R j B (U (v i))⟫_ℂ := by
        rw [← U.inner_map_map (v i) (v i),hv,map_smul,inner_smul_left,inner_smul_right,
          inner_smul_left,inner_smul_right,hk]
        ring
      _ = _ := by rw [tw,he,inner_smul_right,U.inner_map_map,hg,mul_assoc]
  have rev : (A.x i:ℂ) = ψ u * (A.x j:ℂ) := by rw [eq,← mul_assoc,← pow_two,sq,one_mul]
  have re : A.x i = e * A.x j := by simpa [e,u] using congrArg Complex.re rev
  unfold harmonicEigen
  rw [re]
  ring

variable [IsTotallyReal F]
variable (E : Finset (FinitePlace F)) (Y₀ : ∀ w : FinitePlace F, HarmonicKirillovData w)
local notation "L" => (fun w => harmonicKirillovPlace w (Y₀ w))
local notation "Y" => AdeleRing (𝓞 F) F
variable (x : ∀ w, ι → (harmonicKirillovPlace w (Y₀ w)).D.Ω)
    (D : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y₀ w)))
local notation "lab" => (fun w i => MixedFamily.label (D w) (x w i))

theorem harmonic_joint_auxiliary
    (t : ∀ w, (L w).D.Ω → (L w).D.Ω)
    (r : P → ℕ) (hr : ∀ w ∉ E, r w = 0)
    (χ : mellinClass F →* ℂˣ) (hs : ∀ u, χ u ^ 2 = 1)
    (fc : ∀ y : Yˣ, adjointRayIdele r y → χ (y : mellinClass F) = 1)
    (V : ∀ v i, (L v).D.X i ≃ₗᵢ[ℂ] (L v).D.X (t v i))
    (inter : ∀ v a (m : InvertibleAt v) (y : Yˣ),
      (∀ j, 0 < (mellinRealUnit j y).val) → (mellinFiniteUnit v y).val = m.val.det →
      (∀ j : P, j ≠ v → mellinFiniteUnit j y = 1) →
      ∀ z, (L v).D.ρ (t v a) ((L v).H.e (projAt v m)) (V v a z) =
        (χ (y : mellinClass F)).val • V v a ((L v).D.ρ a ((L v).H.e (projAt v m)) z))
    (sep : ∀ v i b, ∀ T : (L v).D.X i ≃ₗᵢ[ℂ] (L v).D.X b,
      (∀ g z, (L v).D.ρ b g (T z) = T ((L v).D.ρ i g z)) → i = b)
    (exh : ∀ w, harmonicExhaustiveTemperedDual w (L w))
    (fell : ∀ w i, harmonicFell (L w).D i)
    (irr : ∀ w i, harmonicHilbertIrred (L w).D i)
    (bls : ∀ w i, ((D w).label (t w i)).1 ≤ max ((D w).label i).1 (2*r w))
    (l : P → ℕ) (hl : ∀ v ∉ E, l v = 0)
    (γ : P → Bool) (e : P → Option Bool) (d : P → Option ℕ)
    (compat : ∀ w ∈ E, ∃ a, ((D w).label a).1 = l w ∧
      harmonicPrescribe γ e d w ((D w).label (t w a)) ((D w).label a))
    (adm : ℕ → ι → Prop) (s₀ : ℕ → Finset ι)
    (base : ∀ k i, i ∈ s₀ k ↔ adm k i ∧ ∀ v, (lab v i).1 = l v)
    (tw : ι → ι) (inv : Function.Involutive tw)
    (hw : ∀ k i, adm k i ↔ adm k (tw i))
    (hp : ∀ k i, adm k i → ∀ v, x v (tw i) = t v (x v i))
    (G₀ : ι → ℂ → ℂ)
    (ε : ℝ) (sign : ε * (∏ v ∈ E, labelSign (γ v)) = 1)
    (T : Finset P) (hdis : Disjoint E T) :
    let Q := harmonicJointRule E l γ e d
    let component := fun w (_ : ℕ) i => x w i
    let Z := fun (_ : ℕ) i => G₀ i (1/2)
    let W := fun (_ : ℕ) i => G₀ (tw i) (1/2)
    let yρ := fun (_ : ℕ) i (v : T) => Set.projIcc (-2:ℝ) 2 (by norm_num)
      (harmonicEigen v.val (L v.val) (D v.val) (x v.val i))
    ∃ ρ Ω, harmonicIndexedPacket E l γ e d adm lab
      (fun v i => (D v).label (t v (x v i))) (fun i => G₀ (tw i)) G₀ tw s₀ ρ Ω ∧
    (∀ n, ∀ i ∈ ρ n, ∀ v : T, (yρ n i v).val =
      harmonicEigen v.val (L v.val) (D v.val) (x v.val i)) ∧
    ∀
    (c H J₁ C A₁ M B₀ G : ℝ) (d₀ : ℕ)
    (hA : 0 ≤ A₁) (hm : 0 ≤ M) (hB : 0 ≤ B₀) (hG : 0 < G) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (κ A δ : ℝ) (hκ : 0 < κ) (hd : 0 < δ) (hd' : δ ≤ 1) (ha : 0 ≤ A)
    (count : ∀ X : ℝ, 1 ≤ X → |((awayIdeals (F:=F) ∅ X).card : ℝ) - κ * X| ≤ A * X ^ (1 - δ))
    (K h : ℕ → ℝ) (hK : Tendsto K atTop atTop) (hh : Tendsto h atTop atTop)
    (k : ℕ → InfinitePlace F → ℕ)
    (b : ℕ → ι → Finset (FinitePlace F) → ℝ) (D₀ : ℕ → ℝ)
    (rows : ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      adjointAnalyticRow E c C H J₁ A₁ M B₀ G R (K n) d₀ (k n) (Ω n) (b n) (D₀ n))
    (traces : ∀ᶠ R in atTop, ∃ s : ℕ → Finset ι,
      (∀ n i, i ∈ s n ↔ adm n i ∧ ∀ v ∉ adjointCutoff E R, ((D v).label (component v n i)).1 = 0) ∧
      harmonicLocalRows L D component (adjointCutoff E R) κ ε K s Ω
        (fun n i => adjointMass (b n i) (D₀ n) (adjointCutoff E R)) Z),
    (∀
    (lo hi : T → ℝ) (hlh : ∀ v, lo v < hi v) (hlo : ∀ v, -2 ≤ lo v) (hhi : ∀ v, hi v ≤ 2)
    (J : T → Set (Set.Icc (-2:ℝ) 2))
    (inner : ∀ v, ∀ x : Set.Icc (-2:ℝ) 2, lo v < x.val → x.val < hi v → x ∈ J v)
    (outer : ∀ v, ∀ x ∈ J v, lo v ≤ x.val ∧ x.val ≤ hi v),
    let b' := (∏ v ∈ E, (L v).pl.real {x | Q v (twistPair (D v).label (t v) x)}) *
      ∏ v : T, (harmonicModel (Ideal.absNorm v.1.maximalIdeal.asIdeal)).real (J v)
    let r := fun n => c / (∏ v, ((k n v:ℝ)-1))
    let ρb := fun n => (ρ n).filter (fun i => yρ n i ∈ Set.pi Set.univ J)
    let Ub := fun n => (harmonicFullEvent K h ρ W n).filter (fun i => yρ n i ∈ Set.pi Set.univ J)
    0 < b' ∧
    Tendsto (fun n => r n * (ρb n).card) atTop (𝓝 b') ∧
    Lower (fun n => r n * (Ub n).card) (b'/4) ∧
    1/4 ≤ liminf (fun n => ((Ub n).card : ℝ) / (ρb n).card) atTop) ∧
    let bΩ := ∏ v ∈ E, (L v).pl.real {x | Q v (twistPair (D v).label (t v) x)}
    let ν : Measure (T → Set.Icc (-2:ℝ) 2) :=
      Measure.pi fun v : T => harmonicModel (Ideal.absNorm v.1.maximalIdeal.asIdeal)
    let r := fun n => c / (∏ v, ((k n v:ℝ)-1))
    let Uev := harmonicFullEvent K h ρ W
    (∀ f : C((T → Set.Icc (-2:ℝ) 2),ℝ),
      Tendsto (fun n => r n * ∑ i ∈ ρ n, f (yρ n i)) atTop (𝓝 (bΩ * ∫ x, f x ∂ν)) ∧
      Tendsto (fun n => (∑ i ∈ ρ n, f (yρ n i)) / (ρ n).card) atTop (𝓝 (∫ x, f x ∂ν))) ∧
    (∀ f : C((T → Set.Icc (-2:ℝ) 2),ℝ), (∀ x, 0 ≤ f x) →
      Lower (fun n => r n * ∑ i ∈ Uev n, f (yρ n i)) (bΩ/4 * ∫ x, f x ∂ν) ∧
      Lower (fun n => (∑ i ∈ Uev n, f (yρ n i)) / (ρ n).card) ((∫ x, f x ∂ν)/4)) := by
  intro Q component Z W yρ
  have data := harmonic_character_relative E Y₀ D t r hr χ hs fc V inter sep exh fell irr bls
  obtain ⟨ν,sq,_,unit,_,val⟩ := harmonic_det_components χ hs E r hr fc
  let θ := fun v => (ν v (Units.mk0 (D v).family.a (D v).family.ne)).re
  have hθ (v) : |θ v| = 1 := by
    rcases sq_eq_one_iff.mp (sq v (Units.mk0 (D v).family.a (D v).family.ne)) with h|h <;>
      simp [θ,h]
  have aux (v) (hv : v ∉ E) (a) := harmonic_auxiliary_gram v (L v) (D v)
    (mixed_trace_exact v) a (t v a) (V v a) (ν v) (sq v) (unit v hv) (by
      intro m z
      obtain ⟨y,hy,hv',ho⟩ := adjoint_local_idele v (harmonicUnitDet (detUnit m))
      have pos : ∀ j, 0 < (mellinRealUnit j y).val := by simp [hy]
      have he := val v y pos ho
      rw [hv'] at he
      rw [inter v a m y pos (congrArg Units.val hv') ho]
      have eq : harmonicExtend (ν v) m.val.det = (χ (y : mellinClass F)).val :=
        (harmonic_extend_eval (ν v) (harmonicUnitDet (detUnit m))).trans he
      rw [eq])
  let lab' := fun v i => (D v).label (t v (x v i))
  obtain ⟨ρ,Ω,index⟩ := harmonic_index_sets E l γ e d adm lab lab' (fun i => G₀ (tw i)) G₀ tw
    s₀ hl base inv hw (fun k i hi v => congrArg (D v).label (hp k i hi v))
    (by
      intro k i hi v hv
      change ((D v).label (x v (tw i))).1 = _
      rw [hp k i hi v]
      exact (aux v hv _).1) (fun _ _ _ => rfl)
  have zero (n i) (hi : i ∈ ρ n) (v : T) : ((D v.val).label (x v.val i)).1 = 0 :=
    ((index.1 n i).mp hi).2.1 v.val |>.trans (hl _ (fun h => disjoint_left.mp hdis h v.property))
  refine ⟨ρ,Ω,index,?_,?_⟩
  · intro n i hi v
    have bd := (harmonic_satake_coordinate v.val (L v.val) (D v.val) _ (zero n i hi v)).1
    unfold yρ harmonicEigen
    rw [Set.projIcc_of_mem _ (abs_le.mp bd)]
  have hecke (n i) (hi : i ∈ ρ n) (v : T) : yρ n i v = Set.projIcc (-2:ℝ) 2 (by norm_num)
      (θ v.val * harmonicEigen v.val (L v.val) (D v.val) (x v.val (tw i))) := by
    rw [hp n i ((index.1 n i).mp hi).1]
    exact congrArg (Set.projIcc (-2:ℝ) 2 (by norm_num))
      ((aux v.val (fun h => disjoint_left.mp hdis h v.property) _).2 (zero n i hi v))
  let η := fun n : ℕ => 1 / ((n:ℝ)+1)
  have tests (v n) := harmonic_joint_strict v (L v) (D v) (t v) (r v) (l v) (Q v)
    (data v) (harmonic_joint_fixed E l γ e d hl v) (η n) (by unfold η; positivity)
  have norm (v) (_ : v ∉ E) := harmonic_kirillov_mass v (Y₀ v) (D v)
  have sph (v) (hv : v ∉ E) (a) : Q v (twistPair (D v).label (t v) a) ↔
      ((D v).label a).1 = 0 := by simp [Q,harmonicJointRule,hv,twistPair]
  have signv (v) (hv : v ∈ E) (a) (h : Q v (twistPair (D v).label (t v) a)) :
      labelSign ((D v).label a).2 = labelSign (γ v) := by
    unfold Q harmonicJointRule at h
    rw [if_pos hv] at h
    exact congrArg labelSign h.2.1
  have pos (v) (hv : v ∈ E) := by
    have h := harmonic_joint_compatible E Y₀ D t r l γ e d v hv (data v)
    exact h.2 (h.1.mp (compat v hv))
  have kl := harmonic_kl_auxiliary L D E T mixed_trace_exact norm hdis
  intro c H J₁ C A₁ M B₀ G d₀ hA hm hB hG hc hC κ A δ hκ hd hd' ha count K h hK hh k b D₀ rows traces
  constructor
  · intro lo hi hlh hlo hhi J inner outer
    exact harmonic_local_box_twist L D component E t Q r l η ε (fun v => labelSign (γ v))
      adm mixed_trace_exact (fun n => by unfold η; positivity) tendsto_one_div_add_atTop_nhds_zero_nat
      tests norm sph signv sign T hdis kl θ hθ c H J₁ C A₁ M B₀ G d₀ hA hm hB hG hc hC
      hκ hd hd' ha count K h hK hh k Ω b D₀ pos index.2.1 Z rows traces lo hi hlh hlo hhi J
      inner outer ρ W (fun _ => tw) (fun _ => inv) index.2.2.1 index.2.2.2.1 yρ hecke
  exact harmonic_local_continuous L D component E t Q r l η ε (fun v => labelSign (γ v))
    adm mixed_trace_exact (fun n => by unfold η; positivity) tendsto_one_div_add_atTop_nhds_zero_nat
    tests norm sph signv sign T hdis kl θ hθ c H J₁ C A₁ M B₀ G d₀ hA hm hB hG hc hC
    hκ hd hd' ha count K h hK hh k Ω b D₀ pos index.2.1 Z rows traces
    ρ W (fun _ => tw) (fun _ => inv) index.2.2.1 index.2.2.2.1 yρ hecke

end QuadraticTwists.Hilbert.Hecke
