import HilbertAdjointCarrierJoint
import HilbertAdjointEndpointTrace
import HilbertAdjointEulerRay

/-! §29, lines 6920–6958. Uniqueness of the deleted value at one
from two independently normalized Euler rays. The good traces may
differ by signs and the deleted triples need not be related. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Finset
open scoped Classical Topology
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

theorem adjoint_ray_factor_eq (w : P) (s : ℂ) (a b : ℂˣ)
    (ha : ‖(a:ℂ)‖ = 1) (hb : ‖(b:ℂ)‖ = 1)
    (he : adjointTraceSq a = adjointTraceSq b) :
    adjointEulerFactor w a s = adjointEulerFactor w b s := by
  have form (u : ℂˣ) (hu : ‖(u:ℂ)‖ = 1) :
      adjointEulerFactor w u s =
        ((1-adjointPrimePower w s)*((1+adjointPrimePower w s)^2 -
          (adjointTraceSq u:ℂ)*adjointPrimePower w s))⁻¹ := by
    rw [← adjoint_trace_polynomial u hu, mul_inv, mul_inv, inv_pow]
    unfold adjointEulerFactor goodEuler adjointPrimePower
    ac_rfl
  rw [form a ha,form b hb,he]

variable (E : Finset (FinitePlace F))
    {a b : FinitePlace F → ℂˣ} {β γ : FinitePlace F × Fin 3 → ℂ} {L M : ℂ → ℂ}

theorem adjoint_ray_deleted_eq
    (ha : ∀ w ∉ E, ‖(a w : ℂ)‖ = 1) (hb : ∀ w ∉ E, ‖(b w : ℂ)‖ = 1)
    (he : ∀ w ∉ E, adjointTraceSq (a w) = adjointTraceSq (b w))
    (hβ : ∀ j, j.1 ∈ E → ‖β j‖ ≤ 1) (hγ : ∀ j, j.1 ∈ E → ‖γ j‖ ≤ 1)
    (hA : adjointTripleMatch E a β) (hB : adjointTripleMatch E b γ)
    (hr : adjointFullRay β L) (ht : adjointFullRay γ M)
    (hl : DifferentiableOn ℂ L {z | 1 < z.re}) (hm : DifferentiableOn ℂ M {z | 1 < z.re}) :
    Set.EqOn (fun s => L s * adjointDeletion E β s)
      (fun s => M s * adjointDeletion E γ s) {z | 1 < z.re} := by
  obtain ⟨A,hx⟩ := adjoint_ray_delete E ha hβ hA hr
  obtain ⟨B,hy⟩ := adjoint_ray_delete E hb hγ hB ht
  obtain ⟨x,h⟩ := exists_gt (max (max A B) 1)
  obtain ⟨hx',hx1⟩ := max_lt_iff.mp h
  obtain ⟨hA',hB'⟩ := max_lt_iff.mp hx'
  have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have dl := hl.mul (adjoint_deletion_control E β hβ).1.differentiableOn
  have dm := hm.mul (adjoint_deletion_control E γ hγ).1.differentiableOn
  refine (dl.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq
    (dm.analyticOnNhd ho) (convex_halfSpace_re_gt 1).isPreconnected
    (show (x:ℂ) ∈ {z : ℂ | 1 < z.re} from hx1) (mixed_real_ray_freq x ?_)
  intro y hyx
  change L y * adjointDeletion E β y = M y * adjointDeletion E γ y
  rw [hx y (hA'.trans hyx),hy y (hB'.trans hyx)]
  have h1 := hx1.trans hyx
  apply (adjoint_euler_log_bound E a ha y h1 y le_rfl).1.unique
  apply (adjoint_euler_log_bound E b hb y h1 y le_rfl).1.congr_fun
  exact fun w => adjoint_ray_factor_eq _ _ _ _ (ha _ w.property) (hb _ w.property)
    (he _ w.property)

theorem adjoint_ray_unique
    (ha : ∀ w ∉ E, ‖(a w : ℂ)‖ = 1) (hb : ∀ w ∉ E, ‖(b w : ℂ)‖ = 1)
    (he : ∀ w ∉ E, adjointTraceSq (a w) = adjointTraceSq (b w))
    (hβ : ∀ j, j.1 ∈ E → ‖β j‖ ≤ 1) (hγ : ∀ j, j.1 ∈ E → ‖γ j‖ ≤ 1)
    (hA : adjointTripleMatch E a β) (hB : adjointTripleMatch E b γ)
    (hr : adjointFullRay β L) (ht : adjointFullRay γ M)
    (hl : DifferentiableOn ℂ L {z | 1 < z.re}) (hm : DifferentiableOn ℂ M {z | 1 < z.re})
    (cl : ContinuousAt L 1) (cm : ContinuousAt M 1) :
    L 1 * adjointDeletion E β 1 = M 1 * adjointDeletion E γ 1 := by
  have eq := adjoint_ray_deleted_eq E ha hb he hβ hγ hA hB hr ht hl hm
  have t : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (1:ℝ)))
  have tl := (cl.mul (adjoint_deletion_control E β hβ).1.continuous.continuousAt).tendsto.comp t
  have tm := (cm.mul (adjoint_deletion_control E γ hγ).1.continuous.continuousAt).tendsto.comp t
  refine tendsto_nhds_unique (tl.congr' ?_) tm
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact eq (show (x:ℂ) ∈ {z : ℂ | 1 < z.re} from hx)

/-- A value obtained from any choice of local roots giving the prescribed
squared trace at good places. This does not require a cuspidal lift. -/
def adjointRayValue (t : P → ℝ) (J : ℂ) : Prop :=
  ∃ (a : P → ℂˣ) (β : P × Fin 3 → ℂ) (L : ℂ → ℂ),
    (∀ w ∉ E, ‖(a w:ℂ)‖ = 1 ∧ adjointTraceSq (a w) = t w) ∧
    (∀ j, j.1 ∈ E → ‖β j‖ ≤ 1) ∧ adjointTripleMatch E a β ∧ adjointFullRay β L ∧
    DifferentiableOn ℂ L {z | 1 < z.re} ∧ ContinuousAt L 1 ∧ J = L 1 * adjointDeletion E β 1

theorem adjoint_ray_value_unique {t : P → ℝ} {J K : ℂ}
    (hJ : adjointRayValue E t J) (hK : adjointRayValue E t K) : J = K := by
  obtain ⟨a,β,L,ha,hβ,hA,hr,hl,cl,rfl⟩ := hJ
  obtain ⟨b,γ,M,hb,hγ,hB,ht,hm,cm,rfl⟩ := hK
  exact adjoint_ray_unique E (fun w hw => (ha w hw).1) (fun w hw => (hb w hw).1)
    (fun w hw => (ha w hw).2.trans (hb w hw).2.symm) hβ hγ hA hB hr ht hl hm cl cm

/-- Choose the deleted value before selecting any endpoint or lift.
The old lift value is unrestricted on the exceptional set. The new
one also controls endpoint choices there using the independent rays. -/
theorem adjoint_ray_carrier {ι Λ : Type} (Ω : Finset ι)
    (level : P → ℝ) (cuspidal : Λ → Prop) (central : Λ → ℝ → ℂ)
    (conduct : Λ → ℝ) (full : Λ → ℂ → ℂ)
    (H J : ℝ) (h : InfinitePlace F → ℕ) (α : ι → P → ℂˣ)
    (unit : ∀ i ∈ Ω, ∀ w ∉ E, ‖(α i w:ℂ)‖ = 1)
    (reg : ∀ l, cuspidal l → (∀ t : ℝ, 0 < t → central l t = 1) →
      DifferentiableOn ℂ (full l) {z | 1 < z.re} ∧ ContinuousAt (full l) 1) :
    ∃ Z : ι → ℂ,
      (∀ i, ∀ z, adjointRayValue E (fun w => adjointTraceSq (α i w)) z → z = Z i) ∧
      (∀ W, adjointCarrierLift E level cuspidal central conduct full H J h Ω α W →
        adjointCarrierLift E level cuspidal central conduct full H J h Ω α Z ∧
        ∃ Y : Finset ι, (Y.card:ℝ) ≤ H ∧ ∀ i ∈ Ω \ Y, W i = Z i ∧
          adjointRayValue E (fun w => adjointTraceSq (α i w)) (Z i)) := by
  let R := fun i => adjointRayValue E (fun w => adjointTraceSq (α i w))
  have ch (i : ι) : ∃ z, ∀ u, R i u → u = z := by
    by_cases ex : ∃ z, R i z
    · obtain ⟨z,hz⟩ := ex
      exact ⟨z,fun u hu => adjoint_ray_value_unique E hu hz⟩
    exact ⟨0,fun u hu => (ex ⟨u,hu⟩).elim⟩
  choose Z hz using ch
  refine ⟨Z,hz,?_⟩
  intro W liftData
  obtain ⟨Χ,Y,X,lift,tw,β,hy,hx,fib,data⟩ := liftData
  have valid (i : ι) (hi : i ∈ Ω \ Y) : R i (W i) := by
    obtain ⟨hc,ht,hβ,matchA,ray,hW,_⟩ := data i hi
    obtain ⟨hf,ct⟩ := reg _ hc ht
    exact ⟨α i,β i,full (lift i),fun w hw => ⟨unit i (mem_sdiff.mp hi).1 w hw,rfl⟩,
      hβ,matchA,ray,hf,ct,hW⟩
  have he (i : ι) (hi : i ∈ Ω \ Y) := hz i _ (valid i hi)
  refine ⟨⟨Χ,Y,X,lift,tw,β,hy,hx,fib,?_⟩,Y,hy,?_⟩
  · intro i hi
    rw [← he i hi]
    exact data i hi
  intro i hi
  exact ⟨he i hi,he i hi ▸ valid i hi⟩

attribute [local instance] localMeas localBorel localProper mixedUnitBorel mixedUnitCountable
  adelicMeas adelicBorel finiteGroupTop

/-- Replace both the root choices in the finite norms and the
independently computed incomplete value at an arbitrary endpoint. -/
theorem adjoint_ray_endpoint {T : Finset P} (h : E ⊆ T)
    (g G : ∀ w : P, w ∉ E → AdjointGoodData w)
    (agree : ∀ w hw, adjointTraceSq (g w hw).α = adjointTraceSq (G w hw).α)
    {J K : ℂ}
    (hJ : adjointRayValue E (fun w => adjointTraceSq (adjointNormParam E g w)) J)
    (hK : adjointRayValue E (fun w => adjointTraceSq (adjointNormParam E G w)) K)
    {τ : ∀ w : P, fieldAt w → ℂ} {d : P → ℕ}
    (D : ∀ w ∈ T, TracePlace w (τ w) (d w)) (σ : ∀ w hw, (D w hw).D.Ω)
    (c : ℝ) (q : InfinitePlace F → ℝ) (n : InfinitePlace F → ℕ) (r : ℂ) :
    J = K ∧ (adjointEndpointNorm E g c q n J T h τ d D σ r ↔
      adjointEndpointNorm E G c q n K T h τ d D σ r) := by
  have ht : (fun w => adjointTraceSq (adjointNormParam E g w)) =
      (fun w => adjointTraceSq (adjointNormParam E G w)) := by
    funext w
    by_cases hw : w ∉ E
    · simpa only [adjointNormParam,dif_pos hw] using agree w hw
    simp only [adjointNormParam,dif_neg hw]
  rw [ht] at hJ
  have he := adjoint_ray_value_unique E hJ hK
  refine ⟨he,?_⟩
  rw [he]
  exact adjoint_trace_endpoint g G h (fun w _ => agree w) D σ c q n K r

end QuadraticTwists.Hilbert.Hecke
