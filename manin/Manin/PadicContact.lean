import Manin.PadicDisk
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Lemma 6.2. The norm, topology and height use the same normal
parameter as the computation of the local measure. -/
namespace Manin
open Set

variable {p : ℕ} [hp : Fact p.Prime] {Y D P : Type*}
    {A : P → Set D} {L : P → D → Y × ℤ_[p]} {U : Set D}

theorem padic_order_one_norm (x : ℤ_[p]) :
    x ∈ padicOrderOne p ↔ ‖x‖ = (p : ℝ)⁻¹ := by
  rw [← padicOrderOne_image p]
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  constructor
  · rintro ⟨w,hw,rfl⟩
    rw [norm_mul,PadicInt.norm_p,PadicInt.isUnit_iff.mp (padic_unit_iff_residue.mpr hw),mul_one]
  · intro hx
    obtain ⟨w,rfl⟩ := (PadicInt.norm_lt_one_iff_dvd x).mp
      (hx.trans_lt (inv_lt_one_of_one_lt₀ hp1))
    refine ⟨w, padic_unit_iff_residue.mp (PadicInt.isUnit_iff.mpr ?_),rfl⟩
    rw [norm_mul,PadicInt.norm_p] at hx
    exact mul_left_cancel₀ (inv_ne_zero (zero_lt_one.trans hp1).ne') (hx.trans (mul_one _).symm)

theorem padic_order_one_clopen (p : ℕ) [hp : Fact p.Prime] : IsClopen (padicOrderOne p) := by
  have he : padicOrderOne p = Metric.sphere 0 (p : ℝ)⁻¹ := by
    ext x
    rw [padic_order_one_norm,Metric.mem_sphere,dist_zero_right]
  rw [he]
  exact IsUltrametricDist.isClopen_sphere _ (inv_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero))

theorem padic_contact_clopen [TopologicalSpace D] [Finite P]
    (hU : U = ⋃ i, padicContact (A i) (L i))
    (ha : ∀ i, IsClopen (A i)) (hl : ∀ i, Continuous fun x => (L i x).2) :
    IsClopen U := by
  have hc (i : P) : IsClopen (padicContact (A i) (L i)) :=
    (ha i).inter ((padic_order_one_clopen p).preimage (hl i))
  rw [hU]
  exact ⟨isClosed_iUnion_of_finite fun i => (hc i).1,isOpen_iUnion fun i => (hc i).2⟩

theorem padic_contact_stable {g : D → D} (τ : Equiv.Perm P)
    (hU : U = ⋃ i, padicContact (A i) (L i))
    (ha : ∀ i x, g x ∈ A (τ i) ↔ x ∈ A i)
    (hl : ∀ i x, x ∈ A i → ∃ u : ℤ_[p]ˣ, (L (τ i) (g x)).2 = u * (L i x).2)
    (x : D) : g x ∈ U ↔ x ∈ U := by
  have hc (i : P) :
      g x ∈ padicContact (A (τ i)) (L (τ i)) ↔ x ∈ padicContact (A i) (L i) := by
    simp only [padicContact, mem_setOf_eq, ha]
    refine and_congr_right fun hx => ?_
    obtain ⟨u,hu⟩ := hl i x hx
    rw [padic_order_one_norm,padic_order_one_norm,hu,norm_mul,PadicInt.norm_units,one_mul]
  rw [hU,mem_iUnion,mem_iUnion]
  exact ⟨fun ⟨j,hj⟩ => by
    obtain ⟨i,rfl⟩ := τ.surjective j
    exact ⟨i,(hc i).mp hj⟩,fun ⟨i,hi⟩ => ⟨τ i,(hc i).mpr hi⟩⟩

theorem padic_contact_height {V : Type*} [AddCommGroup V] [Module ℝ V]
    {v : V} {u : D → V} {H : D → ℝ} (κ : V →ₗ[ℝ] ℝ)
    (hU : U = ⋃ i, padicContact (A i) (L i))
    (hu : ∀ i x, x ∈ A i → (L i x).2 ≠ 0 → u x = Real.log ‖(L i x).2‖⁻¹ • v)
    (hH : ∀ x, H x = Real.exp (κ (u x))) {x : D} (hx : x ∈ U) :
    u x = Real.log p • v ∧ H x = (p : ℝ) ^ (κ v) := by
  rw [hU,mem_iUnion] at hx
  obtain ⟨i,hx⟩ := hx
  have he := (padic_order_one_norm _).mp hx.2
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hn := norm_ne_zero_iff.mp (he.trans_ne (inv_ne_zero hp0.ne'))
  have hv := hu i x hx.1 hn
  rw [he, inv_inv] at hv
  exact ⟨hv, by rw [hH,hv,map_smul,smul_eq_mul,Real.rpow_def_of_pos hp0]⟩

end Manin
