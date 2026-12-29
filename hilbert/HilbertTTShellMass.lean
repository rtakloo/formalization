import HilbertTTLocalSupport
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! §§26–27, v1 lines 5796–5808, 6098–6111. The central valuation is
unique for each pair of multiplicative coordinates. Hence the projected
support counts every pair just once. The two Haar measures have unit
shell mass one. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Multiplicative Function
open scoped ENNReal
variable {K : Type*} [Field K] (v : Valuation K ℤₘ₀)

def ttLayer (i : ℤ) : Set Kˣ := {a | v (a:K) = ttVal i}

def ttSupport (t : K) (r : ℤ) : Set (Kˣ × Kˣ) :=
  {p | ∃ z : Kˣ, ttLocalTest v r ((z:K) • ttRegularMatrix t p)}

def ttBox {r A B : ℤ} (p : ttShell r A B) : Set (Kˣ × Kˣ) :=
  ttLayer v (-p.val.2.2) ×ˢ ttLayer v (p.val.2.2+p.val.2.1)

theorem tt_layer_cover (a : Kˣ) : ∃ i, v (a:K) = ttVal i := by
  have h : v (a:K) ≠ 0 := (map_ne_zero v).mpr a.ne_zero
  generalize v (a:K) = c at *
  revert h
  refine WithZero.cases_on c (fun hc => False.elim (hc rfl)) ?_
  intro x _
  exact ⟨-x.toAdd,by simp [ttVal]⟩

theorem tt_box_disjoint (r A B : ℤ) : Pairwise (Disjoint on ttBox v (r:=r) (A:=A) (B:=B)) := by
  rintro ⟨⟨ℓ,j,i⟩,h⟩ ⟨⟨m,k,l⟩,g⟩ hn
  apply Set.disjoint_left.mpr
  rintro ⟨a,b⟩ ⟨ha,hb⟩ ⟨ha',hb'⟩
  have hi := (ttVal_eq (-i) (-l)).mp (Eq.trans (Eq.symm ha) ha')
  have hj := (ttVal_eq (i+j) (l+k)).mp (Eq.trans (Eq.symm hb) hb')
  dsimp only at h g
  apply hn
  apply Subtype.ext
  exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))

variable [v.IsDiscrete] {t : K} {A B : ℤ}
    (ht : t ≠ 1) (hu : v (t/(1-t)) = ttVal A) (hw : v (1+t/(1-t)) = ttVal B)

include ht hu hw in
theorem tt_support_union (r : ℤ) :
    ttSupport v t r = ⋃ p : ttShell r A B, ttBox v p := by
  ext ⟨a,b⟩
  obtain ⟨β,ha⟩ := tt_layer_cover v a
  obtain ⟨γ,hb⟩ := tt_layer_cover v b
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨ℓ,hz⟩ := tt_layer_cover v z
    have he := (tt_local_support v ht hu hw r ℓ β γ z a b hz ha hb).mp h
    refine ⟨⟨(ℓ,β+γ,-β),?_⟩,?_⟩
    · dsimp only
      exact ⟨by omega,by omega,by omega,by omega,by omega⟩
    · simp [ttBox,ttLayer,ha,hb]
  · rintro ⟨⟨⟨ℓ,j,i⟩,h⟩,ha',hb'⟩
    have hi := (ttVal_eq β (-i)).mp (ha.symm.trans ha')
    have hj := (ttVal_eq γ (i+j)).mp (hb.symm.trans hb')
    dsimp only at h
    obtain ⟨z,_,_,hz,_⟩ := (tt_realized_iff v ht hu hw r ℓ β γ).mpr
      ⟨by omega,by omega,by omega,by omega,by omega⟩
    exact ⟨z,(tt_local_support v ht hu hw r ℓ β γ z a b hz ha hb).mpr
      ⟨by omega,by omega,by omega,by omega,by omega⟩⟩

variable [MeasurableSpace Kˣ] [MeasurableMul Kˣ] (μ : Measure Kˣ)
  [μ.IsMulLeftInvariant] (hm : MeasurableSet (ttLayer v 0)) (hμ : μ (ttLayer v 0) = 1)

include hm hμ in
theorem tt_layer_mass (n : ℤ) : MeasurableSet (ttLayer v n) ∧ μ (ttLayer v n) = 1 := by
  obtain ⟨x,hx⟩ := Valuation.IsDiscrete.surj v (ttVal (-n))
  have hn : x ≠ 0 := by
    intro h
    rw [h,map_zero] at hx
    exact WithZero.coe_ne_zero hx.symm
  let a := Units.mk0 x hn
  have he : ttLayer v n = (fun u => a*u) ⁻¹' ttLayer v 0 := by
    ext u
    obtain ⟨i,hi⟩ := tt_layer_cover v u
    change v (u:K) = ttVal n ↔ v (x*(u:K)) = ttVal 0
    rw [map_mul,hi,hx,ttVal_mul,ttVal_eq,ttVal_eq]
    omega
  have hp := measurePreserving_mul_left μ a
  rw [he, hp.measure_preimage hm.nullMeasurableSet]
  exact ⟨hp.measurable hm,hμ⟩

variable [SFinite μ]
include ht hu hw hm hμ

theorem tt_support_mass (r : ℤ) :
    MeasurableSet (ttSupport v t r) ∧
    (μ.prod μ) (ttSupport v t r) = ↑((r+A+1).toNat * (r+B+1).toNat) := by
  letI := Fintype.ofEquiv _ (ttShellEquiv r A B).symm
  have hbox (p : ttShell r A B) : MeasurableSet (ttBox v p) :=
    (tt_layer_mass v μ hm hμ _).1.prod (tt_layer_mass v μ hm hμ _).1
  have hmass (p : ttShell r A B) : (μ.prod μ) (ttBox v p) = 1 := by
    rw [ttBox,Measure.prod_prod,(tt_layer_mass v μ hm hμ _).2,
      (tt_layer_mass v μ hm hμ _).2, one_mul]
  rw [tt_support_union v ht hu hw]
  refine ⟨MeasurableSet.iUnion hbox,?_⟩
  rw [measure_iUnion (tt_box_disjoint v r A B) hbox, tsum_fintype,
    ← tt_shell_card, Nat.card_eq_fintype_card]
  simp [hmass]

theorem tt_support_integral (r : ℤ) (c : ℂ) :
    (∫ p, (ttSupport v t r).indicator (fun _ => c) p ∂μ.prod μ) =
      ((r+A+1).toNat * (r+B+1).toNat : ℂ) * c := by
  obtain ⟨hs,he⟩ := tt_support_mass v ht hu hw μ hm hμ r
  rw [integral_indicator_const c hs,Measure.real,he]
  simp [Complex.real_smul]

end QuadraticTwists.Hilbert.Hecke
