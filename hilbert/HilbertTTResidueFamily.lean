import HilbertTTResidueSplit

/-! §27, v1 lines 6142–6146. The two labels on field elements are
computed separately. Their joint table is valid on a stratum with
fixed local scales and fixed absolute values of the sum. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsLocalRing MeasureTheory Finset
open scoped QuotientGroup Classical
attribute [local instance] localMeas localBorel localProper
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000
variable {F : Type} [Field F] [NumberField F]
abbrev ttO (w : FinitePlace F) := w.maximalIdeal.adicCompletionIntegers F
abbrev ttResidue (w : FinitePlace F) (n : ℕ) := ttO w ⧸ (maximalIdeal (ttO w))^n
abbrev ttEmb (w : FinitePlace F) := FinitePlace.embedding w.maximalIdeal

def ttUnitAt (w : FinitePlace F) (d : fieldAt w) (z : F) : ttO w :=
  if h : ‖ttEmb w z / d‖ = 1 then ⟨_, (completion_le _ _).mp h.le⟩ else 0

theorem tt_unit_at (w : FinitePlace F) (d : fieldAt w) (hd : d ≠ 0) (z : F)
    (hz : ‖ttEmb w z / d‖ = 1) :
    ‖(ttUnitAt w d z : fieldAt w)‖ = 1 ∧ d * (ttUnitAt w d z : fieldAt w) = ttEmb w z := by
  rw [ttUnitAt,dif_pos hz]
  exact ⟨hz,mul_div_cancel₀ _ hd⟩

variable (E : Finset (FinitePlace F))
abbrev ttLabels (n : E → ℕ) := ∀ w : E, ttResidue w.val (n w)

def ttLabel (n : E → ℕ) (d : ∀ w : E, fieldAt w.val) (z : F) : ttLabels E n :=
  fun w => Ideal.Quotient.mk ((maximalIdeal (ttO w.val))^(n w)) (ttUnitAt w.val (d w) z)

theorem tt_label_count (n : E → ℕ) :
    Nat.card (ttLabels E n × ttLabels E n) =
      (∏ w : E, (Ideal.absNorm w.val.maximalIdeal.asIdeal)^(n w))^2 := by
  rw [Nat.card_prod,pow_two]
  unfold ttLabels
  rw [Nat.card_pi]
  simp only [ttResidue,ttO,tt_residue_card]

structure ttStratum (d e : ∀ w : E, fieldAt w.val) (h : E → ℝ) where
  z : F
  y : F
  hz : ∀ w : E, ‖ttEmb w.val z / d w‖ = 1
  hy : ∀ w : E, ‖ttEmb w.val y / e w‖ = 1
  hs : ∀ w : E, ‖ttEmb w.val (z+y)‖ = h w
  reg : -z / y ≠ 1

variable (f : LocalTests F) (ν : ∀ w : E, Measure (fieldAt w.val)ˣ)

def ttExceptionalProduct {d e : ∀ w : E, fieldAt w.val} {h : E → ℝ}
    (p : ttStratum E d e h) : ℂ :=
  ∏ w : E, ∫ x, ttRegularValue w.val (f.test w.val) (ttEmb w.val (-p.z/p.y))
    (fun he => p.reg ((ttEmb w.val).injective (he.trans (map_one _).symm))) x
    ∂(ν w).prod (ν w)

theorem tt_residue_family (hf : ∀ w : E, IsLocallyConstant (f.test w.val))
    [∀ w : E, (ν w).IsHaarMeasure] (mass : ∀ w : E, ν w (Units.val ⁻¹' unitShell w.val) = 1) :
    ∃ n : E → ℕ, (∀ w, 0 < n w) ∧ Finite (ttLabels E n) ∧
    ∀ (d e : ∀ w : E, fieldAt w.val) (h : E → ℝ),
      (∀ w, d w ≠ 0) → (∀ w, e w ≠ 0) →
      ∃ T : ttLabels E n × ttLabels E n → ℂ, ∀ p : ttStratum E d e h,
        ttExceptionalProduct E f ν p = T (ttLabel E n d p.z, ttLabel E n e p.y) := by
  choose n hn using fun w : E => tt_residue_split w.val (f.test w.val) (hf w) (f.compact w.val)
  letI : ∀ w : E, Finite (ttResidue w.val (n w)) := fun w => (hn w).2.1
  refine ⟨n,fun w => (hn w).1,inferInstance,?_⟩
  intro d e h hd he
  let L := fun p : ttStratum E d e h => (ttLabel E n d p.z, ttLabel E n e p.y)
  let J := fun p : ttStratum E d e h => ttExceptionalProduct E f ν p
  have eq (p r : ttStratum E d e h) (hl : L p = L r) : J p = J r := by
    apply prod_congr rfl
    intro w _
    have hz := tt_unit_at w.val (d w) (hd w) p.z (p.hz w)
    have hy := tt_unit_at w.val (e w) (he w) p.y (p.hy w)
    have ha := tt_unit_at w.val (d w) (hd w) r.z (r.hz w)
    have hb := tt_unit_at w.val (e w) (he w) r.y (r.hy w)
    have H := (hn w).2.2 (ν w) (mass w) (d w) (e w) (hd w) (he w)
      _ _ _ _ hz.1 hy.1 ha.1 hb.1
      (by rw [hz.2,hy.2,ha.2,hb.2,← map_add,← map_add,p.hs w,r.hs w])
      (congrFun (congrArg Prod.fst hl) w) (congrFun (congrArg Prod.snd hl) w)
      (ttEmb w.val (-p.z/p.y)) (ttEmb w.val (-r.z/r.y))
      (fun h1 => p.reg ((ttEmb w.val).injective (h1.trans (map_one _).symm)))
      (fun h1 => r.reg ((ttEmb w.val).injective (h1.trans (map_one _).symm)))
      (by rw [hz.2,hy.2,map_div₀,map_neg]) (by rw [ha.2,hb.2,map_div₀,map_neg])
    exact H.2.2
  refine ⟨fun l => if hL : ∃ p, L p = l then J hL.choose else 0,?_⟩
  intro p
  change J p = if hL : ∃ r, L r = L p then J hL.choose else 0
  rw [dif_pos (show ∃ r, L r = L p from ⟨p,rfl⟩)]
  exact eq _ _ (Exists.choose_spec (show ∃ r, L r = L p from ⟨p,rfl⟩)).symm

end QuadraticTwists.Hilbert.Hecke
