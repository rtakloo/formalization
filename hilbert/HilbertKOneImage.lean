import HilbertOriginalLevel

/-! Knightly–Li §3.3, v1 §24. The two level subgroups have
the same image modulo scalars. Only at positive level does the
determinant force the lower right entry to be a unit. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Matrix
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)

def kOneRep (r : ℕ) (m : InvertibleAt w) : Prop :=
  levelRep w r m ∧ ‖m.val 1 1 - 1‖ ≤ (q^r)⁻¹

theorem kOneRep_zero (m : InvertibleAt w) : kOneRep w 0 m ↔ levelRep w 0 m := by
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  rw [pow_zero,inv_one,sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le h.2.2.2.2 (by simp))

theorem level_lower_unit {r : ℕ} (hr : 0 < r) {m : InvertibleAt w}
    (h : levelRep w r m) : ‖m.val 1 1‖ = 1 := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  obtain ⟨hd,ha,hb,hc,he⟩ := h
  have hc' := hc.trans_lt (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq hr.ne'))
  refine le_antisymm he (le_of_not_gt fun hsmall => ?_)
  apply (lt_irrefl (1:ℝ))
  calc
    1 = ‖m.val.det‖ := hd.symm
    _ < 1 := by
      rw [det_fin_two,sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt ?_
      rw [norm_neg,norm_mul,norm_mul]
      exact max_lt ((mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt hsmall)
        ((mul_le_of_le_one_left (norm_nonneg _) hb).trans_lt hc')

theorem level_normalize {r : ℕ} (hr : 0 < r) {m : InvertibleAt w}
    (h : levelRep w r m) : ∃ n, levelRep w r n ∧ n.val 1 1 = 1 ∧ projAt w n = projAt w m := by
  have hu := level_lower_unit w hr h
  have hn : m.val 1 1 ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  let s : Kˣ := (Units.mk0 _ hn)⁻¹
  have hs : ‖(s:K)‖ = 1 := by simp [s,hu]
  refine ⟨scaleAt w s m,?_,?_,(Quotient.sound (s := scalarRel w) ⟨s,rfl⟩).symm⟩
  · simpa only [levelRep,scaleAt,det_smul,norm_mul,norm_pow,hs,one_pow,one_mul,
      Matrix.smul_apply,smul_eq_mul] using h
  change (s:K) * m.val 1 1 = 1
  exact inv_mul_cancel₀ hn

def kOneImage (r : ℕ) : Set (LocalPGL K) :=
  (pglAtHomeo w ∘ projAt w) '' {m | kOneRep w r m}

theorem kOneImage_eq (r : ℕ) :
    kOneImage w r = (pglAtHomeo w ∘ projAt w) '' {m | levelRep w r m} := by
  refine Set.Subset.antisymm (Set.image_mono fun _ h => h.1) ?_
  rintro _ ⟨m,hm,rfl⟩
  by_cases hr : r = 0
  · subst r
    exact ⟨m,(kOneRep_zero w m).mpr hm,rfl⟩
  obtain ⟨n,hl,hu,he⟩ := level_normalize w (Nat.pos_of_ne_zero hr) (m := m) hm
  exact ⟨n,⟨hl,by rw [hu,sub_self,norm_zero]; positivity⟩,congrArg (pglAtHomeo w) he⟩

theorem kOneImage_zero : kOneImage w 0 = unitAt w := by
  rw [kOneImage_eq,← level_zero_unit,Set.image_comp]
  ext g
  obtain ⟨y,rfl⟩ := (pglAtHomeo w).surjective g
  rw [Set.mem_preimage, Homeomorph.symm_apply_apply]
  exact (pglAtHomeo w).injective.mem_set_image

variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
  {label : L.D.Ω → LocalLabel} {x : L.D.Ω → ℝ}
  (A : LocalFamily w L.D L.ψ L.P L.h L.H label x)

theorem originalLevel_kOne (r : ℕ) :
    (originalLevel w L A r : Set (LocalPGL K)) = kOneImage w r := by
  rw [kOneImage_eq]
  ext g
  exact originalLevel_iff w L A r g

theorem kOne_fixed_iff (r : ℕ) (σ : L.D.Ω) (v : L.D.X σ) :
    v ∈ invariantSpace L.D (A.levels r) σ ↔
    ∀ g ∈ kOneImage w r, L.D.ρ σ (originalEquiv w L g) v = v := by
  rw [← originalLevel_kOne w L A]
  refine ⟨fun hv g hg => hv _ hg,?_⟩
  intro hv y
  obtain ⟨g,rfl⟩ := (originalEquiv w L).surjective y
  exact hv g

end QuadraticTwists.Hilbert.Hecke
