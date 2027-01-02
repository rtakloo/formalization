import Manin.UnitaryMarkFinalCompare

/-! §32, Proposition 32.1, and §34, v1 lines 7383–7398, 7420–7429 and
7862–7870. The §32 estimate at a fixed background is an input on the
ordinary lists and eligible last contacts. Its error is common to all
restrictions and tests with the prescribed derivative bound. The frame
identification and the hypotheses for applying Proposition 32.1 are
separate inputs. -/

namespace Manin

open NumberField MeasureTheory
open scoped Classical nonZeroDivisors

variable {Ω P Y : Type} [Fintype Ω] {Γ : P → Type} [∀ p, Fintype (Γ p)]
    [MeasurableSpace Y] (m : Measure Y)

/-- Proposition 32.1, smooth part, at a fixed background satisfying the
support, cost and depth hypotheses. The predicate `smooth` specifies
smooth tests with a common bound on the full C^ℓ norm. The projection
is the factor average. The full law precedes the restriction H ⊆ F₀. -/
def UnitarySection32Smooth (smooth : (Y → ℝ) → Prop) (projection : (Y → ℝ) → Y → ℝ)
    (V : Finset P) (ω : Ω → ℝ) (ξ₀ : P → ℝ) (ξ : ∀ p, Γ p → ℝ)
    (F₀ : Ω → ∀ p, Γ p → Prop) (frame : Ω → ∀ p, Γ p → Y) (e : ℝ) : Prop :=
  ∀ φ : Y → ℝ, smooth φ → (∀ x y, projection φ x = projection φ y) → (∀ x, 0 ≤ φ x) →
    ∀ H : Ω → ∀ p, Γ p → Prop, (∀ o p v, H o p v → F₀ o p v) →
      (∑ o, ∑ p ∈ V, ∑ v, ω o * ξ₀ p * ξ p v *
        (if H o p v then φ (frame o p v) else 0)) ≤ (∫ x, φ x ∂m) + e

/-- A uniform error on retained contacts costs at most that error on the
full product, regardless of the mass of the restriction. -/
theorem unitary_section32_approximation
    {smooth : (Y → ℝ) → Prop} {projection : (Y → ℝ) → Y → ℝ}
    {V : Finset P} {ω : Ω → ℝ} {ξ₀ : P → ℝ} {ξ : ∀ p, Γ p → ℝ}
    {F₀ H : Ω → ∀ p, Γ p → Prop} {frame : Ω → ∀ p, Γ p → Y} {e ρ : ℝ}
    (hsource : UnitarySection32Smooth m smooth projection V ω ξ₀ ξ F₀ frame e)
    (hω : ∀ o, 0 ≤ ω o) (hω₁ : ∑ o, ω o = 1)
    (hξ₀ : ∀ p ∈ V, 0 ≤ ξ₀ p) (hξ₀₁ : ∑ p ∈ V, ξ₀ p = 1)
    (hξ : ∀ p v, 0 ≤ ξ p v) (hξ₁ : ∀ p, ∑ v, ξ p v = 1)
    (hH : ∀ o p v, H o p v → F₀ o p v)
    {φ : Y → ℝ} (hφ : smooth φ) (hproj : ∀ x y, projection φ x = projection φ y)
    (hn : ∀ x, 0 ≤ φ x) (f : Ω → ∀ p, Γ p → ℝ)
    (happrox : ∀ o p v, ω o ≠ 0 → p ∈ V →
      f o p v ≤ (if H o p v then φ (frame o p v) else 0) + ρ) :
    (∑ o, ∑ p ∈ V, ∑ v, ω o * ξ₀ p * ξ p v * f o p v) ≤
      (∫ x, φ x ∂m) + (e + ρ) := by
  have hmass : (∑ o, ∑ p ∈ V, ∑ v, ω o * ξ₀ p * ξ p v * ρ) = ρ := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hξ₁, mul_one, hξ₀₁, hω₁, one_mul]
  rw [← add_assoc, ← hmass]
  refine le_trans ?_ (add_le_add_right (hsource φ hφ hproj hn H hH) _)
  simp only [← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_le_sum fun o _ ↦ ?_
  by_cases ho : ω o = 0
  · simp [ho]
  exact Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun v _ ↦
    mul_le_mul_of_nonneg_left (happrox o p v ho hp)
      (mul_nonneg (mul_nonneg (hω o) (hξ₀ p hp)) (hξ p v))

variable {ι α κ : Type} [Fintype ι] [Fintype α] [Fintype κ]
    {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {S : Finset ℕ} (W : UnitaryMarkWindows K S α)
    {β : UnitaryPlace K → Type} [∀ b, Fintype (β b)] (w : UnitaryPlaceWeights β)
    {δ : ℝ} (mesh : UnitaryMarkMesh κ δ) (r : UnitaryMarkCells W mesh)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (hs : ∀ i, UnitaryRaySupport (q i) S)
    (depth : ∀ J, UnitaryFinalBackground q hs β J → ℝ)
    (M : (α → ℝ × κ) → UnitaryTuple q → ℕ)
    (F : ∀ J, UnitaryFinalBackground q hs β J → ℝ)
    (I : ι → Set ℝ) (A : UnitaryTuple q) (c : UnitaryLabels q) (X : ι → ℝ)
    (last : α) (t : ℝ)

omit [Fintype κ] in
/-- The restriction of the constant one records precisely the contacts
retained by A125. The complement is taken inside this same restriction. -/
theorem unitary_mark_final_restricted_complement (z : α → ℝ × κ) (J : UnitaryTuple q)
    (u : UnitaryFinalBackground q hs β J) (s : UnitaryFinalSample W β) :
    let R := fun G ↦ unitaryFinalRestricted W w q hs depth (unitaryFinalOmitted last)
      t M G z J u s
    (R (fun _ _ ↦ 1) = 1 ∧ R (fun J u ↦ 1 - F J u) = 1 - R F) ∨
      (R (fun _ _ ↦ 1) = 0 ∧ R F = 0 ∧ R (fun J u ↦ 1 - F J u) = 0) := by
  dsimp only [unitaryFinalRestricted]
  split
  · split <;> simp
  · simp

variable {N : ℕ} {L : ℝ}

/-- The error and the smooth test are fixed before choosing any cell,
divided tuple, background realization or retained contact. The frame and
its admissible domain are data for the §32 theorem on those same cells. -/
theorem unitary_mark_final_smooth_realization [IsProbabilityMeasure m]
    (smooth : (Y → ℝ) → Prop) (projection : (Y → ℝ) → Y → ℝ)
    (φ : Y → ℝ) (hφ : smooth φ) (hφ' : smooth (fun x ↦ 1 - φ x))
    (hproj : ∀ x y, projection φ x = projection φ y)
    (hproj' : ∀ x y, projection (fun x ↦ 1 - φ x) x = projection (fun x ↦ 1 - φ x) y)
    (hbound : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (hi : Integrable φ m)
    {b e ρ c₀ : ℝ} (hb : (∫ x, φ x ∂m) = b) (hρ : 0 ≤ ρ)
    (hc : ∀ y : UnitaryMarkChoice W,
      let z := unitaryFinalIndex mesh W r y
      let U := unitaryFinalCell E S mesh (z last).1 (z last).2
      U ⊆ W.window last ∧ UnitaryContactBounds U c₀ (z last).1)
    (F₀ : ∀ (_ : UnitaryMarkChoice W) J, UnitaryFinalBackground q hs β J →
      UnitaryFinalSample W β → Prop)
    (frame : ∀ (_ : UnitaryMarkChoice W) J, UnitaryFinalBackground q hs β J →
      UnitaryFinalSample W β → Y)
    (hsource : ∀ y : UnitaryMarkChoice W, ∀ J ∈ (unitaryBoxes q I (unitaryDivClass q A c)
        (unitaryMarkMeshScale W mesh q A X r y)).filter (unitaryFree q),
      let z := unitaryFinalIndex mesh W r y
      let U := fun a ↦ unitaryFinalCell E S mesh (z a).1 (z a).2
      ∀ u : UnitaryFinalBackground q hs β J,
        UnitarySection32Smooth m smooth projection
          (Finset.univ.filter fun p : ↥(W.window last) ↦ p.val ∈ U last)
          (unitaryFinalOrdinaryWeight W w U last)
          (fun p ↦ unitaryContactWeight (U last) p.val)
          (fun p ↦ w.weight (W.place last p))
          (fun o p v ↦ F₀ y J u ((unitaryFinalSplit W last).symm (⟨p,v⟩, o)))
          (fun o p v ↦ frame y J u ((unitaryFinalSplit W last).symm (⟨p,v⟩, o))) e)
    (hframe : ∀ y : UnitaryMarkChoice W, ∀ J ∈ (unitaryBoxes q I (unitaryDivClass q A c)
        (unitaryMarkMeshScale W mesh q A X r y)).filter (unitaryFree q),
      let z := unitaryFinalIndex mesh W r y
      ∀ (u : UnitaryFinalBackground q hs β J) (s : UnitaryFinalSample W β),
        (∀ a, (s a).1.val ∈ unitaryFinalCell E S mesh (z a).1 (z a).2) →
        let R := fun G ↦ unitaryFinalRestricted W w q hs depth (unitaryFinalOmitted last)
          (L ^ unitaryScaleBeta N) M G z J u s
        R (fun _ _ ↦ 1) = 1 → F₀ y J u s ∧ |R F - φ (frame y J u s)| ≤ ρ) :
    UnitaryFinalSmooth W w mesh r (E := E) q hs depth (unitaryFinalOmitted last)
      (L ^ unitaryScaleBeta N) M F I A c X last (b + (e + ρ)) ∧
    UnitaryFinalSmooth W w mesh r (E := E) q hs depth (unitaryFinalOmitted last)
      (L ^ unitaryScaleBeta N) M (fun J u ↦ 1 - F J u) I A c X last (1 - b + (e + ρ)) := by
  let G := fun J u ↦ 1 - F J u
  let t := L ^ unitaryScaleBeta N
  have hi' : (∫ x, 1 - φ x ∂m) = 1 - b := by
    rw [integral_sub (integrable_const (1 : ℝ)) hi, integral_const,
      measureReal_univ_eq_one, one_smul, hb]
  have hboth (y : UnitaryMarkChoice W) (J : UnitaryTuple q)
      (hJ : J ∈ (unitaryBoxes q I (unitaryDivClass q A c)
        (unitaryMarkMeshScale W mesh q A X r y)).filter (unitaryFree q)) :
      let z := unitaryFinalIndex mesh W r y
      let U := fun a ↦ unitaryFinalCell E S mesh (z a).1 (z a).2
      UnitaryFinalLastContact (Γ := fun p ↦ β (unitaryFinalPlace W last (y last) p)) (U last)
        (unitaryFinalOrdinaryWeight W w U last)
        (fun p ↦ w.weight (unitaryFinalPlace W last (y last) p))
        (fun o p v ↦ unitaryFinalOrdinaryWeight W w U last o *
          unitaryContactWeight (U last) p * w.weight (unitaryFinalPlace W last (y last) p) v) →
      UnitaryFinalPointwise W w mesh (E := E) q hs depth (unitaryFinalOmitted last)
        t M F last z J (b + (e + ρ)) ∧
      UnitaryFinalPointwise W w mesh (E := E) q hs depth (unitaryFinalOmitted last)
        t M G last z J (1 - b + (e + ρ)) := by
    intro z U hlaw
    let V := Finset.univ.filter fun p : ↥(W.window last) ↦ p.val ∈ U last
    let ξ₀ := fun p : ↥(W.window last) ↦ unitaryContactWeight (U last) p.val
    let ω := unitaryFinalOrdinaryWeight W w U last
    let ξ := fun p : ↥(W.window last) ↦ w.weight (W.place last p)
    have hξ₀₁ : ∑ p ∈ V, ξ₀ p = 1 := by
      unfold V ξ₀
      rw [Finset.sum_filter]
      have he : ∀ p : ↥(W.window last),
          (if p.val ∈ U last then unitaryContactWeight (U last) p.val else 0) =
            unitaryContactWeight (U last) p.val := by
        intro p
        by_cases hp : p.val ∈ U last <;> simp [unitaryContactWeight, hp]
      simp_rw [he]
      rw [Finset.sum_coe_sort (W.window last) (unitaryContactWeight (U last))]
      refine (Finset.sum_subset (hc y).1 ?_).symm.trans (hc y).2.2.2.2.2.1
      intro p _ hp
      exact if_neg hp
    have hupper (u : UnitaryFinalBackground q hs β J)
        (B : ∀ J, UnitaryFinalBackground q hs β J → ℝ)
        (ψ : Y → ℝ) (hψ : smooth ψ) (hP : ∀ x y, projection ψ x = projection ψ y)
        (hn : ∀ x, 0 ≤ ψ x)
        (ha : ∀ s : UnitaryFinalSample W β,
          let R := fun D ↦ unitaryFinalRestricted W w q hs depth (unitaryFinalOmitted last)
            t M D z J u s
          (∀ a, (s a).1.val ∈ U a) → R (fun _ _ ↦ 1) = 1 →
            R B ≤ ψ (frame y J u s) + ρ)
        (hz : ∀ s : UnitaryFinalSample W β,
          let R := fun D ↦ unitaryFinalRestricted W w q hs depth (unitaryFinalOmitted last)
            t M D z J u s
          R (fun _ _ ↦ 1) = 0 → R B = 0) :
        (∑ o : UnitaryFinalOrdinary W β last, ∑ p : ↥(W.window last),
          ∑ v : β (W.place last p), ω o * ξ₀ p * ξ p v *
            unitaryFinalRestricted W w q hs depth (unitaryFinalOmitted last) t M B z J u
              ((unitaryFinalSplit W last).symm (⟨p,v⟩, o))) ≤ (∫ x, ψ x ∂m) + (e + ρ) := by
      let sample := fun (o : UnitaryFinalOrdinary W β last) (p : ↥(W.window last))
        (v : β (W.place last p)) ↦ (unitaryFinalSplit W last).symm (⟨p,v⟩, o)
      let R := fun D s ↦ unitaryFinalRestricted W w q hs depth (unitaryFinalOmitted last)
        t M D z J u s
      let H := fun o p v ↦ (∀ a, ((sample o p v) a).1.val ∈ U a) ∧
        R (fun _ _ ↦ 1) (sample o p v) = 1
      refine le_trans ?_ (unitary_section32_approximation m (hsource y J hJ u)
        hlaw.1 hlaw.2.1 (fun p _ ↦ ((hc y).2.2.2.2.2.2 p.val).1) hξ₀₁
        (fun _ ↦ w.nonneg _) (fun _ ↦ w.total _)
        (H := H) (fun o p v h ↦ (hframe y J hJ u _ h.1 h.2).1) hψ hP hn
        (fun o p v ↦ R B (sample o p v)) ?_)
      · refine Finset.sum_le_sum fun o _ ↦ (Finset.sum_subset (Finset.subset_univ V) ?_).symm.le
        intro p _ hp
        have hp' : p.val ∉ U last := by simpa [V] using hp
        simp [ξ₀, unitaryContactWeight, hp']
      · intro o p v ho hp
        dsimp only [H]
        split
        · rename_i h
          exact ha _ h.1 h.2
        · rename_i h
          have hcell : ∀ a, ((sample o p v) a).1.val ∈ U a := by
            have he := (unitaryFinalSplit W (β := β) last).apply_symm_apply (⟨p,v⟩, o)
            intro a
            by_cases ha' : a = last
            · subst a
              have he' : sample o p v last = ⟨p,v⟩ := congrArg Prod.fst he
              rw [he']
              exact (Finset.mem_filter.mp hp).2
            · let i : {a // a ≠ last} := ⟨a,ha'⟩
              have he' : sample o p v a = o i := congrFun (congrArg Prod.snd he) i
              rw [he']
              apply Classical.byContradiction
              intro hbad
              apply ho
              refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
              rw [unitaryFinalLocal, unitaryContactWeight, if_neg hbad, zero_mul]
          have hzero := (unitary_mark_final_restricted_complement W w q hs depth M F last
            t z J u (sample o p v)).resolve_left (fun h' ↦ h ⟨hcell, h'.1⟩)
          change unitaryFinalRestricted W w q hs depth (unitaryFinalOmitted last) t M B z J u
            (sample o p v) ≤ 0 + ρ
          exact (hz _ hzero.1).le.trans (by simpa using hρ)
    constructor
    · intro u
      rw [← hb]
      refine hupper u F φ hφ hproj (fun x ↦ (hbound x).1) ?_ ?_
      · intro s R hs' h
        exact sub_le_iff_le_add'.mp (le_abs_self _
          |>.trans (hframe y J hJ u s hs' h).2)
      · intro s R h
        have he := unitary_mark_final_restricted_complement W w q hs depth M F last t z J u s
        exact (he.resolve_left (fun h' ↦ zero_ne_one (h.symm.trans h'.1))).2.1
    · intro u
      rw [← hi']
      refine hupper u G (fun x ↦ 1 - φ x) hφ' hproj'
        (fun x ↦ sub_nonneg.mpr (hbound x).2) ?_ ?_
      · intro s R hs' h
        have he := unitary_mark_final_restricted_complement W w q hs depth M F last t z J u s
        have hret := he.resolve_right (fun h' ↦ zero_ne_one (h'.1.symm.trans h))
        change unitaryFinalRestricted W w q hs depth (unitaryFinalOmitted last) t M
          (fun J u ↦ 1 - F J u) z J u s ≤ _
        dsimp only at hret
        rw [hret.2]
        have ha := (abs_le.mp (hframe y J hJ u s hs' h).2).1
        dsimp only at ha ⊢
        linarith only [ha]
      · intro s R h
        have he := unitary_mark_final_restricted_complement W w q hs depth M F last t z J u s
        exact (he.resolve_left (fun h' ↦ zero_ne_one (h.symm.trans h'.1))).2.2
  exact ⟨fun y J hJ h ↦ (hboth y J hJ h).1, fun y J hJ h ↦ (hboth y J hJ h).2⟩

end Manin
