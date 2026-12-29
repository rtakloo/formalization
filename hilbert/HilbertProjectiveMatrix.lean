import HilbertProjectiveTest

/-! The local projective group as invertible matrices modulo scalars.
Use the quotient topology, without selecting a global section. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Set
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "M₂" => Matrix (Fin 2) (Fin 2) K
abbrev InvertibleAt := {M : M₂ // M.det ≠ 0}

def scalarRel : Setoid (InvertibleAt w) where
  r M N := ∃ s : (K)ˣ, (s:K) • M.val = N.val
  iseqv := by
    constructor
    · exact fun M => ⟨1,by simp⟩
    · rintro M N ⟨s,hs⟩
      exact ⟨s⁻¹,by rw [← hs,Units.val_inv_eq_inv_val,inv_smul_smul₀ s.ne_zero]⟩
    · rintro M N P ⟨s,hs⟩ ⟨t,ht⟩
      exact ⟨t*s,by rw [Units.val_mul,mul_smul,hs,ht]⟩

abbrev ProjectiveAt := Quotient (scalarRel w)
def projAt : InvertibleAt w → ProjectiveAt w := Quotient.mk (scalarRel w)

def scaleAt (s : (K)ˣ) (M : InvertibleAt w) : InvertibleAt w :=
  ⟨(s:K) • M.val,by rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) M.property⟩

theorem projective_open : IsOpenMap (projAt w) := by
  intro S hs
  apply isOpen_coinduced.mpr
  have he : (projAt w) ⁻¹' (projAt w '' S) = ⋃ s : (K)ˣ, (scaleAt w s) ⁻¹' S := by
    ext M
    constructor
    · rintro ⟨N,hN,eq⟩
      obtain ⟨s,hh⟩ := Quotient.exact eq.symm
      exact mem_iUnion.mpr ⟨s,show scaleAt w s M ∈ S from (Subtype.ext hh : scaleAt w s M = N).symm ▸ hN⟩
    intro h
    obtain ⟨s,hs'⟩ := mem_iUnion.mp h
    exact ⟨_,hs',(Quotient.sound (s := scalarRel w) ⟨s,rfl⟩).symm⟩
  change IsOpen ((projAt w) ⁻¹' (projAt w '' S))
  rw [he]
  exact isOpen_iUnion fun s => hs.preimage
    (by unfold scaleAt; fun_prop)

attribute [local instance] localProper

theorem projective_fixed (f : ProjectiveAt w → ℂ) (hf : Continuous f)
    (hc : HasCompactSupport f) :
    ∃ t : FixedTest w, ∀ M : InvertibleAt w, ‖f (projAt w M)‖ ≤ t.B ∧
      (f (projAt w M) ≠ 0 → ∃ s : K, s • M.val ∈ t.C) := by
  have hd : Continuous (fun M : M₂ => M.det) := by
    simp only [Matrix.det_fin_two]
    fun_prop
  letI : LocallyCompactSpace M₂ := inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → K))
  letI : LocallyCompactSpace (InvertibleAt w) :=
    (isOpen_ne_fun hd continuous_const).locallyCompactSpace
  refine projective_test w (projAt w) (projective_open w) Quotient.mk_surjective
    Subtype.val continuous_subtype_val (fun M => M.property) ?_ f hf hc
  intro M N he
  obtain ⟨s,hs⟩ := Quotient.exact he
  exact ⟨s,hs⟩

def openRep (x : Fˣ) (z : pairAt w) : InvertibleAt w :=
  ⟨orbitMatrix w x z, by
    rw [orbitMatrix,cell_det]
    exact (map_ne_zero _).mpr x.ne_zero⟩

attribute [local instance] localMeas localBorel
open MeasureTheory

theorem projective_orbit (f : ProjectiveAt w → ℂ) (hf : Continuous f)
    (hc : HasCompactSupport f) :
    ∃ t : FixedTest w, ∀ (x : Fˣ) (χ : pairAt w → ℂ), Continuous χ → (∀ z, ‖χ z‖ = 1) →
      let a := fun z => χ z * f (projAt w (openRep w x z))
      AEStronglyMeasurable a (pairHaar w) ∧ (∀ z, ‖a z‖ ≤ t.B) ∧
      (∀ z, a z ≠ 0 → ∃ s : K, s • orbitMatrix w x z ∈ t.C) := by
  obtain ⟨t,ht⟩ := projective_fixed w f hf hc
  refine ⟨t,?_⟩
  intro x χ hχ hn a
  have ho : Continuous (openRep w x) := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro j k
    fin_cases j <;> fin_cases k <;> simp [orbitMatrix,cell] <;> fun_prop
  have hp : Continuous (projAt w) := continuous_coinduced_rng
  refine ⟨(hχ.mul (hf.comp (hp.comp ho))).aestronglyMeasurable,?_,?_⟩
  · intro z
    unfold a
    rw [norm_mul,hn,one_mul]
    exact (ht _).1
  intro z hz
  exact (ht (openRep w x z)).2 (fun h => hz (by simp [a,h]))

end QuadraticTwists.Hilbert.Hecke
