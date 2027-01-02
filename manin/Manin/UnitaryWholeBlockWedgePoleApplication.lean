import Manin.UnitaryWholeBlockWedgePole

/-! Provisional A181. arXiv:2612.37749v1, §28, lines 6535–6549 and 6653–6693.
Index positions from zero within each layer. The stable pair at `k` and
`k + 1` uses the earlier cap `X l k` and the successor draw. The hypotheses
require one clearing integer for all histories, labels and compatible
insertions. The geometric cover, house bounds and contact comparisons
are supplied by the history and its local models. -/

namespace Manin

open Module NumberField Real Submodule
open scoped Classical Matrix

variable {W I P Z G H F M ι : Type} [Group G] [Group H]
  {K : Subgroup G} [Field F] [NumberField F] [AddCommGroup M] [Module F M]
  [Fintype ι] [LinearOrder ι] {t : ℕ}
  (b : UnitaryWholeBlockData W I (ℕ × P) G)
  (irreducible : Set G → Prop) (dim degree : Set G → ℕ) (red : K →* H)
  (Ad : G →* (End F M)ˣ) (e : Basis ι F (End F M))
  (A D : ℕ) (B C K₀ : ℝ) (l : ℕ) (past : ℕ → I → Option (ℕ × P)) (V : Set G)

/-- The selected slot supplies the original law, residual frames and geometric
child cover. A test template records the full coset law and the local minimum.
Only the active representatives require the leading row and local models.
For each such representative the class model fixes a primitive local generator
at each prime. The application must identify its line with the transported
line and the template minimum with the contact matrix minimum on all cosets,
including those with no compatible insertion. -/
structure UnitaryWholeBlockWedgePoleLabelModel {E : Type} [Field E] [NumberField E]
    (φ : F →+* E) (u : Fin t → End F M) (H₀ : ℝ) (i : I)
    (s : UnitaryWholeBlockSlot W P Z K) (pole : Submodule F (⋀[F]^t (End F M)) → ℤ)
    (d₀ : ℕ) (X c sep : ℝ) where
  earlier : 1 < X
  gap : X ^ sep ≤ s.scale
  geometry : s.Geometry b l past V i irreducible dim degree A D
  scale : b.scale l ≤ s.scale
  test : Z → K → UnitaryWholePoleSlot P
  law : ∀ z ∈ s.residual.records, ∀ h₀, s.insertion b l past V z h₀ →
    UnitaryWholePoleSameLaw (s.slot z) (test z h₀)
  order : ∀ z ∈ s.residual.records, ∀ h₀, s.insertion b l past V z h₀ →
    let line := fun y : G ↦ (F ∙ exteriorPower.ιMulti F t u).map
      (unitaryWholeWedgeRight Ad t y⁻¹)
    (test z h₀).order = pole (line (s.frame z * h₀))
  weights : ∀ z ∈ s.residual.records, ∀ h₀, s.insertion b l past V z h₀ →
    let S := test z h₀
    (∀ p ∈ S.primes, p.Prime ∧ s.scale ≤ (p : ℝ) ∧ (p : ℝ) < 2 * s.scale) ∧
    (∀ p ∈ S.primes, S.weight p ≤ s.scale ^ (-(7 : ℝ) / 8))
  model : ∀ z ∈ s.residual.records, ∀ h₀, s.insertion b l past V z h₀ →
    0 < (test z h₀).order →
    Nonempty (UnitaryWholeWedgePoleClassModel s b l past V red Ad e u φ B C K₀ H₀ z h₀
      (test z h₀) d₀ X c)

variable {R T η : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Group T] [Finite T] [Fintype η] [DecidableEq η] [FiniteDimensional F M]
  [Nontrivial M] {E : I → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)]
  (φ : ∀ i, F →+* E i) (D₀ N : ℕ) (position : I → ℕ)

/-- At a fixed history the geometric stabilizer and the bounded generator sets
are supplied before choosing the stable pair. For each candidate position the
labels must index actual draws at its successor. The slot scale lies between
the separated earlier cap and the successor cap. A stabilizing ratio with
equal reduction must occur in the corresponding ratio set. -/
structure UnitaryWholeBlockWedgePoleHistory (d₀ : ℕ) (X : ℕ → ℝ) (c sep : ℝ) where
  Γ : Subgroup G
  U : Submodule F M
  quotient : Γ →* T
  ρ : T →* Matrix η η R
  ψ : R →+* F
  coord : U →ₗ[F] (η → F)
  chain : ℕ → Set (End F M)
  ratios : ℕ → Set Γ
  closure : UnitaryWholeClosureInputs Ad Γ U quotient ρ ψ coord
  generators : UnitaryWholeGeneratorInputs Ad Γ chain ratios
  height : ℕ → ℝ
  integral : ∀ k < finrank F (End F M), ∀ x ∈ chain k, ∀ j, ∃ y : 𝓞 F,
    (y : F) = e.repr x j ∧ house (y : F) ≤ height k
  slot : ℕ → I → UnitaryWholeBlockSlot W P Z K
  labels : ∀ k < finrank F (End F M),
    ∀ u : Fin (finrank F (span F (chain k))) → End F M,
      (∀ i, u i ∈ chain k) → LinearIndependent F u →
      span F (Set.range u) = span F (chain k) →
      ∃ (J : Finset I)
        (pole : I → Submodule F (⋀[F]^(finrank F (span F (chain k))) (End F M)) → ℤ),
        let s := slot (k + 1)
        let line := fun y : G ↦ (F ∙ exteriorPower.ιMulti F _ u).map
          (unitaryWholeWedgeRight Ad _ y⁻¹)
        J.card ≤ N ∧ (N : ℝ) ≤ b.cap l ^ D₀ ∧
        (∀ y : G, ∃ i ∈ J, 0 < pole i (line y)) ∧
        ∀ i ∈ J, position i = k + 1 ∧ (s i).scale ≤ X (k + 1) ∧
          (∀ h₀ ∈ (s i).list, ∀ h ∈ (s i).list,
            (∀ x, V (b.relative x (↑(h₀⁻¹ * h) : G)) ↔ V x) →
            h₀⁻¹ * h ∈ red.ker →
            ∃ a ∈ ratios (k + 1), (a : G) = ↑(h₀⁻¹ * h)) ∧
          Nonempty (UnitaryWholeBlockWedgePoleLabelModel b irreducible dim degree red Ad e A D
            B C K₀ l past V (φ i) u (height k) i (s i) (pole i) d₀ (X k) c sep)

/-- Select the common exterior line and derive the pole data for every
selected label. The ratio set at the larger position fixes the inverse action
on the line obtained from the smaller position. -/
theorem unitary_whole_block_wedge_pole_history_line
    {d₀ : ℕ} {X : ℕ → ℝ} {c sep : ℝ} (hd₀ : 0 < d₀)
    (hexp : c * (finrank ℚ F : ℝ) < sep) (hB : 1 ≤ B)
    (h : UnitaryWholeBlockWedgePoleHistory (Z := Z) (R := R) (T := T) (η := η)
      b irreducible dim degree red Ad e A D B C K₀ l past V φ D₀ N position d₀ X c sep) :
    UnitaryWholeBlockLineInputs (Z := Z) b irreducible dim degree red Ad A D D₀ N B C K₀
      l past V := by
  obtain ⟨k, hk, u, hu, hi, hs, _, hdim, hmove, hrat, _⟩ :=
    unitary_whole_stable_wedge_transport Ad h.Γ h.U h.quotient h.ρ h.ψ h.coord h.chain h.ratios
      h.closure h.generators
  obtain ⟨J, pole, hcard, hcap, hpos, hlabel⟩ := h.labels k hk u hu hi hs
  let s := h.slot (k + 1)
  refine ⟨_, F ∙ exteriorPower.ιMulti F _ u, J, s, pole, hdim, hmove, hcard, hcap, hpos, ?_⟩
  intro i hji
  obtain ⟨_, _, hpairs, ⟨m⟩⟩ := hlabel i hji
  refine ⟨m.geometry, m.scale, ?_, ?_⟩
  · intro h₀ hh₀ h' hh' hv hr
    obtain ⟨a, ha, he⟩ := hpairs h₀ hh₀ h' hh' hv hr
    rw [← he]
    exact (hrat a ha).2
  · exact unitary_whole_wedge_pole_class_data (s i) b l past V red Ad e u (pole i) (φ i)
      hd₀ m.earlier hexp m.gap hi hB (fun j ↦ h.integral k hk (u j) (hu j)) m.test m.law m.order
      m.weights m.model

variable [Fintype H]

/-- Apply the dimension induction to all histories of the original block.
The same label and class constants are used at every layer. The degree
budget applies to the whole family fixed before this block is drawn. -/
theorem unitary_whole_block_wedge_pole_application (proper : Set G → Prop)
    (X : ℕ → ℕ → ℝ) {d₀ : ℕ} {budget c sep : ℝ} (hd₀ : 0 < d₀)
    (hexp : c * (finrank ℚ F : ℝ) < sep) (hone : ∀ x, b.relative x 1 = x)
    (hmul : ∀ x a c, b.relative (b.relative x a) c = b.relative x (a * c))
    (hB : 1 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K₀)
    (hsep : 4 * (((D₀ + D : ℕ) : ℝ) + 1) ≤ 3 * sep)
    (hscale : ∀ l < b.layers, 2 ≤ b.scale l ∧ b.scale l ≤ b.cap l ∧
      b.cap l ^ sep ≤ b.scale (l + 1))
    (hlog : ∀ l < b.layers, log B ≤ b.scale l ^ (1 / 8 : ℝ))
    (hR : 1 ≤ b.scale 0) (hbudget : budget ≤ b.scale 0 ^ (1 / 4 : ℝ))
    (htrace : ∀ V, irreducible V → V.Nonempty)
    (hdecomp : UnitaryWholeBlockDecomposition proper irreducible dim degree b.layers)
    (history : ∀ l past V, l + dim V < b.layers → irreducible V → V.Nonempty →
      (degree V : ℝ) ≤ b.scale l →
      Nonempty (UnitaryWholeBlockWedgePoleHistory (Z := Z) (R := R) (T := T) (η := η)
        b irreducible dim degree red Ad e A D B C K₀ l past V φ D₀ N position
        d₀ (X l) c sep)) :
    UnitaryWholeBlock (b.tail 0).records (b.tail 0).weight (b.regular 0 (fun _ _ ↦ none))
      (fun w ↦ b.relative b.base '' b.frames 0 (fun _ _ ↦ none) w)
      proper degree budget
      (b.layers * (N * (Fintype.card H * (C / log 2 + 2 * K₀)))) (b.scale 0) := by
  have hstep := unitary_whole_block_step (Z := Z) b irreducible dim degree red Ad
    A D D₀ N B C K₀ hone hmul (fun l hl ↦ (hscale l hl).1)
    (fun l hl ↦ le_trans (by norm_num : (0 : ℝ) ≤ 2)
      ((hscale l hl).1.trans (hscale l hl).2.1)) hlog hC hK
    (fun l past V hl hV hd ↦ unitary_whole_block_wedge_pole_history_line b irreducible
      dim degree red Ad e A D B C K₀ l past V φ D₀ N position hd₀ hexp hB
      (Classical.choice (history l past V hl hV (htrace V hV) hd)))
  have hconst : 0 ≤ (N : ℝ) * (Fintype.card H * (C / log 2 + 2 * K₀)) := by
    have htwo : 0 < log 2 := log_pos (by norm_num)
    positivity
  intro J _ family hproper hdegree
  exact unitary_whole_block_of_steps b hconst hsep
    (fun l hl ↦ ⟨le_trans (by norm_num : (1 : ℝ) ≤ 2) (hscale l hl).1,
      (hscale l hl).2⟩) hR hbudget hstep hdecomp (A := J) family hproper hdegree

end Manin
