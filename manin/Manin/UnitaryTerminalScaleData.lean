import Manin.UnitaryMarkFinalException
import Manin.UnitaryEndpoint

/-! Provisional A133. §§32–34, v1 lines 7383–7405, 7636–7645, 7696–7723
and 7835–7840. The first coordinate of each attained cell is its full
dyadic base. Only the eligible prime set uses the relative subwindow.
The estimates are independent of the retained background, including
its realization. The geometric list law and the analytic comparison
remain separate inputs. -/

namespace Manin

open Real Filter Topology
open scoped Classical

variable {α κ : Type} [Fintype α] [Fintype κ]
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {S : Finset ℕ} {N : ℕ} {block : α → ℕ} {δ : ℝ}
    (g : UnitaryFixed E S N block) (mesh : UnitaryMarkMesh κ δ)

/-- The final round at `L = log B`. -/
noncomputable def unitaryTerminalTime (N : ℕ) (L : ℝ) : ℝ :=
  (1 - unitaryScaleBeta N) * log L

/-- The integer number of lists at each stage. -/
noncomputable def unitaryTerminalCount (N : ℕ) (L : ℝ) : ℕ :=
  ⌈exp (6 * unitaryBlockWidth N * unitaryTerminalTime N L)⌉₊

/-- The §30 bound for one list, counting the copies of each later block. -/
noncomputable def unitaryTerminalDelta (N : ℕ) (block : α → ℕ) (m : ℕ)
    (L : ℝ) (R : α → ℝ) (b : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ioc b N, (1 + (unitaryTerminalCount N L : ℝ)) ^ (j - b - 1) *
    unitaryListU N block m R j

/-- Numerical hypotheses at one attained vector. The cost bound holds
at every position of each ordinary block, hence at the least scale of
each factor copy. The contact bounds use the full eligible cell before
any restriction. -/
structure UnitaryTerminalScaleData (m : ℕ) (C ν ε L c₀ : ℝ)
    (z : α → ℝ × κ) : Prop where
  contact_pos : 0 < c₀
  scales : UnitaryListScales g L (unitaryTerminalTime N L) (fun a ↦ (z a).1)
  contact : ∀ a, UnitaryFinalContact g mesh L c₀ a (z a).1 (z a).2
  count : 1 ≤ unitaryTerminalCount N L
  depth : 2 * (L * exp (-unitaryTerminalTime N L)) = 2 * L ^ unitaryScaleBeta N
  range : ∀ a, exp (L ^ unitaryScaleBeta N) ≤ (z a).1 ∧
    log (2 * (z a).1) ≤ L * exp (-(9 / 10 * unitaryTerminalTime N L))
  frame : ∀ a, 1 ≤ unitaryFrameScale C L (unitaryTerminalTime N L) ∧
    unitaryFrameScale C L (unitaryTerminalTime N L) < (z a).1 ^ ε
  stage : ∀ a, (z a).1 ^ (-(1 / 2 : ℝ)) ≤ ε * L ^ (-(1 / 2 : ℝ))
  modulus : ∀ (b : ℕ) (p : α → ℕ), (∀ a ∈ unitaryListBlock N block b,
    p a ∈ unitaryFinalCell E S mesh (z a).1 (z a).2) →
    log (∏ a ∈ unitaryListBlock N block b, (p a : ℝ) ^ m) ≤
      unitaryListU N block m (fun a ↦ (z a).1) b
  upper : ∀ b ∈ Finset.Icc 1 N, ∃ a ∈ unitaryListBlock N block b,
    unitaryListU N block m (fun i ↦ (z i).1) b ≤
      (1 + (Fintype.card α : ℝ) * m) * log (2 * (z a).1)
  cost : ∀ (last a : α) (b : ℕ), block last = 0 → b ∈ Finset.Icc 1 N →
    a ∈ unitaryListBlock N block b →
    log (z last).1 + (unitaryTerminalCount N L : ℝ) *
      unitaryTerminalDelta N block m L (fun i ↦ (z i).1) b ≤ ε * log (z a).1
  last : ∀ a, block a = 0 →
    exp (L ^ unitaryBlockWidth N) ≤ (z a).1 ∧
    log L ≤ 2 * L ^ unitaryScaleBeta N ∧
    2 * L ^ unitaryScaleBeta N < ε * log (z a).1 ∧
    L * exp (-unitaryTerminalTime N L) *
      exp (unitaryBlockWidth N * unitaryTerminalTime N L) ≤ log (z a).1 ∧
    log (2 * (z a).1) ≤ L * exp (-unitaryTerminalTime N L) *
      exp (2 * unitaryBlockWidth N * unitaryTerminalTime N L) ∧
    (z a).1 ^ (-ν) ≤ ε * L ^ (-(1 / 2 : ℝ)) ∧
    log (2 * (z a).1) / (unitaryTerminalCount N L : ℝ) ≤
      L ^ (-2 * unitaryBlockWidth N + 8 * unitaryBlockWidth N ^ 2) ∧
    log (2 * (z a).1) / (unitaryTerminalCount N L : ℝ) < ε

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]

/-- Specialize the scale estimates to the very cells of the terminal
exception bound. There is one threshold for every attained vector,
all eligible copies and all retained backgrounds. -/
theorem unitary_terminal_scale_data (m : ℕ)
    (hb : ∀ b ∈ Finset.Icc 1 N, (unitaryListBlock N block b).Nonempty)
    {C ν ε : ℝ} (hc : 1 ≤ C) (hν : 0 < ν) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (W : UnitaryMarkWindows K S α) (r : UnitaryMarkCells W mesh)
      (c₀ : ℝ), 0 < c₀ →
      (∀ a p, UnitaryMeshBlock g L (unitaryTerminalTime N L) a (r.base a p) ∧
        p.val ∈ unitaryFinalCell E S mesh (r.base a p) (r.cell a p) ∧
        unitaryFinalCell E S mesh (r.base a p) (r.cell a p) ⊆ W.window a ∧
        UnitaryFinalContact g mesh L c₀ a (r.base a p) (r.cell a p)) →
      ∀ z ∈ Finset.univ.image (unitaryFinalIndex mesh W r),
        UnitaryTerminalScaleData g mesh m C ν ε L c₀ z := by
  have hβ := unitary_beta_range N
  have hg := unitary_gamma_pos N
  have hu : unitaryBlockWidth N < 1 / 4 := by
    have h := (unitary_block_bounds (N := N) (j := 0) (Nat.zero_le N)).2.2
    rw [(unitary_last_block N).2] at h
    linarith
  have ht : Tendsto (unitaryTerminalTime N) atTop atTop :=
    tendsto_log_atTop.const_mul_atTop (sub_pos.mpr hβ.2)
  filter_upwards [eventually_gt_atTop (1 : ℝ), unitary_scale_power N,
    unitary_scale_decay N hν he, ht.eventually (unitary_scale_depth N he),
    ht.eventually (unitary_list_cost g m hb he), ht.eventually (unitary_frame_scale g hc he),
    unitary_list_discard g (by norm_num : (0 : ℝ) < 1 / 2) he,
    unitary_endpoint_vanish hg hu (le_refl _) he] with L hL hpower hdecay hdepth hcost
      hframe hstage hend
  intro W r c₀ hc₀ hr z hz
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
  let t := unitaryTerminalTime N L
  let R a := r.base a (x a)
  have hl := zero_lt_one.trans hL
  have ht₀ : 0 ≤ t := mul_nonneg (sub_nonneg.mpr hβ.2.le) (log_nonneg hL.le)
  have hblock (a : α) : UnitaryMeshBlock g L t a (R a) := (hr a (x a)).1
  have hs : UnitaryListScales g L t R := by
    intro a
    obtain ⟨⟨j, hj⟩, hlo, hhi⟩ := hblock a
    exact ⟨j, hj, hlo, hhi⟩
  have hd : 2 * (L * exp (-t)) = 2 * L ^ unitaryScaleBeta N := by
    rw [rpow_def_of_pos hl, ← exp_log hl, log_exp, ← exp_add]
    dsimp [t, unitaryTerminalTime]
    ring_nf
  have hlog (a : α) : 0 < log (R a) :=
    lt_of_lt_of_le (by positivity) (unitary_scale_bounds hl ht₀ (hblock a).fullScale).1
  refine {
    contact_pos := hc₀
    scales := hs
    contact := ?_
    count := Nat.one_le_ceil_iff.mpr (exp_pos _)
    depth := hd
    range := ?_
    frame := ?_
    stage := fun a ↦ (hstage t R ht₀ le_rfl hs a).2
    modulus := ?_
    upper := fun b h ↦ unitary_list_upper g hs m b (hb b h)
    cost := ?_
    last := ?_
  }
  · intro a
    have h := (hr a (x a)).2.2.2
    have hp : 0 < R a := (exp_pos _).trans_le (hblock a).2.1
    exact ⟨h.1, h.2.1, unitary_mesh_cap hc₀ ((log_pos_iff hp.le).mp (hlog a)) h.2.1,
      h.2.2.2⟩
  · intro a
    refine ⟨unitary_mesh_lower hl ht₀ le_rfl (hblock a), ?_⟩
    have hhi := (hblock a).2.2
    have hp : 0 < R a := (exp_pos _).trans_le (hblock a).2.1
    refine ((log_le_iff_le_exp (by positivity)).mpr hhi).trans ?_
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (g.lower a) ht₀))) hl.le
  · intro a
    specialize hframe 0 L R
    dsimp only at hframe
    rw [pow_zero, mul_one] at hframe
    exact hframe hl hs a
  · intro b p hp
    refine unitary_list_modulus m b p (R := R) (E := E) (F := S) ?_
    intro a ha
    have hmem := hp a ha
    have hw := unitary_mem_window.mp hmem
    exact unitary_mem_window.mpr ⟨hw.1, hw.2.1, ((hr a (x a)).2.2.2.2.1.1 _ hmem)⟩
  · intro last a b hlast hb' ha
    specialize hcost 0 L R
    dsimp only at hcost
    rw [pow_zero, mul_one] at hcost
    have h := (abs_le.mp (hcost hl hs last a b hlast hb' ha)).2
    exact (div_le_iff₀ (hlog a)).mp h
  · intro a ha
    have hfull := (hblock a).fullScale
    rw [ha] at hfull
    have hbounds := unitary_scale_bounds hl ht₀ hfull
    rw [(unitary_last_block N).2, (unitary_last_block N).1] at hbounds
    have hp := hpower t (R a) ht₀ le_rfl hfull
    have hdepth' := hdepth L (R a) hl hfull
    rw [hd] at hdepth'
    obtain ⟨j, hj, _, hhi⟩ := hs a
    have hupper := (g.bounds a).1
    rw [ha, (unitary_last_block N).2, ← unitary_scale_beta] at hupper
    have hj' : (2 : ℝ) ^ (j + 1) ≤
        exp (L * exp (-((1 - 2 * unitaryBlockWidth N) *
          ((1 - 2 * unitaryBlockWidth N) * log L)))) := by
      rw [pow_succ', ← hj]
      refine hhi.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hl.le))
      rw [← unitary_scale_beta N]
      exact neg_le_neg (mul_le_mul_of_nonneg_right hupper ht₀)
    refine ⟨hp.1, hp.2.trans_eq hd, hdepth', hbounds.1, hbounds.2,
      hdecay t (R a) ht₀ le_rfl hfull, ?_, ?_⟩
    · change log (2 * R a) / (unitaryTerminalCount N L : ℝ) ≤ _
      rw [hj, unitaryTerminalCount, unitaryTerminalTime, unitary_scale_beta]
      exact unitary_endpoint_final hL.le hg hu le_rfl hj'
    · change log (2 * R a) / (unitaryTerminalCount N L : ℝ) < _
      rw [hj, unitaryTerminalCount, unitaryTerminalTime, unitary_scale_beta]
      exact hend j hj'

end Manin
