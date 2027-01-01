import Manin.UnitaryMarkFinalCollision

/-! §34, v1 lines 7852–7859, using the box bounds at lines 5803–5816.
The prior divided scales already satisfy the upper margin. Each cell
left endpoint is at least one, even with repeated labels. This gives the
norm hypothesis on the very same partition as the final marked law.
The contact hypotheses of the final box remain inputs. Geometric contact
and the depth estimates for the residual states remain separate obligations. -/

namespace Manin
open NumberField Real
open scoped Classical nonZeroDivisors

variable {ι α τ κ σ : Type} [Fintype ι] [Fintype α] [Fintype τ] [Fintype κ]
    {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {S : Finset ℕ} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {N : ℕ} {block : α → ℕ} {δ ζ L ε C c₀ : ℝ}
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
    (g : UnitaryFixed E S N block) (ℓ : σ → (ι → ℝ) →L[ℝ] ℝ)
    (mesh : UnitaryMarkMesh κ δ) (w : UnitaryMarkWindows K S τ)
    (slot : τ → α) {a b : ι → ℝ}

/-- Uniform in the class, the prior divisor, the mesh and the selected
primes. Only the upper bound for the prior scales is needed. -/
theorem unitary_mark_final_norm (r : UnitaryMarkCells w mesh)
    (hi : ∀ i, UnitaryInterval (I i) (a i) (b i))
    (hL : 1 ≤ L) (A : UnitaryTuple q) (c : UnitaryLabels q) (X : ι → ℝ)
    (hx : UnitaryMargins ℓ ζ (exp L) (unitaryDivScale q A X))
    (x : UnitaryMarkChoice w)
    (J : UnitaryTuple q) (hJ : J ∈ (unitaryBoxes q I (unitaryDivClass q A c)
      (unitaryMarkMeshScale w mesh q A X r x)).filter (unitaryFree q)) :
    (unitaryTupleNorm q J : ℝ) ≤
      exp (((Fintype.card ι : ℝ) * (1 / ζ + log 2)) * L) := by
  let Y := unitaryMarkMeshScale w mesh q A X r x
  let Z := unitaryDivScale q A X
  have hbound (i : ι) : idealNorm (J i) ≤ exp ((1 / ζ + log 2) * L) := by
    have hZ : 0 < Z i := (rpow_pos_of_pos (exp_pos L) ζ).trans_le (hx.1 i).1
    have hd : 1 ≤ ∏ t, if w.label t = i then unitaryMarkLeft w mesh r t (x t) else 1 := by
      refine Finset.prod_const_one.symm.trans_le (Finset.prod_le_prod (fun _ _ ↦ zero_le_one)
        fun t _ ↦ ?_)
      split
      · obtain ⟨n, hn⟩ := r.dyadic t (x t)
        rw [unitaryMarkLeft, hn]
        exact one_le_mul_of_one_le_of_one_le (mesh.lower _) (one_le_pow₀ (by norm_num))
      · exact le_rfl
    have hy : 0 < Y i := div_pos hZ (zero_lt_one.trans_le hd)
    have hy' : Y i ≤ Z i := div_le_self hZ.le hd
    have hj := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hJ).1 i
    have hratio := (unitary_mem_ray_box (unitary_interval_subset (hi i)) hy).mp hj
    calc
      _ ≤ 2 * Y i :=
        (div_le_iff₀ hy).mp ((unitary_interval_subset (hi i)) hratio.2).2
      _ ≤ 2 * (exp L) ^ (1 / ζ) :=
        mul_le_mul_of_nonneg_left (hy'.trans (hx.1 i).2) (by norm_num)
      _ ≤ exp ((1 / ζ + log 2) * L) := by
        rw [rpow_def_of_pos (exp_pos L), log_exp, add_mul, mul_comm (1 / ζ), exp_add,
          mul_comm (exp (L * (1 / ζ)))]
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        exact (exp_log (by norm_num : (0 : ℝ) < 2)).symm.trans_le
          (exp_le_exp.mpr (le_mul_of_one_le_right (log_nonneg (by norm_num)) hL))
  rw [unitaryTupleNorm, Nat.cast_prod, mul_assoc, exp_nat_mul, ← Finset.card_univ,
    ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ ↦ Nat.cast_nonneg _) (fun i _ ↦ hbound i)

/-- The same partition serves the marked comparison and the collision
estimate before reinsertion. The coefficient tends to zero by
unitary_final_collision_decay for fixed c₀ and ζ. -/
theorem unitary_mark_final_box_collision
    (hi : ∀ i, UnitaryInterval (I i) (a i) (b i))
    (hz : 0 < ζ) (hc₀ : 0 < c₀) (hL : 1 ≤ L)
    (hbox : UnitaryFinalBox q I g ℓ mesh w slot ζ L ε C c₀) :
    ∃ r : UnitaryMarkCells w mesh,
      (∀ a p, UnitaryMeshBlock g L ((1 - unitaryScaleBeta N) * log L) (slot a) (r.base a p) ∧
        p.val ∈ unitaryFinalCell E S mesh (r.base a p) (r.cell a p) ∧
        unitaryFinalCell E S mesh (r.base a p) (r.cell a p) ⊆ w.window a ∧
        UnitaryFinalContact g mesh L c₀ (slot a) (r.base a p) (r.cell a p)) ∧
      ∀ (A : UnitaryTuple q) (c : UnitaryLabels q) (X : ι → ℝ),
        UnitaryMargins ℓ ζ (exp L) (unitaryDivScale q A X) →
        (∀ F : UnitaryTuple q → ℝ, (∀ J, |F J| ≤ 1) →
          |unitaryMarkAverage q I (unitaryDivClass q A c) (unitaryDivScale q A X) F -
            unitaryMarkMeshLaw w mesh q I A c X r (fun _ ↦ F)| ≤ C * δ + ε) ∧
        (∑ x : UnitaryMarkChoice w, unitaryMarkProbability w x *
          unitaryFinalCollision mesh w r q I A c X x) ≤
          unitaryFinalCollisionBound (Fintype.card τ) (unitaryScaleBeta N) c₀
            ((Fintype.card ι : ℝ) * (1 / ζ + log 2)) L := by
  obtain ⟨_, hn, _, r, hr, _, htest⟩ := hbox
  refine ⟨r, hr, fun A c X hx ↦ ⟨(htest A c X hx).2.2.1, ?_⟩⟩
  have hD : 0 ≤ (Fintype.card ι : ℝ) * (1 / ζ + log 2) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (one_div_nonneg.mpr hz.le)
      (log_nonneg (by norm_num)))
  exact unitary_mark_final_collision mesh w r q I g slot hr hn hc₀ hD hL A c X
    (unitary_mark_final_norm q I ℓ mesh w r hi hL A c X hx)

end Manin
