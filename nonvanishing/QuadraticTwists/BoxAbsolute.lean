import QuadraticTwists.ApplyPoisson
import QuadraticTwists.Dyadic

/-! # Absolute summability in the pair (modulus, compact piece) -/

noncomputable section
namespace QuadraticTwists.DoublePoisson
open Arithmetic Poisson Filter MeasureTheory Finset
variable {ι : Type} (T : Partition ι) {D E : Primitive} {Q : ℕ}
  (J L : Instance) {u v : ℕ}

def originalPart (T : Partition ι) (J L : Instance) (D E : Primitive)
    (u v : ℕ) (p : ℕ × ι) :=
  ∑' m, original D E v (p.1+1) (cut T (Kernel.F J L u v (p.1+1)) p.2) m

def zeroPart (T : Partition ι) (J L : Instance) (i : Period Q D) (j : Period Q E)
    (u v : ℕ) (p : ℕ × ι) :=
  P (p.1+1) i j v 0 0 * transform ((p.1+1)*Q)
    (cut T (Kernel.F J L u v (p.1+1)) p.2) 0

def packetTotal (T : Partition ι) (J L : Instance) (i : Period Q D) (j : Period Q E)
    (u v : ℕ) (p : ℕ × ι) :=
  ∑' z, packet T J L i j u v (p.1+1) p.2 z


/-- Absolute convergence on the original side after grouping the
summable series in (modulus, box, m, n). -/
theorem original_parts (D E : Primitive) (u v : ℕ)
    (h : Summable (fun p : ℕ × ℕ × ℕ =>
      original D E v (p.1+1) (Kernel.F J L u v (p.1+1)) p.2)) :
    Summable (originalPart T J L D E u v) := by
  have hd := (discrete T (fun p : ℕ × ℕ × ℕ => ((p.2.1:ℝ),(p.2.2:ℝ))) _ h
    (fun p hp => support_kernel J L u v (p.1+1) _ (right_ne_zero_of_mul hp))).1
  let swap : (ℕ × ι) × (ℕ × ℕ) → (ℕ × ℕ × ℕ) × ι := fun x => ((x.1.1,x.2),x.1.2)
  have hi : Function.Injective swap := by
    rintro ⟨⟨n,b⟩,m⟩ ⟨⟨s,t⟩,r⟩
    simp [swap,and_assoc,and_left_comm]; tauto
  apply (hd.comp_injective hi).prod.congr
  intro p
  apply tsum_congr
  intro m
  dsimp only [Function.comp_apply,swap,original,cut]
  ring

variable [Countable ι]

theorem zero_parts (i : Period Q D) (j : Period Q E)
    (hu : 0 < u) (hv : 0 < v) (H : MellinBounds.Inputs) :
    Summable (zeroPart T J L i j u v) := by
  rw [← summable_norm_iff,summable_prod_of_nonneg (fun _ => norm_nonneg _)]
  constructor
  · intro n
    exact ((zero_sum T J L hu hv (n+1) ((n+1)*Q) H).mul_left
      (P (n+1) i j v 0 0)).summable.norm
  · exact (hasSum_single (E.q-1) (fun n hn => by
      have he : n+1 ≠ E.q := by intro h; exact hn (by omega)
      simp [zeroPart,other_moduli i j v he])).summable


omit [Countable ι] in
theorem packet_difference (A : Formula) (i : Period Q D) (j : Period Q E)
    (hu : 0 < u) (hv : 0 < v) (p : ℕ × ι) :
    packetTotal T J L i j u v p =
      originalPart T J L D E u v p - zeroPart T J L i j u v p :=
  (packet_sum (c:=p.1+1) T J L A i j hu hv p.2).tsum_eq

/-- Absolute summability after taking the inner frequency sum. The
order within each packet is itself immaterial by packet_sum. -/
theorem packet_absolute (A : Formula) (H : MellinBounds.Inputs)
    (i : Period Q D) (j : Period Q E)
    (hχ : ∀ n : ℕ, D.χ n = J.D.value n) (hψ : ∀ n : ℕ, E.χ n = L.D.value n)
    (hk : 6 ≤ Sieve.K J) (hl : 6 ≤ Sieve.K L) (hu : 0 < u) (hv : 0 < v) :
    Summable (packetTotal T J L i j u v) := by
  have ho := original_parts T J L D E u v
    (OffSeries.mixed_absolute J L D E hχ hψ H hk hl hu hv)
  exact (ho.sub (zero_parts T J L i j hu hv H)).congr fun p =>
    (packet_difference T J L A i j hu hv p).symm

theorem dyadic_absolute (A : Formula) (H : MellinBounds.Inputs)
    (i : Period Q D) (j : Period Q E)
    (hχ : ∀ n : ℕ, D.χ n = J.D.value n) (hψ : ∀ n : ℕ, E.χ n = L.D.value n)
    (hk : 6 ≤ Sieve.K J) (hl : 6 ≤ Sieve.K L) (hu : 0 < u) (hv : 0 < v) :
    Summable (fun p : ℕ × ℤ × ℤ =>
      ∑' z, packet Dyadic.partition J L i j u v (p.1+1) p.2 z) :=
  packet_absolute Dyadic.partition J L A H i j hχ hψ hk hl hu hv


/-- Truncation to any finite set of retained indices. In particular
the discarded cost can be estimated *before* Poisson summation. -/
theorem discard (A : Formula) (H : MellinBounds.Inputs)
    (i : Period Q D) (j : Period Q E)
    (hχ : ∀ n : ℕ, D.χ n = J.D.value n) (hψ : ∀ n : ℕ, E.χ n = L.D.value n)
    (hk : 6 ≤ Sieve.K J) (hl : 6 ≤ Sieve.K L) (hu : 0 < u) (hv : 0 < v)
    (S : Finset (ℕ × ι)) :
    ‖(∑' n : ℕ, ∑' b, ∑' z, packet T J L i j u v (n+1) b z) -
        ∑ p ∈ S, packetTotal T J L i j u v p‖ ≤
      (∑' p : ↥((S : Set (ℕ × ι))ᶜ), ‖originalPart T J L D E u v p.val‖) +
      (∑' p : ↥((S : Set (ℕ × ι))ᶜ), ‖zeroPart T J L i j u v p.val‖) := by
  let R := (S : Set (ℕ × ι))ᶜ
  have ho := (original_parts T J L D E u v
    (OffSeries.mixed_absolute J L D E hχ hψ H hk hl hu hv)).subtype R
  have hz := (zero_parts T J L i j hu hv H).subtype R
  have hp := packet_absolute T J L A H i j hχ hψ hk hl hu hv
  have ht : (∑' p : R, packetTotal T J L i j u v p.val) =
      (∑' p : R, originalPart T J L D E u v p.val) -
      (∑' p : R, zeroPart T J L i j u v p.val) := by
    refine Eq.trans ?_ (ho.tsum_sub hz)
    exact tsum_congr fun p => packet_difference T J L A i j hu hv p.val
  change ‖(∑' n, ∑' b, packetTotal T J L i j u v (n,b)) - _‖ ≤ _
  rw [← hp.tsum_prod,← hp.sum_add_tsum_compl (s:=S),add_sub_cancel_left,ht]
  exact (norm_sub_le _ _).trans (add_le_add (norm_tsum_le_tsum_norm ho.norm)
    (norm_tsum_le_tsum_norm hz.norm))

end QuadraticTwists.DoublePoisson
