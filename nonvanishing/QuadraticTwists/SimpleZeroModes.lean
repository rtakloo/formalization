import QuadraticTwists.CenterTest
import QuadraticTwists.ClipLimit

/-! §21. The finite Hecke modes of Proposition 21.2 suffice for the
positive-part truncations in the counting argument. Only diagonal modes
are needed for a uniform first moment bound on the approximation error. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve TraceError Filter Topology Finset

abbrev Stat (J : ℕ → Instance) := ∀ k, Fin (J k).F.d → ℝ

def Modes (J : ℕ → Instance) (P : Finset ℕ) (Y : Stat J) (c : ℝ) :=
  ∀ r, LocalIndex P r → Tendsto (fun k => mean (J k).F
    (fun i => eigen (J k).F i r * Y k i)) atTop (𝓝 (if r = 1 then c else 0))

variable {J : ℕ → Instance} {P : Finset ℕ} {Y Z V : Stat J} {c d e : ℝ}

theorem Modes.limit (hy : Modes J P Y c) :
    Tendsto (fun k => mean (J k).F (Y k)) atTop (𝓝 c) := by
  have h : LocalIndex P 1 :=
    ⟨Nat.one_pos,fun p hp hd => (hp.ne_one (Nat.eq_one_of_dvd_one hd)).elim⟩
  simpa only [eigen_one,one_mul,if_pos rfl] using hy 1 h

theorem Modes.center (hy : Modes J P Y c) (H : Petersson.Inputs)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (S : Finset ℕ) (u : ℕ → ℝ) (hs : ∀ s ∈ S, LocalIndex P s) :
    Tendsto (fun k => mean (J k).F (fun i =>
      (∑ r ∈ S, u r * eigen (J k).F i r) * (Y k i - c))) atTop (𝓝 0) := by
  have hh (r : ℕ) (hr : r ∈ S) :
      Tendsto (fun k => mean (J k).F (fun i => eigen (J k).F i r * (Y k i - c)))
        atTop (𝓝 0) := by
    have ht := (hy r (hs r hr)).sub ((center_trace J H hw (hs r hr).1).mul_const c)
    simp only [ite_mul,one_mul,zero_mul,sub_self] at ht
    apply ht.congr
    intro k
    simp only [mean,mul_sub,sum_sub_distrib,sum_mul,mul_assoc]
  have ht := tendsto_finset_sum S fun r hr => (hh r hr).const_mul (u r)
  simp only [mul_zero,sum_const_zero] at ht
  apply ht.congr
  intro k
  unfold mean
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun s _ => by ring

theorem bound (R : Transfer.Inputs (fun k => (J k).F))
    (hz : Tendsto (fun k => mean (J k).F (Z k)) atTop (𝓝 d))
    (hv : Tendsto (fun k => mean (J k).F (V k)) atTop (𝓝 e))
    (hb : ∀ k i, |Y k i| ≤ Z k i + V k i) (c : ℝ) :
    ∃ A : ℝ, ∀ᶠ k in atTop, mean (J k).F (fun i => |Y k i - c|) ≤ A := by
  have ht := (hz.add hv).add ((Transfer.harmonic_mass R).mul_const |c|)
  refine ⟨d+e+1*|c|+1,?_⟩
  filter_upwards [ht.eventually_lt_const (lt_add_one _)] with k hk
  refine le_trans ?_ hk.le
  simp only [mean,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hb k i) le_rfl))
    (R.pos k i).le

theorem clip {N : ℕ} (hN : 0 < N) (R : Transfer.Inputs (fun k => (J k).F))
    (H : Petersson.Inputs) (Hh : SecondStart.Hecke) (D : Transfer.Ramanujan)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hy : Modes J (Transfer.places N) Y c)
    (hz : Tendsto (fun k => mean (J k).F (Z k)) atTop (𝓝 d))
    (hv : Tendsto (fun k => mean (J k).F (V k)) atTop (𝓝 e))
    (hb : ∀ k i, |Y k i| ≤ Z k i + V k i) :
    Tendsto (fun k => (Transfer.tilted (J k).F N (R.pos k)).avg (Y k)) atTop (𝓝 c) := by
  have ht := (Transfer.clip_limit J hN R Hh D _ (bound R hz hv hb c)
    (hy.center H hw)).add_const c
  rw [zero_add] at ht
  apply ht.congr
  intro k
  simp only [Law.avg,mul_sub,sum_sub_distrib,← sum_mul,Law.total,one_mul,sub_add_cancel]

theorem clip_linear {N : ℕ} (hN : 0 < N) (R : Transfer.Inputs (fun k => (J k).F))
    (H : Petersson.Inputs) (Hh : SecondStart.Hecke) (D : Transfer.Ramanujan)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hy : Modes J (Transfer.places N) Y c)
    (hz : Modes J P (fun k i => Y k i * Y k i) d) :
    Tendsto (fun k => (Transfer.tilted (J k).F N (R.pos k)).avg (Y k)) atTop (𝓝 c) := by
  have ht : Tendsto (fun k => mean (J k).F (fun _ => 1)) atTop (𝓝 1) := by
    simpa only [mean,mul_one] using Transfer.harmonic_mass R
  apply clip (V := fun _ _ => 1) hN R H Hh D hw hy hz.limit ht
  intro k i
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (Y k i+1),sq_nonneg (Y k i-1)]

theorem clip_bilinear {N : ℕ} (hN : 0 < N) (R : Transfer.Inputs (fun k => (J k).F))
    (H : Petersson.Inputs) (Hh : SecondStart.Hecke) (D : Transfer.Ramanujan)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hy : Modes J (Transfer.places N) (fun k i => Y k i * Z k i) c)
    (hz : Modes J P (fun k i => Y k i * Y k i) d)
    (hv : Modes J P (fun k i => Z k i * Z k i) e) :
    Tendsto (fun k => (Transfer.tilted (J k).F N (R.pos k)).avg
      (fun i => Y k i * Z k i)) atTop (𝓝 c) := by
  apply clip hN R H Hh D hw hy hz.limit hv.limit
  intro k i
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (Y k i+Z k i),sq_nonneg (Y k i-Z k i)]

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
