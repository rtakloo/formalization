import HilbertWW

/-! §§24–25. Count XY = c in a finite quotient of a DVR. Encode
each pair by the valuation of X and one residue. No cancellation by
nonunits is used, including for the zero residue. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset
variable {R : Type*} [CommRing R] [Fintype R]

theorem congruence_count (c : R) (s : Finset (R × R)) (r : ℕ)
    (eq : ∀ p ∈ s, p.1*p.2 = c)
    (g : ℕ → R) (ord : R → ℕ)
    (layers : ∀ x : R, x ∣ c → ord x ≤ r ∧ g (ord x) ∣ x ∧ x ∣ g (ord x)) :
    s.card ≤ (r+1) * Fintype.card R := by
  classical
  have ha (x : R) : ∃ z, x ∣ c → x = g (ord x)*z := by
    by_cases hx : x ∣ c
    · obtain ⟨z,hz⟩ := (layers x hx).2.1
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun h => (hx h).elim⟩
  have hb (x : R) : ∃ y, x ∣ c → c = x*y := by
    by_cases hx : x ∣ c
    · obtain ⟨y,hy⟩ := hx
      exact ⟨y,fun _ => hy⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose z hz using ha
  choose y hy using hb
  let code := fun p : R × R => z p.1 + (p.2-y p.1)
  have hd (p) (hp : p ∈ s) : p.1 ∣ c := ⟨p.2,(eq p hp).symm⟩
  have dec (p) (hp : p ∈ s) : g (ord p.1)*code p = p.1 := by
    have h := hd p hp
    obtain ⟨u,hu⟩ := (layers _ h).2.2
    unfold code
    rw [mul_add,← hz _ h,hu,mul_right_comm,mul_sub,eq p hp,← hy _ h,sub_self,zero_mul,add_zero]
  rw [← card_univ,← card_range (r+1),← card_product]
  refine card_le_card_of_injOn (fun p => (ord p.1,code p)) (fun p hp =>
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (layers _ (hd p hp)).1),mem_univ _⟩) ?_
  intro p hp q hq he
  obtain ⟨ho,he'⟩ := Prod.mk.inj he
  have h1 := dec p hp
  rw [ho,he',dec q hq] at h1
  apply Prod.ext h1.symm
  unfold code at he'
  rw [h1] at he'
  exact sub_left_inj.mp (add_left_cancel he')

theorem dvr_pairs (π c : R) (s : Finset (R × R)) (r j q : ℕ)
    (card : Fintype.card R = q^j) (eq : ∀ p ∈ s, p.1*p.2 = c)
    (ord : R → ℕ) (val : ∀ x, x ∣ c → ord x ≤ min r j)
    (gen : ∀ x, Associated x (π ^ ord x)) :
    s.card ≤ (r+1)*q^j := by
  rw [← card]
  exact congruence_count c s r eq (fun a => π^a) ord fun x hx =>
    ⟨(le_min_iff.mp (val x hx)).1,(gen x).symm.dvd,(gen x).dvd⟩

end QuadraticTwists.Hilbert.Hecke
