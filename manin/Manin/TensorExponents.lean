import Manin.EulerFinsupp
import Mathlib.Data.Finsupp.Basic

/-! §3. Reindex the distinct primes of each coordinate by the place
below them and the slot in that place. Equal shifts are not identified. -/

namespace Manin

variable {I : Type*} [Fintype I] {α P : I → Type*}

theorem sigma_exponent_support (f : ∀ j, P j →₀ ℕ) :
    (Finsupp.sigmaFinsuppEquivPiFinsupp.symm f).support =
      Finset.univ.sigma (fun j => (f j).support) := by
  ext ⟨j,p⟩
  simp only [Finsupp.mem_support_iff,Finset.mem_sigma,Finset.mem_univ,true_and]
  rfl

theorem exponent_relabel {J K : Type*} (e : J ≃ K) (f : J →₀ ℕ) :
    (Finsupp.domCongr e) f = f.embDomain e.toEmbedding := by
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply,Equiv.symm_apply_apply]
  exact (Finsupp.embDomain_apply e.toEmbedding f y).symm

theorem eulerIndexing_of_coordinates [DecidableEq I]
    {m : ℕ → ℕ} {w : ℕ → ℕ → I → ℝ} {z : ℕ → ℕ → ℂ}
    {L : ∀ j, α j → ℝ} {weight : ∀ j, α j → ℂ}
    (f : ∀ j, α j ≃ (P j →₀ ℕ)) (e : (Σ j, P j) ≃ (Σ v : ℕ, Fin (m v)))
    (u : ∀ j, P j → ℝ) (c : ∀ j, P j → ℂ)
    (hL : ∀ j x, L j x = (f j x).sum (fun p k => k • u j p))
    (hc : ∀ j x, weight j x = (f j x).prod (fun p k => c j p ^ k))
    (hw : ∀ p, w (e p).1 (e p).2 = Pi.single p.1 (u p.1 p.2))
    (hz : ∀ p, z (e p).1 (e p).2 = c p.1 p.2) :
    EulerIndexing (fun (x : ∀ j, α j) j => L j (x j))
      (fun x => ∏ j, weight j (x j)) m w z := by
  let g := (Equiv.piCongrRight f).trans Finsupp.sigmaFinsuppEquivPiFinsupp.symm
  let F (x : ∀ j, α j) := fun j => f j (x j)
  have hx (x : ∀ j, α j) (j) (p : P j) : g x ⟨j,p⟩ = F x j p := rfl
  have hs (x : ∀ j, α j) : (g x).support = Finset.univ.sigma (fun j => (F x j).support) :=
    sigma_exponent_support (F x)
  apply eulerIndexing_of_finsupp (g.trans (Finsupp.domCongr e).toEquiv)
  · intro x
    change _ = ((Finsupp.domCongr e) (g x)).sum _
    rw [exponent_relabel,Finsupp.sum_embDomain]
    simp only [Equiv.coe_toEmbedding,hw,Finsupp.sum,hs,Finset.sum_sigma,hx]
    ext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simpa only [F,Finset.sum_apply,Pi.smul_apply,Pi.single_eq_same,Finsupp.sum] using hL j (x j)
    · intro k _ hkj
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun p _ => by
        simp only [Pi.smul_apply,Pi.single_eq_of_ne hkj.symm,smul_zero]
    · simp
  · intro x
    change _ = ((Finsupp.domCongr e) (g x)).prod _
    rw [exponent_relabel,Finsupp.prod_embDomain]
    simp only [Equiv.coe_toEmbedding,hz,Finsupp.prod,hs,Finset.prod_sigma,hx]
    exact Finset.prod_congr rfl fun j _ => hc j (x j)

end Manin
