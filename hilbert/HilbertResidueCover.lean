import HilbertFiniteOrbital

/-! §25. A scalar integral lift of the open cell forces a cover
by translates of the unit plane. The reduction kernel is (d). -/
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
variable {K O R : Type*} [Field K] [CommRing O] [CommRing R]

def plane (ι : O →+* K) : Set (K × K) :=
  {z | ∃ a b : O, ι a = z.1 ∧ ι b = z.2}

def tile (ι : O →+* K) (d : O) (lift : R → O) (p : R × R) : Set (K × K) :=
  {z | (z.1 - ι (lift p.1)/ι d, z.2 - ι (lift p.2)/ι d) ∈ plane ι}

theorem residue_cover (ι : O →+* K) (hi : Function.Injective ι)
    (π : O →+* R) (lift : R → O) (hl : ∀ a, π (lift a) = a)
    (d c : O) (hd : ι d ≠ 0) (ker : ∀ a, π a = 0 ↔ d ∣ a)
    (x y b : K) (hc : ι c = ι d ^ 2 * b)
    (hs : ∀ i j, ∃ a, ι a = ι d * cell x y b i j) :
    ∃ p : R × R, p.1*p.2 = π c ∧ (x,y) ∈ tile ι d lift p := by
  obtain ⟨X,hX⟩ := hs 0 0
  obtain ⟨Y,hY⟩ := hs 1 1
  obtain ⟨Z,hZ⟩ := hs 0 1
  simp [cell] at hX hY hZ
  have e : X*Y-c = d*Z := by
    apply hi
    rw [map_sub,map_mul,map_mul,hX,hY,hZ,hc]
    ring
  have coord (a : O) (w : K) (ha : ι a = ι d*w) :
      ∃ t : O, ι t = w - ι (lift (π a))/ι d := by
    obtain ⟨t,ht⟩ := (ker (a-lift (π a))).mp (by rw [map_sub,hl,sub_self])
    have ht' := congrArg ι ht
    rw [map_sub,map_mul,ha] at ht'
    refine ⟨t,?_⟩
    field_simp
    linear_combination -ht'
  refine ⟨(π X,π Y),?_,?_⟩
  · exact sub_eq_zero.mp (by rw [← map_mul,← map_sub]; exact (ker _).mpr ⟨Z,e⟩)
  · obtain ⟨a,ha⟩ := coord X x hX
    obtain ⟨b,hb⟩ := coord Y y hY
    exact ⟨a,b,ha,hb⟩

end QuadraticTwists.Hilbert.Hecke
