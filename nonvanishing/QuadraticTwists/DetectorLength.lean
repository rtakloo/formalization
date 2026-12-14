import QuadraticTwists.Projected

/-! # A common positive margin for short shifts and even powers in §§14 and 16 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.DetectorLength

def pad (l : DetectorLength) := min (l.a/1000) ((1-3*l.a)/100)

theorem pad_pos (l : DetectorLength) : 0 < l.pad :=
  lt_min (by linarith [l.pos]) (by linarith [l.lt])

theorem low (l : DetectorLength) : l.pad ≤ l.a/1000 := min_le_left _ _
theorem high (l : DetectorLength) : l.pad ≤ (1-3*l.a)/100 := min_le_right _ _

end QuadraticTwists.Arithmetic.Joint.DetectorLength
