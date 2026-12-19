import QuadraticTwists.SimpleZeroMixedGate

open QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile

-- side_eq_tuple is an identity, not a limit statement: its remainder
-- contains the diagonal pairs, whose concatenated pure product keeps a
-- single inverse factor at the shared prime and does not vanish.
#check @side_eq_tuple
#check @tuple_uniform
#print axioms side_eq_tuple
