import Manin.UnitaryGeneralTate
import Manin.ValuationCompact

/-! Lemma 8.1. The elementary tensor theorem needs no extra local
compactness hypothesis in the number field model. -/
namespace Manin

theorem tate_tensor_continuation {K : Type} [Field K] [NumberField K]
    (h : UnitaryGeneralTate K) : UnitarySchwartzContinuation K :=
  unitary_specialize_tate valuation_integer_compact h

end Manin
