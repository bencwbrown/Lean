module

public import Cutting.Hypertoric.Lemma55
public import Cutting.Hypertoric.A2Filtration

/-!
# The A₂ example on the product

Example 6.7 with rotation bound three. The dimension statement counts
fixed sections on the whole product, without invoking Theorem 5.6(i).
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric.A2

variable (K : Type*) [Field K] [CharZero K]

attribute [local instance] fibre_isPrime

theorem finrank_invariantSections_level_three :
    Module.finrank K (invariantSections (momentRows K) iota lift 1 3) = 19 :=
  (cutSectionEquiv (momentRows K) iota lift 1 3).finrank_eq.symm.trans
    (finrank_cutFiltration K)

end Cutting.Hypertoric.A2
