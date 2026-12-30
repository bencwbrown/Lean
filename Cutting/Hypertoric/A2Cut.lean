module

public import Cutting.Hypertoric.Theorem56i
public import Cutting.Hypertoric.A2InvariantSections

/-!
# Example 6.7 on the cut open

The comparison transfers the level-three calculation to all sections
of the cut line in the quotient presentation.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric.A2

variable (K : Type*) [Field K] [CharZero K]

attribute [local instance] fibre_isPrime

theorem finrank_cutSections_level_three :
    Module.finrank K (cutSections (momentRows K) iota lift 3 1) = 19 :=
  (cutRestrictionEquiv iota lift 3 (momentRows_independent K) (n := 1) (by decide)
    (separatesWeights_pi K (Fin 2))).finrank_eq.symm.trans (finrank_invariantSections_level_three K)

end Cutting.Hypertoric.A2
