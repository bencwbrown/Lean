module

public import Cutting.Hypertoric.RotationFiltration
public import Cutting.Hypertoric.A2Sections

/-!
# The A₂ rotation filtration

In Part II, Example 6.7, the polynomial classes counted in
Theorem 6.1 give the entire space of sections with rotation weight at most
three.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric.A2

variable (K : Type*) [Field K] [CharZero K]

attribute [local instance] fibre_isPrime

/-- In Example 6.7 every regular section in the cut filtration at level
three belongs to the previously computed nineteen-dimensional image. -/
theorem finrank_cutFiltration :
    Module.finrank K (cutFiltration (descentSections (momentIdeal (momentRows K)) iota lift 1)
      (fun c => (rotationOpenPull iota lift (momentRows K) c).toLinearMap) 3) = 19 := by
  rw [Cutting.Hypertoric.finrank_cutFiltration (momentRows K) iota lift
    (separatesWeights_pi K (Fin 2)) 1 3, one_smul]
  exact finrank_level_three K

end Cutting.Hypertoric.A2
