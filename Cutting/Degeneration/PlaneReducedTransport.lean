module

public import Cutting.Degeneration.PlaneQuotientEdge
public import Cutting.Degeneration.ReducedTransport
import Mathlib.Tactic.NormNum

/-!
# Two regular reductions of the cut of T*ℙ²

Both maps below are induced by the gradient–Hamiltonian flow on the
original level. Crossing into the outer chamber changes the projective
scale on both sides by exactly the slack.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.ProjectivePlane

open Cutting.Hypertoric Transport

/-- At the barycentre the quotient endpoint preserves the unscaled form. -/
theorem barycentre_descent :
    SymplecticDescent (reducedEndpoint transportAxis_injective barycentre_regular)
      (centralPresentation transportAxis_injective barycentre_regular transportAxis_column
        axisCoefficients_nonzero) 1 := by
  have h := regularReducedTransport transportAxis_injective barycentre_regular
    transportAxis_column axisCoefficients_nonzero
  have hs : realSlack barycentreLevel = 0 := by
    norm_num [realSlack, barycentreLevel, Fin.sum_univ_succ]
  rwa [hs, sub_zero] at h

/-- At the outer value the same assertion has scale two thirds. -/
theorem outer_descent :
    SymplecticDescent (reducedEndpoint transportAxis_injective outer_regular)
      (centralPresentation transportAxis_injective outer_regular transportAxis_column
        axisCoefficients_nonzero) (2 / 3) := by
  have h := regularReducedTransport transportAxis_injective outer_regular
    transportAxis_column axisCoefficients_nonzero
  rwa [outer_slack, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at h

end Cutting.Degeneration.ProjectivePlane
