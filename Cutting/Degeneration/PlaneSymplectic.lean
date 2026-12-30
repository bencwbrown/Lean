module

public import Cutting.Degeneration.RegularSymplectic
public import Cutting.Degeneration.PlaneTransport

/-!
# The reverse differential on the outer edge for T*ℙ²

A chart for the flow still exists where q vanishes. The test also
allows U or y to vanish at the two ends of the edge.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.ProjectivePlane

open Cutting.Degeneration.Transport

/-- The time −1 map is smooth at every central edge representative.
Its derivative preserves the fibre form on all vertical vectors there,
including directions transverse to the edge. -/
theorem edge_symplectic (U y : ℂ) (hedge : coordMoment y + coordMoment U = 1) :
    let z : levelAt transportAxis barycentreLevel 1 0 :=
      ⟨edgePoint U y, edgePoint_mem U y hedge, Complex.ofReal_zero.symm⟩
    ∃ F G, SymplecticLift transportAxis barycentreLevel (-1)
      (regularEndpoint transportAxis_injective barycentre_regular).symm z F G := by
  intro z
  exact regularEndpoint_symm_symplectic transportAxis_injective barycentre_regular z

end Cutting.Degeneration.ProjectivePlane
