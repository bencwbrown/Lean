module

public import Cutting.Degeneration.KahlerTransport
public import Cutting.Degeneration.PlaneFamily

/-!
# Reversal along the entire outer edge for the cut of T*ℙ²

At the barycentre the edge is the locus q = 0. The representatives
from PlaneFamily have arbitrary U and y with h + k₂ = 1.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.ProjectivePlane

open Cutting.Degeneration.Transport

/-- Follow the actual field backwards for one unit of time. There is
a unique point of the original level flowing to the specified edge
representative, with the same auxiliary moment. -/
theorem edge_transport (U y : ℂ) (hedge : coordMoment y + coordMoment U = 1) :
    ∃! a : levelAt transportAxis barycentreLevel 1 1,
      FieldTransport transportAxis barycentreLevel (-1) (edgePoint U y) a.val ∧
      FieldTransport transportAxis barycentreLevel 1 a.val (edgePoint U y) ∧
      coordMoment a.val.2.2.2.2 = coordMoment y := by
  let z : levelAt transportAxis barycentreLevel 1 0 :=
    ⟨edgePoint U y, edgePoint_mem U y hedge, Complex.ofReal_zero.symm⟩
  let c := regularEndpoint transportAxis_injective barycentre_regular
  have hb := regularEndpoint_symm_spec transportAxis_injective barycentre_regular z
  have hf : FieldTransport transportAxis barycentreLevel 1 (c.symm z).val z.val := by
    simpa only [neg_neg] using hb.reverse
  obtain ⟨D,q,_,_,_,ht,_,he,hq⟩ :=
    hb.trajectory transportAxis_injective (edgePoint_mem U y hedge)
  have hy := (hq _ ht).2.2.2
  rw [he] at hy
  exact ⟨c.symm z, ⟨hb,hf,hy⟩, fun _ ha => Subtype.ext (ha.1.unique transportAxis_injective hb)⟩

end Cutting.Degeneration.ProjectivePlane
