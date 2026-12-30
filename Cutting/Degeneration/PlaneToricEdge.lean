module

public import Cutting.Degeneration.PlaneQuotientEdge
public import Cutting.Degeneration.ProjectiveMoment

/-!
# The outer facet in the barycentre example

The transported Hamiltonians over the edge q = 0 have their full
simplex boundary values. No choice of phase or division by a surviving
coordinate is needed, even at either vertex.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.ProjectivePlane

open Cutting.Degeneration.Transport Hopf

/-- The auxiliary and transverse Hamiltonians on the source orbit
over [0 : y : U] give the full edge h + k₂ = 1. -/
theorem edge_source_moments (U y : ℂ) (hedge : coordMoment y + coordMoment U = 1) :
    let z : levelAt transportAxis barycentreLevel 1 0 :=
      ⟨edgePoint U y, edgePoint_mem U y hedge, Complex.ofReal_zero.symm⟩
    let p := sourcePresentation transportAxis_injective barycentre_regular transportAxis_column
      axisCoefficients_nonzero
        (jointMk ((regularEndpoint transportAxis_injective barycentre_regular).symm z))
    toricMoment 1 p none = coordMoment y ∧
      toricMoment 1 p (some ()) = coordMoment U ∧
      toricMoment 1 p none + toricMoment 1 p (some ()) = 1 := by
  intro z p
  have hs : Hopf.sq (edgeVector U y) = 2 * 1 := by
    simp only [Hopf.sq, edgeVector, map_zero, zero_add, Fintype.sum_option, Fintype.sum_unique]
    change Complex.normSq y + Complex.normSq U = 2 * 1
    unfold coordMoment at hedge
    rw [← add_div, div_eq_iff two_ne_zero] at hedge
    exact hedge.trans (mul_comm _ _)
  have he : p = Projectivization.mk ℂ (edgeVector U y) (edgeVector_ne_zero U y hedge) :=
    edge_source_presentation U y hedge
  have hm := toricMoment_level 1 _ (edgeVector_ne_zero U y hedge) hs
  rw [he, hm none, hm (some ())]
  exact ⟨rfl, rfl, hedge⟩

end Cutting.Degeneration.ProjectivePlane
