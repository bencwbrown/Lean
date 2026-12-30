module

public import Cutting.Degeneration.JointProjective
public import Cutting.Degeneration.PlaneTransport

/-!
# The outer edge of the regular quotient for T*ℙ²

At the barycentre all pair products vanish on the edge. The surviving
coordinates are y and U, so the projected point lies on the projective
line with first homogeneous coordinate zero. The source orbit obtained
by reverse transport has the same projective coordinates.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.ProjectivePlane

open Cutting.Degeneration.Transport Hopf

theorem transportAxis_column : transportAxis (1,0) = axisCoefficients := by
  change ![(1 : ℂ), 1 + 0, -2 * 1 - 0] = axisCoefficients
  simp [axisCoefficients]

/-- The none entry is y and the some entry is U. -/
def edgeVector (U y : ℂ) : V (Option Unit) :=
  (0, fun j => j.elim y (fun _ => U))

theorem edgeVector_ne_zero (U y : ℂ) (hedge : coordMoment y + coordMoment U = 1) :
    edgeVector U y ≠ 0 := by
  intro he
  have hy : y = 0 := congrArg (fun p : V (Option Unit) => p.2 none) he
  have hu : U = 0 := congrArg (fun p : V (Option Unit) => p.2 (some ())) he
  simp [hy, hu, coordMoment] at hedge

private theorem edge_mk_congr {a b : V (Option Unit)} {ha : a ≠ 0} {hb : b ≠ 0}
    (he : a = b) :
    Projectivization.mk ℂ a ha = Projectivization.mk ℂ b hb := by
  subst b
  rfl

/-- The entire central edge projects to [0 : y : U], including both ends. -/
theorem edge_central_presentation (U y : ℂ) (hedge : coordMoment y + coordMoment U = 1) :
    let z : levelAt transportAxis barycentreLevel 1 0 :=
      ⟨edgePoint U y, edgePoint_mem U y hedge, Complex.ofReal_zero.symm⟩
    centralPresentation transportAxis_injective barycentre_regular transportAxis_column
      axisCoefficients_nonzero (jointMk z) =
      Projectivization.mk ℂ (edgeVector U y) (edgeVector_ne_zero U y hedge) := by
  intro z
  rw [centralPresentation, Homeomorph.trans_apply, stages_mk, centralHomeo_mk]
  apply edge_mk_congr
  rw [radialProduct_apply]
  refine Prod.ext ?_ rfl
  have hq := jointCoords_product transportAxis_injective transportAxis_column z 0
  change (Real.sqrt (2 / 3) : ℂ) * 0 =
    1 * (jointCoords transportAxis_injective z.val).1 at hq
  rw [mul_zero, one_mul] at hq
  change radialMap barycentreLevel axisCoefficients (jointCoords transportAxis_injective z.val).1 = 0
  rw [← hq, radialMap_zero]

/-- Following any central edge point back to the original fibre
produces a representative of the source orbit labelled [0 : y : U]. -/
theorem edge_source_presentation (U y : ℂ) (hedge : coordMoment y + coordMoment U = 1) :
    let z : levelAt transportAxis barycentreLevel 1 0 :=
      ⟨edgePoint U y, edgePoint_mem U y hedge, Complex.ofReal_zero.symm⟩
    sourcePresentation transportAxis_injective barycentre_regular transportAxis_column
      axisCoefficients_nonzero
        (jointMk ((regularEndpoint transportAxis_injective barycentre_regular).symm z)) =
      Projectivization.mk ℂ (edgeVector U y) (edgeVector_ne_zero U y hedge) := by
  intro z
  rw [← reducedEndpoint_symm_mk, sourcePresentation, Homeomorph.trans_apply,
    Homeomorph.apply_symm_apply]
  exact edge_central_presentation U y hedge

end Cutting.Degeneration.ProjectivePlane
