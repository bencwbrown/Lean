module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Vector fields in quotient charts

The differential of a chart gives the fibre coordinate in the tangent
trivialisation. Applying the differential of the inverse chart recovers
the original tangent vector.
-/

@[expose] public noncomputable section

open Bundle Filter Topology FiberBundle Set Manifold
open scoped ContDiff Manifold Bundle
namespace Cutting.Degeneration.Transport

variable {F M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]
  [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]

local notation "𝓜" => 𝓘(ℝ,F)
local notation "T" => TangentSpace 𝓘(ℝ,F)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

def fieldInChart (X : ∀ x : M, T x) (e : OpenPartialHomeomorph M F) (z : F) : F :=
  mfderiv 𝓜 𝓜 e (e.symm z) (X (e.symm z))

theorem fieldInChart_inverse (X : ∀ x : M, T x)
    {e : OpenPartialHomeomorph M F} (he : e ∈ atlas F M)
    {z : F} (hz : z ∈ e.target) :
    mfderiv 𝓜 𝓜 e.symm z (fieldInChart (M := M) (F := F) X e z : F) = X (e.symm z) := by
  have he' : e ∈ IsManifold.maximalAtlas 𝓜 1 M := IsManifold.subset_maximalAtlas he
  have hz' : z ∈ (e.extend 𝓜).target := by simpa using hz
  have hi := mfderivWithin_extend_symm_comp_mfderiv_extend he' hz'
  rw [show range 𝓜 = univ by simp,mfderivWithin_univ] at hi
  exact DFunLike.congr_fun hi (X (e.symm z))

theorem smooth_field_of_chart (X : ∀ x : M, T x)
    (h : ∀ x : M, ContDiffAt ℝ ∞ (fieldInChart X (chartAt F x)) (chartAt F x x)) :
    ContMDiff 𝓜 ((𝓜).prod 𝓜) ∞ (fun x => TotalSpace.mk' F x (X x)) := by
  intro x
  apply (Bundle.contMDiffAt_section_iff x).mpr
  apply contMDiffAt_iff_source.mpr
  apply ContMDiffAt.contMDiffWithinAt
  apply (h x).contMDiffAt.congr_of_eventuallyEq
  let e := chartAt F x
  filter_upwards [e.open_target.eventually_mem (e.map_source (mem_chart_source F x))] with z hz
  change (trivializationAt F T x ⟨e.symm z,X (e.symm z)⟩).2 = _
  have ht : e.symm z ∈ (trivializationAt F T x).baseSet := e.map_target hz
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ ht,
    TangentBundle.continuousLinearMapAt_trivializationAt (e.map_target hz)]
  rfl

end Cutting.Degeneration.Transport
