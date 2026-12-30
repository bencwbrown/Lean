module

public import Cutting.Degeneration.SliceOrbifold
public import Cutting.Degeneration.StageIntermediate
public import Cutting.Degeneration.StageDimension
public import Cutting.Degeneration.StageSmooth
public import Cutting.Degeneration.StageTangent

/-!
# The three orbifold atlases

The hyperkähler quotient and its circle cut have real dimension 4n.
The circle level inside the product with the cutting line has dimension
4n + 1. The compact first group is unchanged on this intermediate level.
No regularity of the residual value is required.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι σ : Type} [Fintype ι] [Fintype σ] (W : σ → ι → ℤ)
  {lam : ι → ℤ} {d : ℝ}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000


theorem hyperMk_orbits (x y : hyperLevel W lam) :
    hyperMk W x = hyperMk W y ↔ ∃ g, (hyperAction W).act g x.val = y.val := by
  rw [hyperMk_eq]
  exact exists_congr fun _ => Subtype.ext_iff

theorem hyperAction_mem (k : (phaseMap W).ker) :
    MapsTo ((hyperAction W).act k) (hyperLevel W lam) (hyperLevel W lam) :=
  fun _ h => hyperAct_mem W (k,1) h

theorem stageAction_mem (k : stageGroup W) :
    MapsTo ((stageAction W).act k) (originalLevel W lam d) (originalLevel W lam d) :=
  fun _ h => stageAct_mem W k h

def hyperOrbifold (hi : Function.Injective (normalMap W))
    (h : HyperRegular (normalMap W) lam) :
    SliceOrbifold (hyperAction W) (hyperLevel W lam) (hyperMk W) (4 * Fintype.card σ) := by
  let _ : IsClosed ((normalMap W).range : Set (ι → ℝ)) :=
    (normalMap W).range.isClosed_of_finiteDimensional
  let _ : CompactSpace (phaseMap W).ker :=
    isCompact_iff_compactSpace.mp (phaseMap_ker_closed W).isCompact
  refine sliceOrbifold _ _ _ _ (hyperOrbit_topology W lam) (hyperMk_isOpenQuotientMap W)
    (hyperAction_mem W) (hyperMk_orbits W) (fun p => ?_)
  refine finite_slice _ _ _ _ (hyperMoment (normalMap W)) (hyperMoment_smooth _)
    ?_ (hyperAction_mem W) (h _ p.property) (hyperAction_finite W h p.property)
    (hyperExp_injective W h p.property) ?_ (hyper_dimension W hi)
  · intro a
    rw [show hyperMoment (normalMap W) p.val = _ from p.property]
    rfl
  intro a
  rw [hyperAction_velocity]
  exact hyperVertical_tangent _ a

def intermediateOrbifold (hi : Function.Injective (normalMap W))
    (h : CombinedCutRegular (normalMap W) lam d) :
    SliceOrbifold (intermediateAction W) (originalLevel W lam d) (firstStage W) (4 * Fintype.card σ + 1) := by
  let _ : IsClosed ((normalMap W).range : Set (ι → ℝ)) :=
    (normalMap W).range.isClosed_of_finiteDimensional
  let _ : CompactSpace (phaseMap W).ker :=
    isCompact_iff_compactSpace.mp (phaseMap_ker_closed W).isCompact
  refine sliceOrbifold _ _ _ _ (rotatedLevel_topology W lam d) (firstStage_isOpenQuotientMap W)
    (intermediateAction_mem W) (firstStage_intermediate_eq W) (fun p => ?_)
  refine finite_slice _ _ _ _ (combinedCutMoment (normalMap W)) (combinedCutMoment_smooth _)
    ?_ (intermediateAction_mem W) (h _ p.property) (intermediateAction_finite W h p.property)
    (intermediateExp_injective W h p.property) ?_ (intermediate_dimension W hi)
  · intro a
    rw [show combinedCutMoment (normalMap W) p.val = _ from p.property]
    rfl
  exact intermediateAction_tangent W p.property

def stageOrbifold (hi : Function.Injective (normalMap W))
    (h : CombinedCutRegular (normalMap W) lam d) :
    SliceOrbifold (stageAction W) (originalLevel W lam d) (stageMk W) (4 * Fintype.card σ) := by
  let _ : IsClosed ((normalMap W).range : Set (ι → ℝ)) :=
    (normalMap W).range.isClosed_of_finiteDimensional
  let _ : CompactSpace (phaseMap W).ker :=
    isCompact_iff_compactSpace.mp (phaseMap_ker_closed W).isCompact
  refine sliceOrbifold _ _ _ _ (stagedCut_topology W lam d) (stageMk_isOpenQuotientMap W)
    (stageAction_mem W) (stageMk_eq W) (fun p => ?_)
  refine finite_slice _ _ _ _ (combinedCutMoment (normalMap W)) (combinedCutMoment_smooth _)
    ?_ (stageAction_mem W) (h _ p.property) (stageAction_finite W h p.property)
    (stageExp_injective W h p.property) ?_ (stage_dimension W hi)
  · intro a
    rw [show combinedCutMoment (normalMap W) p.val = _ from p.property]
    rfl
  intro a
  rw [stageAction_velocity]
  exact originalVertical_tangent p.property a

end Cutting.Degeneration.Transport
