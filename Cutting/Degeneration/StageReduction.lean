module

public import Cutting.Degeneration.StageChartTangent
public import Cutting.Degeneration.StageRegular
public import Cutting.Degeneration.StageSubmersion
public import Cutting.Degeneration.PartIIRegularity

/-!
# Reduction in stages with all finite isotropy retained

The chart on the circle quotient is formed upstairs using both angular
directions at once. The level in the first orbifold has its own slice,
using only the kernel angles. Changing the gauge from the latter to
the former gives a smooth submersion lifting the second projection.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι σ : Type} [Fintype ι] [Fintype σ] (W : σ → ι → ℤ)
  {lam : ι → ℤ} {d : ℝ}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000


variable (hi : Function.Injective (normalMap W))

/-- An attained value with surjective derivative at every lift in every
chart of the chosen atlas. -/
def StageRegularValue (h : CombinedCutRegular (normalMap W) lam d) (x : σ → ℝ) : Prop :=
  let B := stageOrbifold W hi h
  (∃ p, ∃ z : (B.chart p).coords.D, stageChartResidual W hi (B.chart p) z.val = x) ∧
  ∀ p, ∀ z : (B.chart p).coords.D, stageChartResidual W hi (B.chart p) z.val = x →
    Function.Surjective (fderiv ℝ (stageChartResidual W hi (B.chart p)) z.val)

/-- This records the four quotient projections, the three atlases
and the local maps over the circle projection. -/
structure ReductionInStages (lam : ι → ℤ) (d : ℝ) where
  hyper : SliceOrbifold (hyperAction W) (hyperLevel W lam) (hyperMk W)
    (4 * Fintype.card σ)
  level : SliceOrbifold (intermediateAction W) (originalLevel W lam d) (firstStage W)
    (4 * Fintype.card σ + 1)
  cut : SliceOrbifold (stageAction W) (originalLevel W lam d) (stageMk W)
    (4 * Fintype.card σ)
  circle : IsOpenQuotientMap (secondStage W (lam := lam) (d := d))
  finite : ∀ q : rotatedLevel W lam d, Finite (circleIsotropy W q)
  isotropy : ∀ p : originalLevel W lam d,
    Function.Injective (stageStabInclusion W p) ∧
    (stageStabInclusion W p).range = (stageStabProjection W p).ker ∧
    Function.Surjective (stageStabProjection W p)
  submersion : ∀ p : originalLevel W lam d,
    let C := level.chart p
    let D := cut.chart p
    let f := C.projectTo D
    let k := D.projectTo C
    ContDiffAt ℝ ∞ f (C.coords.read p.val) ∧ ContDiffAt ℝ ∞ k (D.coords.read p.val) ∧
    f ∘ k =ᶠ[𝓝 (D.coords.read p.val)] id ∧
    (∀ᶠ t in 𝓝 (C.coords.read p.val), Function.Surjective (fderiv ℝ f t)) ∧
    (∀ᶠ t in 𝓝 (C.coords.read p.val), ∃ ht : t ∈ C.coords.D,
      ∃ hf : f t ∈ D.coords.D, secondStage W (C.coordProj (firstStage W) ⟨t,ht⟩) =
        D.coordProj (stageMk W) ⟨f t,hf⟩)

def reductionInStages (hν : HyperDualRegular (normalMap W) lam)
    (hcut : RotationQuotientRegular (normalMap W) lam d) :
    ReductionInStages W lam d := by
  have h := hν.cut_iff.mp hcut
  refine ⟨hyperOrbifold W hi (hyperDualRegular_iff.mp hν),intermediateOrbifold W hi h,
    stageOrbifold W hi h,secondStage_isOpenQuotientMap W,circleIsotropy_finite W h,
    stageStab_exact W,?_⟩
  intro p C D f k
  exact ⟨C.projectTo_smooth D,D.projectTo_smooth C,secondStage_section W C D,
    secondStage_submersive W C D,secondStage_projects W C D⟩

variable {κ : Type} [Fintype κ] {L : Axis κ →L[ℂ] (ι → ℂ)}
  (e : (σ → ℂ) ≃ₗ[ℂ] Axis κ)
  (he : ∀ v : σ → ℝ, ∀ i, L (e (fun j => (v j : ℂ))) i = (normalMap W v i : ℂ))

theorem stagedCutHomeo_residual (y : StagedCut W lam d) :
    residualMoment lam hi (phaseMap W).ker (stagedCutHomeo W e he lam d y) =
      stagedResidualMoment W hi lam d y := by
  obtain ⟨a,rfl⟩ := (stageMk_isOpenQuotientMap W).surjective y
  rw [stagedCutHomeo_mk,residualMoment,cutBalance_mk,stagedResidualMoment_mk]
  rfl

end Cutting.Degeneration.Transport
