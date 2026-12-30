module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# Real alternating forms on a manifold without boundary

Use the tangent fibre at the actual base point. In a preferred
chart the model is definitionally the tangent fibre, but the
pullback to a different chart involves its full derivative.
-/

@[expose] public noncomputable section

open Filter Topology Set Manifold
open scoped ContDiff Manifold
namespace Cutting.Degeneration.Transport

variable {F M G N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace F M]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace N] [ChartedSpace G N] {k : ℕ}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

/-- A field of alternating forms on tangent spaces. -/
abbrev TangentForm (F M : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] (k : ℕ) :=
  ∀ x : M, TangentSpace 𝓘(ℝ,F) x [⋀^Fin k]→L[ℝ] ℝ

def tangentPull (α : TangentForm G N k) (f : M → N) : TangentForm F M k :=
  fun x => (α (f x)).compContinuousLinearMap (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,G) f x)

/-- Pull back to a vector space, for example along an inverse chart. -/
def plotPull (α : TangentForm F M k) (f : G → M) : G → G [⋀^Fin k]→L[ℝ] ℝ :=
  fun z => (α (f z)).compContinuousLinearMap (mfderiv 𝓘(ℝ,G) 𝓘(ℝ,F) f z)

/-- Evaluate the chart data in each preferred chart. No compatibility is
assumed here. The transition identity is used to recover *all* charts. -/
def tangentAssemble (Ω : OpenPartialHomeomorph M F → F → F [⋀^Fin k]→L[ℝ] ℝ) :
    TangentForm F M k :=
  fun x => Ω (chartAt F x) (chartAt F x x)

/-- Compute the manifold derivative in preferred charts. We use the
model-space identification only for the calculation on the right. -/
theorem tangent_coordinates {f : M → N} {x : M}
    (h : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,G) f x) :
    mfderiv 𝓘(ℝ,F) 𝓘(ℝ,G) f x =
      fderiv ℝ (chartAt G (f x) ∘ f ∘ (chartAt F x).symm) (chartAt F x x) := by
  rw [h.mfderiv_abuse,modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  rfl

theorem plot_coordinates {f : G → M} {z : G}
    (h : MDifferentiableAt 𝓘(ℝ,G) 𝓘(ℝ,F) f z) :
    mfderiv 𝓘(ℝ,G) 𝓘(ℝ,F) f z = fderiv ℝ (chartAt F (f z) ∘ f) z :=
  tangent_coordinates h

variable [IsManifold 𝓘(ℝ,F) ∞ M]

theorem plotPull_center (α : TangentForm F M k) (x : M) :
    plotPull α (chartAt F x).symm (chartAt F x x) = α x := by
  have hd : mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) (chartAt F x).symm (chartAt F x x) =
      ContinuousLinearMap.id ℝ F := by
    have hh := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ,F)) (x := x)
    rw [modelWithCornersSelf_coe,range_id,mfderivWithin_univ] at hh
    exact hh
  unfold plotPull
  rw [hd]
  have hi : (chartAt F x).symm (chartAt F x x) = x :=
    (chartAt F x).left_inv (mem_chart_source F x)
  change (α ((chartAt F x).symm (chartAt F x x)) : F [⋀^Fin k]→L[ℝ] ℝ) = α x
  let a : M → F [⋀^Fin k]→L[ℝ] ℝ := α
  exact congrArg a hi

theorem tangentForm_ext {α η : TangentForm F M k}
    (h : ∀ x : M, plotPull α (chartAt F x).symm (chartAt F x x) =
        plotPull η (chartAt F x).symm (chartAt F x x)) : α = η := by
  funext x
  exact (plotPull_center α x).symm.trans ((h x).trans (plotPull_center η x))

end Cutting.Degeneration.Transport
