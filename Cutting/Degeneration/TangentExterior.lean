module

public import Cutting.Degeneration.TangentPullback
public import Cutting.Degeneration.TangentSmooth

/-!
# The exterior derivative on a real manifold without boundary

Define the form in preferred coordinates. Naturality on every
smooth plot proves that this recovers the usual exterior derivative
in any chart and characterises the result uniquely.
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

def tangentExterior (α : TangentForm F M k) : TangentForm F M (k+1) :=
  fun x => extDeriv (E := F) (plotPull α (chartAt F x).symm) (chartAt F x x)

/-- Differentiability of the coefficients around each point. -/
def SmoothCoefficients (α : TangentForm F M k) : Prop :=
  ∀ x : M, ContDiffAt ℝ ∞ (plotPull α (chartAt F x).symm) (chartAt F x x)

variable [IsManifold 𝓘(ℝ,F) ∞ M] {α : TangentForm F M k}

theorem SmoothCoefficients.section_smooth (h : SmoothCoefficients α) :
    SmoothTangentForm (F := F) α := smooth_tangent_form α h

theorem SmoothCoefficients.exterior_pull (h : SmoothCoefficients α)
    {f : G → M} {z : G} (hf : ContMDiffAt 𝓘(ℝ,G) 𝓘(ℝ,F) ∞ f z) :
    plotPull (tangentExterior α) f z = extDeriv (plotPull α f) z := by
  obtain ⟨hc,he⟩ := plotPull_local α hf
  rw [he.extDeriv_eq,extDeriv_pullback (f := chartAt F (f z) ∘ f) (x := z)
    ((h (f z)).differentiableAt (by simp)) hc (by simp)]
  unfold plotPull
  rw [plot_coordinates (hf.mdifferentiableAt (by simp))]
  rfl

theorem SmoothCoefficients.exterior_unique (h : SmoothCoefficients α)
    (β : TangentForm F M (k+1))
    (hb : ∀ (f : F → M) (z : F), ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ f z →
      plotPull β f z = extDeriv (plotPull α f) z) :
    β = tangentExterior α := by
  apply tangentForm_ext
  intro x
  have hd : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F x).symm (chartAt F x x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas F x))
      ((chartAt F x).map_source (mem_chart_source F x))
  exact (hb _ _ hd).trans (h.exterior_pull hd).symm

theorem SmoothCoefficients.exterior_twice (h : SmoothCoefficients α) :
    tangentExterior (tangentExterior α) = 0 := by
  funext x
  let e := chartAt F x
  have he : plotPull (tangentExterior α) e.symm =ᶠ[𝓝 (e x)] extDeriv (plotPull α e.symm) := by
    filter_upwards [e.open_target.eventually_mem (e.map_source (mem_chart_source F x))] with z hz
    exact h.exterior_pull (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (chart_mem_atlas F x)) hz)
  exact he.extDeriv_eq.trans (extDeriv_extDeriv_apply (h x) (by simp))

end Cutting.Degeneration.Transport
