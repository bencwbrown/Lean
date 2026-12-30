module

public import Cutting.Degeneration.TangentForms
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Pulling tangent forms back to a plot

On a chart neighbourhood the pullback is the ordinary pullback
of the coefficients by the coordinate representation of the plot.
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

theorem plotPull_congr (α : TangentForm F M k) {f g : G → M} {z : G}
    (h : f =ᶠ[𝓝 z] g) : plotPull α f z = plotPull α g z := by
  have hd : mfderiv 𝓘(ℝ,G) 𝓘(ℝ,F) f z = mfderiv 𝓘(ℝ,G) 𝓘(ℝ,F) g z :=
    h.mfderiv_eq
  let a : M → F [⋀^Fin k]→L[ℝ] ℝ := α
  change (a (f z)).compContinuousLinearMap (mfderiv 𝓘(ℝ,G) 𝓘(ℝ,F) f z : G →L[ℝ] F) =
    (a (g z)).compContinuousLinearMap (mfderiv 𝓘(ℝ,G) 𝓘(ℝ,F) g z : G →L[ℝ] F)
  rw [hd,h.self_of_nhds]

theorem plotPull_comp (α : TangentForm F M k) {f : F → M} {g : G → F} {z : G}
    (hf : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,F) f (g z))
    (hg : DifferentiableAt ℝ g z) :
    plotPull α (f ∘ g) z = (plotPull α f (g z)).compContinuousLinearMap (fderiv ℝ g z) := by
  unfold plotPull
  rw [mfderiv_comp z hf hg.mdifferentiableAt,mfderiv_eq_fderiv]
  rfl

variable [IsManifold 𝓘(ℝ,F) ∞ M]

/-- The coordinate calculation holds on a neighbourhood, so it can
be differentiated to compute the exterior derivative. -/
theorem plotPull_local (α : TangentForm F M k) {f : G → M} {z : G}
    (hf : ContMDiffAt 𝓘(ℝ,G) 𝓘(ℝ,F) ∞ f z) :
    let e := chartAt F (f z)
    let c := e ∘ f
    ContDiffAt ℝ ∞ c z ∧
      plotPull α f =ᶠ[𝓝 z] fun y =>
        (plotPull α e.symm (c y)).compContinuousLinearMap (fderiv ℝ c y) := by
  intro e c
  have hc : ContDiffAt ℝ ∞ c z :=
    contMDiffAt_iff_contDiffAt.mp (contMDiffAt_iff_target.mp hf).2
  have hd : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ c y :=
    ((hc.of_le (m := 1) (by simp)).eventually (by simp)).mono
      fun _ h => h.differentiableAt one_ne_zero
  have he : ∀ᶠ y in 𝓝 z, f y ∈ e.source :=
    hf.continuousAt.eventually (e.open_source.eventually_mem (mem_chart_source F _))
  have eq : f =ᶠ[𝓝 z] e.symm ∘ c := he.mono fun y hy => (e.left_inv hy).symm
  refine ⟨hc,?_⟩
  filter_upwards [hd,he,eventually_eventually_nhds.mpr eq] with y hy hy' hey
  exact (plotPull_congr α hey).trans (plotPull_comp α
    (mdifferentiableAt_atlas_symm (I := 𝓘(ℝ,F)) (chart_mem_atlas F _) (e.map_source hy')) hy)

end Cutting.Degeneration.Transport
