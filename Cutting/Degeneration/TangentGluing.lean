module

public import Cutting.Degeneration.TangentForms

/-!
# Gluing chart forms to a unique tangent form

The compatibility law changes the preferred chart at the image
point to any other chart. The Jacobian in that law is precisely
the manifold derivative of the inverse chart.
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

variable [IsManifold 𝓘(ℝ,F) ∞ M]
  {Ω : OpenPartialHomeomorph M F → F → F [⋀^Fin k]→L[ℝ] ℝ}

def ChartCoefficients (α : TangentForm F M k)
    (Ω : OpenPartialHomeomorph M F → F → F [⋀^Fin k]→L[ℝ] ℝ) : Prop :=
  ∀ e ∈ atlas F M, ∀ z ∈ e.target, plotPull α e.symm z = Ω e z

theorem tangent_glue
    (h : ∀ e ∈ atlas F M, ∀ b ∈ atlas F M, ∀ z ∈ e.target, e.symm z ∈ b.source →
      (Ω b (b (e.symm z))).compContinuousLinearMap (fderiv ℝ (b ∘ e.symm) z) = Ω e z) :
    ChartCoefficients (tangentAssemble Ω) Ω := by
  intro e he z hz
  have hd := mdifferentiableAt_atlas_symm (I := 𝓘(ℝ,F)) he hz
  unfold plotPull
  rw [plot_coordinates hd]
  exact h e he (chartAt F (e.symm z)) (chart_mem_atlas F _) z hz (mem_chart_source F _)

omit [IsManifold 𝓘(ℝ,F) ∞ M] in
theorem ChartCoefficients.local_eq {α : TangentForm F M k} (h : ChartCoefficients α Ω)
    {e : OpenPartialHomeomorph M F} (he : e ∈ atlas F M) {z : F} (hz : z ∈ e.target) :
    plotPull α e.symm =ᶠ[𝓝 z] Ω e :=
  (e.open_target.eventually_mem hz).mono fun y hy => h e he y hy

theorem ChartCoefficients.unique {α : TangentForm F M k} (h : ChartCoefficients α Ω) :
    α = tangentAssemble Ω := by
  funext x
  exact (plotPull_center α x).symm.trans
    (h _ (chart_mem_atlas F x) _ ((chartAt F x).map_source (mem_chart_source F x)))

omit [IsManifold 𝓘(ℝ,F) ∞ M] in
/-- A chart pullback identity gives equality of the actual forms
on tangent spaces. Only the two preferred charts are needed. -/
theorem tangent_pull_of_charts
    {Ψ : OpenPartialHomeomorph N G → G → G [⋀^Fin k]→L[ℝ] ℝ}
    {g : M → N} (hg : MDifferentiable 𝓘(ℝ,F) 𝓘(ℝ,G) g)
    (h : ∀ e ∈ atlas F M, ∀ b ∈ atlas G N, ∀ z ∈ e.target, g (e.symm z) ∈ b.source →
      (Ψ b (b (g (e.symm z)))).compContinuousLinearMap
        (fderiv ℝ (b ∘ g ∘ e.symm) z) = Ω e z) :
    tangentPull (F := F) (tangentAssemble Ψ) g = tangentAssemble Ω := by
  funext x
  let e := chartAt F x
  let b := chartAt G (g x)
  have hx : x ∈ e.source := mem_chart_source F x
  have hb : g (e.symm (e x)) ∈ b.source := by rw [e.left_inv hx]; exact mem_chart_source G _
  have he := h e (chart_mem_atlas F x) b (chart_mem_atlas G _) _ (e.map_source hx) hb
  rw [e.left_inv hx] at he
  unfold tangentPull
  rw [tangent_coordinates (hg x)]
  exact he

end Cutting.Degeneration.Transport
