module

public import Cutting.Degeneration.TangentGluing
public import Cutting.Degeneration.TangentExterior
public import Cutting.Degeneration.TangentDuality

/-!
# Symplectic forms on tangent spaces

Smoothness means smoothness of the section of the bundle of
alternating forms. Closedness is an equality of global three-forms.
The last theorem identifies each tangent space with its dual.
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

structure TangentSymplectic (α : TangentForm F M 2) : Prop where
  smooth : SmoothTangentForm (F := F) α
  coefficients : SmoothCoefficients α
  closed : tangentExterior α = 0
  nondegenerate : ∀ x : M, ∀ u : TangentSpace 𝓘(ℝ,F) x,
    (∀ v : TangentSpace 𝓘(ℝ,F) x, α x ![u,v] = 0) → u = 0

variable {α : TangentForm F M 2}

theorem tangent_symplectic_of_charts
    {Ω : OpenPartialHomeomorph M F → F → F [⋀^Fin 2]→L[ℝ] ℝ}
    (hc : ChartCoefficients α Ω)
    (hs : ∀ e ∈ atlas F M, ∀ z ∈ e.target,
      ContDiffAt ℝ ∞ (Ω e) z ∧ extDeriv (Ω e) z = 0)
    (hn : ∀ e ∈ atlas F M, ∀ z ∈ e.target, ∀ u : F,
      (∀ v : F, Ω e z ![u,v] = 0) → u = 0) :
    TangentSymplectic α := by
  have ht (x : M) := (chartAt F x).map_source (mem_chart_source F x)
  have h : SmoothCoefficients α := fun x =>
    (hs _ (chart_mem_atlas F x) _ (ht x)).1.congr_of_eventuallyEq
      (hc.local_eq (chart_mem_atlas F x) (ht x))
  refine ⟨h.section_smooth,h,?_,?_⟩
  · funext x
    exact (hc.local_eq (chart_mem_atlas F x) (ht x)).extDeriv_eq.trans
      (hs _ (chart_mem_atlas F x) _ (ht x)).2
  rw [hc.unique]
  exact fun x => hn _ (chart_mem_atlas F x) _ (ht x)

theorem TangentSymplectic.closed_pull (h : TangentSymplectic α)
    {f : G → M} {z : G} (hf : ContMDiffAt 𝓘(ℝ,G) 𝓘(ℝ,F) ∞ f z) :
    extDeriv (plotPull α f) z = 0 := by
  rw [← h.coefficients.exterior_pull hf,h.closed]
  rfl

theorem TangentSymplectic.duality [FiniteDimensional ℝ F] (h : TangentSymplectic α) (x : M) :
    let T := TangentSpace 𝓘(ℝ,F) x
    ∃ b : T ≃L[ℝ] (T →L[ℝ] ℝ), ∀ u v : T, b u v = α x ![u,v] :=
  tangent_duality (α x) (h.nondegenerate x)

end Cutting.Degeneration.Transport
