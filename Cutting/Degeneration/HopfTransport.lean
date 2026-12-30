module

public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Smooth structure from a homeomorphism

Pulling the charts of Y back along a homeomorphism e leaves each
transition map unchanged. This gives an explicit smooth atlas on X
in its existing topology.
-/

@[expose] public noncomputable section

open scoped Manifold ContDiff
namespace Cutting.Degeneration.Hopf

variable (E : Type*) [NormedAddCommGroup E]
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace E Y]

/-- Charts on X read the coordinates of the image in Y. -/
@[instance_reducible] def transportAtlas (e : X ≃ₜ Y) : ChartedSpace E X where
  atlas := e.transOpenPartialHomeomorph '' atlas E Y
  chartAt x := e.transOpenPartialHomeomorph (chartAt E (e x))
  mem_chart_source x := mem_chart_source E (e x)
  chart_mem_atlas x := ⟨_, chart_mem_atlas E (e x), rfl⟩

variable [NormedSpace ℝ E]

/-- Both e and its inverse become smooth for the transported charts. -/
def transportDiffeomorph (e : X ≃ₜ Y) :
    letI := transportAtlas E e
    Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) X Y ∞ := by
  letI := transportAtlas E e
  refine ⟨e.toEquiv, ?_, ?_⟩
  · change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e
    intro x
    refine contMDiffAt_iff_target.mpr ⟨e.continuous.continuousAt, ?_⟩
    change ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) x) x
    exact contMDiffAt_extChartAt
  · change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm
    intro y
    refine contMDiffAt_iff_target.mpr ⟨e.symm.continuous.continuousAt, ?_⟩
    have h : extChartAt 𝓘(ℝ, E) (e.symm y) ∘ e.symm = extChartAt 𝓘(ℝ, E) y := by
      funext z
      change extChartAt 𝓘(ℝ, E) (e (e.symm y)) (e (e.symm z)) = _
      rw [e.apply_symm_apply, e.apply_symm_apply]
    rw [h]
    exact contMDiffAt_extChartAt

variable [IsManifold 𝓘(ℝ, E) ∞ Y]

theorem transport_isManifold (e : X ≃ₜ Y) :
    letI := transportAtlas E e
    IsManifold 𝓘(ℝ, E) ∞ X := by
  let _ := transportAtlas E e
  refine { compatible := ?_ }
  intro f g
  change f ∈ e.transOpenPartialHomeomorph '' atlas E Y →
    g ∈ e.transOpenPartialHomeomorph '' atlas E Y → _
  rintro ⟨f', hf', rfl⟩ ⟨g', hg', rfl⟩
  rw [Homeomorph.transOpenPartialHomeomorph_symm_trans]
  exact (contDiffGroupoid ∞ 𝓘(ℝ, E)).compatible hf' hg'

/-- The quotient topology is unchanged when one uses these charts to
turn the given homeomorphism into a diffeomorphism. -/
theorem transportSmooth (e : X ≃ₜ Y) :
    ∃ cs : ChartedSpace E X, letI := cs
      IsManifold 𝓘(ℝ, E) ∞ X ∧
        ∃ d : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) X Y ∞, ∀ x, d x = e x :=
  ⟨transportAtlas E e, transport_isManifold E e, transportDiffeomorph E e, fun _ => rfl⟩

end Cutting.Degeneration.Hopf
