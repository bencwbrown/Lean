module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Smooth metric duality in a finite-dimensional chart

To take the gradient in a chart we must invert the induced metric,
which depends on the base point. Positivity gives injectivity and
the dual has the same dimension. Smoothness of inversion then gives
smooth dependence of the dual vector on the base point.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vector corresponding to a covector under the map `u ↦ G u`. -/
def metricDual (G : E →L[ℝ] E →L[ℝ] ℝ) (η : E →L[ℝ] ℝ) : E :=
  G.inverse η

variable [FiniteDimensional ℝ E] {G : E →L[ℝ] E →L[ℝ] ℝ}

theorem metric_invertible (hG : ∀ u : E, u ≠ 0 → 0 < G u u) : G.IsInvertible := by
  have hi : Function.Injective G.toLinearMap := by
    intro u v he
    change G u = G v at he
    apply sub_eq_zero.mp
    by_contra hn
    exact (hG (u - v) hn).ne' (by simp [map_sub G, he])
  have hd : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).finrank_eq,
      Module.finrank_linearMap_self]
  exact ⟨(G.toLinearMap.linearEquivOfInjective hi hd).toContinuousLinearEquiv, rfl⟩

theorem metricDual_spec (hG : ∀ u : E, u ≠ 0 → 0 < G u u)
    (η : E →L[ℝ] ℝ) (v : E) : G (metricDual G η) v = η v := by
  have he : η = G (metricDual G η) := (metric_invertible hG).inverse_apply_eq.mp rfl
  exact DFunLike.congr_fun he.symm v

theorem metricDual_unique (hG : ∀ u : E, u ≠ 0 → 0 < G u u)
    {η : E →L[ℝ] ℝ} {u : E} (hu : ∀ v, G u v = η v) : u = metricDual G η := by
  exact ((metric_invertible hG).inverse_apply_eq.mpr (ContinuousLinearMap.ext hu).symm).symm

theorem metricDual_smooth {g : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (hg : ContDiffAt ℝ ∞ g x) (hG : ∀ u : E, u ≠ 0 → 0 < g x u u) (η : E →L[ℝ] ℝ) :
    ContDiffAt ℝ ∞ (fun b => metricDual (g b) η) x := by
  have := FiniteDimensional.completeSpace ℝ E
  exact (((metric_invertible hG).contDiffAt_map_inverse).comp x hg).clm_apply contDiffAt_const

end Cutting.Degeneration.Transport
