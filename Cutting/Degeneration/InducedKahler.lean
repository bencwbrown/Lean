module

public import Cutting.Degeneration.ChartTangent
public import Cutting.Degeneration.TransportFlat
import Mathlib.Tactic.FinCases

/-!
# The Kähler structure on the complex chart of the transport family

Both tensors are pulled back by the holomorphic parametrisation. They
are defined before imposing the real moments. This is the metric used
to take the gradient of the real part of the parameter.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {b : Model ι κ}

/-- The induced Riemannian metric, written as a field of bilinear forms. -/
def inducedMetric (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (b : Model ι κ) :
    Model ι κ →L[ℝ] Model ι κ →L[ℝ] ℝ :=
  (flatMetric ι κ).bilinearComp (chartTangent L ℓ b) (chartTangent L ℓ b)

/-- The restriction of the flat ambient Kähler form. -/
def inducedForm (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (b : Model ι κ) :
    Model ι κ [⋀^Fin 2]→L[ℝ] ℝ :=
  (flatForm ι κ).compContinuousLinearMap (chartTangent L ℓ b)

theorem inducedMetric_apply (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (b u v : Model ι κ) :
    inducedMetric L ℓ b u v =
      flatMetric ι κ (chartTangent L ℓ b u) (chartTangent L ℓ b v) := rfl

theorem inducedForm_apply (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (b u v : Model ι κ) :
    inducedForm L ℓ b ![u,v] =
      flatForm ι κ ![chartTangent L ℓ b u, chartTangent L ℓ b v] := by
  rw [inducedForm, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem inducedMetric_self (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (b u : Model ι κ) :
    inducedMetric L ℓ b u u = ambientLength (chartTangent L ℓ b u) ^ 2 / (2 * Real.pi) :=
  flatMetric_self _

theorem inducedMetric_symm (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (b u v : Model ι κ) :
    inducedMetric L ℓ b u v = inducedMetric L ℓ b v u :=
  flatMetric_symm _ _

theorem inducedMetric_pos (hL : Function.Injective L) (ℓ : ι → ℝ) (hb : b ∈ domain ι κ)
    (u : Model ι κ) (hu : u ≠ 0) : 0 < inducedMetric L ℓ b u u := by
  rw [inducedMetric_apply]
  exact flatMetric_pos ((map_ne_zero_iff _ (chartTangent_injective hL ℓ hb)).mpr hu)

theorem inducedMetric_smooth (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) : ContDiffAt ℝ ∞ (inducedMetric L ℓ) b :=
  smooth_metric_pullback _ ((writeChart_smooth L ℓ hb).restrict_scalars ℝ)

theorem inducedForm_smooth (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) : ContDiffAt ℝ ∞ (inducedForm L ℓ) b :=
  smooth_form_pullback _ ((writeChart_smooth L ℓ hb).restrict_scalars ℝ)

theorem inducedForm_closed (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) : extDeriv (inducedForm L ℓ) b = 0 :=
  closed_form_pullback _ ((writeChart_smooth L ℓ hb).restrict_scalars ℝ)

theorem inducedForm_eq_metric (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) (u v : Model ι κ) :
    inducedForm L ℓ b ![u,v] = inducedMetric L ℓ b (Complex.I • u) v := by
  rw [inducedForm_apply, flatForm_eq_metric, inducedMetric_apply, chartTangent_complex L ℓ hb]

theorem inducedForm_eq_neg_metric (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) (u v : Model ι κ) :
    inducedForm L ℓ b ![u,v] = -inducedMetric L ℓ b u (Complex.I • v) := by
  rw [form_skew, inducedForm_eq_metric L ℓ hb, inducedMetric_symm]

theorem inducedMetric_I (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) (u v : Model ι κ) :
    inducedMetric L ℓ b (Complex.I • u) (Complex.I • v) = inducedMetric L ℓ b u v := by
  rw [inducedMetric_apply, inducedMetric_apply, chartTangent_complex L ℓ hb,
    chartTangent_complex L ℓ hb, flatMetric_I]

theorem inducedForm_nondegenerate (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) (u : Model ι κ)
    (hu : ∀ v, inducedForm L ℓ b ![u,v] = 0) : u = 0 := by
  by_contra hn
  have he := hu (Complex.I • u)
  rw [inducedForm_eq_metric L ℓ hb, inducedMetric_I L ℓ hb] at he
  exact (inducedMetric_pos hL ℓ hb u hn).ne' he

end Cutting.Degeneration.Transport
